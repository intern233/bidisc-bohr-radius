#!/usr/bin/env python3
"""Verify the bidisc-bohr-radius source inventory, forbidden-token scan, build, and axiom audit.

Usage:
  # Full build from scratch (after fetching pinned c59a + mathlib via `lake build c59a`):
  python3 tools/verify_release.py --build --jobs 8

  # Reuse prebuilt c59a and project .olean directories, recompiling top-level entrypoints and FinalAudit:
  python3 tools/verify_release.py --c59a-dir /path/to/c59 --olean-paths /path/to/oleans1:/path/to/oleans2
"""
from __future__ import annotations

import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = "leanprover/lean4:v4.33.1"
C59A_REV = "cc352bb1933f15db0ffee7ba0632c93d5b154bb2"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
FORBIDDEN_TOKENS = [
    "sorry", "admit", "axiom", "unsafe", "opaque",
    "partial", "native_decide", "implemented_by", "extern",
]
TOKEN_RE = re.compile(r"\b(" + "|".join(FORBIDDEN_TOKENS) + r")\b")


def utc() -> str:
    return datetime.now(timezone.utc).isoformat()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_comments_and_strings(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif text.startswith("/-", i):
            depth += 1
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j == -1 else j + 1
            out.append("\n")
        elif text[i] == '"':
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(" ")
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def check_source_inventory(root: Path) -> dict:
    inv_path = root / "docs" / "source_inventory.json"
    inv = json.loads(inv_path.read_text(encoding="utf-8"))
    sources: dict[str, dict] = inv["source_files"]

    actual = {p.relative_to(root).as_posix() for p in (root / "lean").rglob("*.lean")}
    expected = set(sources.keys())
    if actual != expected:
        missing = sorted(expected - actual)[:10]
        extra = sorted(actual - expected)[:10]
        raise RuntimeError(f"Source set mismatch: missing={missing}, extra={extra}")

    # Verify SHA-256, sizes, acyclic graph, and forbidden tokens
    indeg: dict[str, int] = {}
    rev_edges: dict[str, list[str]] = {}
    mod_to_rel: dict[str, str] = {}
    token_hits: dict[str, list[str]] = {t: [] for t in FORBIDDEN_TOKENS}
    total_bytes = 0

    for rel, meta in sources.items():
        p = root / rel
        data = p.read_bytes()
        if len(data) != meta["bytes"]:
            raise RuntimeError(f"Size mismatch for {rel}")
        if hashlib.sha256(data).hexdigest() != meta["sha256"]:
            raise RuntimeError(f"SHA-256 mismatch for {rel}")
        total_bytes += len(data)
        mod = meta["module"]
        if mod in mod_to_rel:
            raise RuntimeError(f"Duplicate module {mod}")
        mod_to_rel[mod] = rel
        imps = meta["project_imports"]
        indeg[mod] = len(imps)
        for imp in imps:
            rev_edges.setdefault(imp, []).append(mod)

        txt = data.decode("utf-8", errors="ignore")
        if TOKEN_RE.search(txt):
            cleaned = strip_comments_and_strings(txt)
            for m in TOKEN_RE.finditer(cleaned):
                tok = m.group(1)
                line_no = cleaned.count("\n", 0, m.start()) + 1
                token_hits[tok].append(f"{rel}:{line_no}")

    # Acyclicity (Kahn topological sort)
    q = deque(m for m, d in indeg.items() if d == 0)
    topo: list[str] = []
    while q:
        u = q.popleft()
        topo.append(u)
        for v in rev_edges.get(u, []):
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    if len(topo) != len(sources):
        raise RuntimeError(f"Import cycle detected: sorted {len(topo)} / {len(sources)}")

    total_hits = sum(len(v) for v in token_hits.values())
    if total_hits != 0:
        raise RuntimeError(f"Forbidden token scan failed: {token_hits}")

    return {
        "module_count": len(sources),
        "total_bytes": total_bytes,
        "acyclic": True,
        "forbidden_token_hits": {k: len(v) for k, v in token_hits.items()},
        "topo_order": topo,
        "mod_to_rel": mod_to_rel,
        "inventory": inv,
    }


def build_lean_path(c59a_dir: Path, build_dir: Path, extra_olean_paths: list[str]) -> str:
    parts: list[str] = [str(build_dir)]
    parts.extend(p for p in extra_olean_paths if p)
    c59_lib = c59a_dir / ".lake" / "build" / "lib" / "lean"
    if not c59_lib.is_dir():
        raise RuntimeError(f"c59a build directory not found: {c59_lib}")
    parts.append(str(c59_lib))
    pkgs_dir = c59a_dir / ".lake" / "packages"
    if pkgs_dir.is_dir():
        for pkg in sorted(pkgs_dir.iterdir()):
            lib = pkg / ".lake" / "build" / "lib" / "lean"
            if lib.is_dir():
                parts.append(str(lib))
    # Also check repo-level .lake/packages if dependencies were fetched here
    repo_pkgs = ROOT / ".lake" / "packages"
    if repo_pkgs.is_dir():
        for pkg in sorted(repo_pkgs.iterdir()):
            lib = pkg / ".lake" / "build" / "lib" / "lean"
            if lib.is_dir() and str(lib) not in parts:
                parts.append(str(lib))
    return ":".join(parts)


def parallel_build(root: Path, inv_info: dict, build_dir: Path, lean_path: str, jobs: int) -> dict:
    build_dir.mkdir(parents=True, exist_ok=True)
    sources = inv_info["inventory"]["source_files"]
    mod_to_rel = inv_info["mod_to_rel"]

    indeg: dict[str, int] = {}
    dependents: dict[str, list[str]] = {}
    for rel, meta in sources.items():
        mod = meta["module"]
        imps = meta["project_imports"]
        indeg[mod] = len(imps)
        for imp in imps:
            dependents.setdefault(imp, []).append(mod)

    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path

    def compile_one(mod: str) -> tuple[str, int, str]:
        src = root / mod_to_rel[mod]
        out = build_dir / f"{mod}.olean"
        if out.exists() and out.stat().st_mtime >= src.stat().st_mtime:
            return mod, 0, "cached"
        proc = subprocess.run(
            ["lean", "-o", str(out), str(src)],
            env=env,
            capture_output=True,
            text=True,
        )
        return mod, proc.returncode, (proc.stdout + proc.stderr).strip()

    t0 = time.time()
    ready = deque(m for m, d in indeg.items() if d == 0)
    built = 0
    cached = 0
    failed = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        in_flight = {}
        while ready or in_flight:
            while ready and len(in_flight) < jobs:
                m = ready.popleft()
                in_flight[pool.submit(compile_one, m)] = m
            if not in_flight:
                break
            done_fut = next(as_completed(in_flight))
            m = in_flight.pop(done_fut)
            mod, rc, out = done_fut.result()
            if rc != 0:
                failed.append({"module": mod, "output": out[:1000]})
                break
            if out == "cached":
                cached += 1
            else:
                built += 1
            for dep in dependents.get(mod, []):
                indeg[dep] -= 1
                if indeg[dep] == 0:
                    ready.append(dep)
            if (built + cached) % 500 == 0:
                print(f"  progress: {built + cached}/{len(sources)} ({time.time() - t0:.1f}s)", flush=True)

    if failed:
        raise RuntimeError(f"Build failed: {failed[0]}")
    return {
        "compiled": built,
        "cached": cached,
        "total": built + cached,
        "elapsed_seconds": round(time.time() - t0, 2),
    }


def run_final_audit(root: Path, lean_path: str, build_dir: Path, recompile_entrypoints: bool) -> dict:
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    build_dir.mkdir(parents=True, exist_ok=True)

    recompiled = []
    if recompile_entrypoints:
        for rel in ["lean/final/Bohr135Final.lean", "lean/witness/SharpCayley.lean"]:
            src = root / rel
            mod = src.stem
            out = build_dir / f"{mod}.olean"
            proc = subprocess.run(
                ["lean", "-DwarningAsError=true", "-o", str(out), str(src)],
                env=env,
                capture_output=True,
                text=True,
            )
            if proc.returncode != 0:
                raise RuntimeError(f"Strict compile failed for {rel}:\n{proc.stdout}\n{proc.stderr}")
            recompiled.append(rel)

    audit_file = root / "tools" / "FinalAudit.lean"
    t0 = time.time()
    proc = subprocess.run(
        ["lean", "-DwarningAsError=true", str(audit_file)],
        env=env,
        capture_output=True,
        text=True,
    )
    elapsed = round(time.time() - t0, 2)
    output = (proc.stdout + proc.stderr).strip()
    if proc.returncode != 0 or "FINAL_AUDIT_PASSED" not in output:
        raise RuntimeError(f"FinalAudit failed (exit {proc.returncode}):\n{output}")

    audited_theorems = {}
    for line in output.splitlines():
        m = re.match(r"AUDIT_PASS\s+([^:]+):\s+axioms\s*=\s*\[(.*)\]", line.strip())
        if m:
            axioms = [a.strip() for a in m.group(2).split(",") if a.strip()]
            audited_theorems[m.group(1).strip()] = axioms

    return {
        "exit_code": proc.returncode,
        "elapsed_seconds": elapsed,
        "recompiled_entrypoints": recompiled,
        "audited_theorems": audited_theorems,
        "marker": "FINAL_AUDIT_PASSED",
    }


def git_head(root: Path) -> str:
    proc = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True)
    return proc.stdout.strip() if proc.returncode == 0 else "uncommitted"


def lean_version() -> str:
    proc = subprocess.run(["lean", "--version"], capture_output=True, text=True)
    return proc.stdout.strip()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--build", action="store_true", help="Compile all 9,421 modules from source into build/")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 4) // 2))
    ap.add_argument("--c59a-dir", type=Path, default=ROOT / ".lake" / "packages" / "c59a")
    ap.add_argument("--build-dir", type=Path, default=ROOT / "build")
    ap.add_argument("--olean-paths", type=str, default="", help="Colon-separated prebuilt .olean directories")
    ap.add_argument("--output", type=Path, default=None, help="Write JSON verification receipt to this path")
    args = ap.parse_args()

    tc = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    if tc != TOOLCHAIN:
        raise RuntimeError(f"Toolchain mismatch: {tc} != {TOOLCHAIN}")

    print("[1/3] Checking source inventory, SHA-256 digests, DAG acyclicity, and forbidden tokens...", flush=True)
    inv_info = check_source_inventory(ROOT)
    print(f"      OK: {inv_info['module_count']} modules ({inv_info['total_bytes'] / 1048576:.2f} MB), 0 forbidden tokens.", flush=True)

    extra_paths = [p for p in args.olean_paths.split(":") if p]
    lean_path = build_lean_path(args.c59a_dir, args.build_dir, extra_paths)

    build_info = None
    if args.build:
        print(f"[2/3] Compiling all {inv_info['module_count']} Lean modules with {args.jobs} workers...", flush=True)
        build_info = parallel_build(ROOT, inv_info, args.build_dir, lean_path, args.jobs)
        print(f"      OK: {build_info}", flush=True)
    else:
        print("[2/3] Skipping full build (--build not set); recompiling top-level entrypoints under -DwarningAsError=true.", flush=True)

    print("[3/3] Running strict tools/FinalAudit.lean (-DwarningAsError=true)...", flush=True)
    audit_info = run_final_audit(ROOT, lean_path, args.build_dir, recompile_entrypoints=not args.build)
    print(f"      OK: {len(audit_info['audited_theorems'])} top-level theorems audited strictly on standard axioms.", flush=True)

    receipt = {
        "verified_at_utc": utc(),
        "git_head": git_head(ROOT),
        "toolchain": tc,
        "lean_version": lean_version(),
        "c59a_rev": C59A_REV,
        "mathlib_rev": MATHLIB_REV,
        "status": "passed",
        "exit_code": 0,
        "source_integrity": {
            "module_count": inv_info["module_count"],
            "total_bytes": inv_info["total_bytes"],
            "acyclic": inv_info["acyclic"],
            "forbidden_token_hits": inv_info["forbidden_token_hits"],
        },
        "full_build": build_info,
        "final_audit": audit_info,
    }
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote verification receipt to {args.output}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

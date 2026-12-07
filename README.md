# Exact Bohr Radius of the Bidisc

**English** | [简体中文](README.zh-CN.md)

This repository contains the paper *The exact Bohr radius of the bidisc* and its companion Lean 4 formalization.

Every mathematical theorem in the paper — including the exact variational characterization of the bidisc Bohr radius $K_2$, its 62-digit rational enclosure, the uniqueness of the extremal angle $\theta_*$, the degree-10 SDP lower bound $4192/13843 \le K_2$, the equality and quantitative stability theorems for both positive-real and Schur functions, and the explicit rational Schur-class counterexamples — is formally proved in Lean 4 without unproved hypotheses and reduced strictly to Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). [Formalization status & audit record](docs/FORMALIZATION_STATUS.md)

## Problem statement and manuscript

For a holomorphic function $f(z, w) = \sum_{j,k \ge 0} a_{jk} z^j w^k$ on the open unit bidisc $\mathbb{D}^2$ with $|f(z,w)| \le 1$, the bidisc Bohr radius $K_2$ is the largest $r \in (0, 1)$ such that $\sum_{j,k \ge 0} |a_{jk}| r^{j+k} \le 1$ for every such $f$.

Define, for $\theta \in [0, \pi/2]$ with $c = \cos \theta$ and $s = \sin \theta$,
$$h_\theta(z, w) = \frac{(c + i s)(z + w)/2 - z w}{1 - c(z + w) + z w}, \qquad \Phi(r, \theta) = 2 \sum_{j + k > 0} |[z^j w^k] h_\theta|\, r^{j+k}.$$

The main theorem proves that $K_2$ is the unique solution in $(0, 1)$ of $\max_{0 \le \theta \le \pi/2} \Phi(r, \theta) = 1$, that the maximizer $\theta_* \in [0, \pi/2]$ at $r = K_2$ is unique ($\theta_* \approx 0.683834403630715095388003674437$), and that
$$\frac{A}{10^{62}} < K_2 < \frac{A + 2}{10^{62}}, \qquad A = 30282527949098759482183419406317385572566727691172275322575077.$$

| File | Description |
| --- | --- |
| [Manuscript PDF](paper/bidisc-bohr-radius.pdf) | Complete English manuscript with Lean 4 correspondence appendix |
| [LaTeX source](paper/bidisc-bohr-radius.tex) | Typesetting source for the manuscript |

## Main formalized theorems

| Paper result | Lean declaration | Scope |
| --- | --- | --- |
| Main Theorem (exact $K_2$, 62-digit enclosure, unique root, unique $\theta_*$) | `Bohr135.Final.bohr135_main_statement : BidiscBohr.Original.MainStatement` | Unconditional over all bidisc Schur functions (arbitrary Hilbert-space Agler realizations). |
| Degree-10 SDP lower bound ($4192/13843 \le K_2$) | `Bohr135.Final.bohr135_degree10_lower_bound` | Kernel-checked Kirschenman degree-10 PSD certificate and variable-swap invariance. |
| Equality characterization (positive-real class) | `Bohr135.Final.bohr135_page12_positive_equality` | $M_{K_2}(H) = 1$ iff $H$ lies in the symmetry orbit of $1 + 2 h_{\theta_*}$. |
| Quantitative stability (near-extremal $H$) | `Bohr135.Final.bohr135_page12_stability` | Explicit $O(\varepsilon)$ compression-loss and $O(\sqrt{\varepsilon})$ angular/parameter deviation bounds for $0 < \varepsilon \le 10^{-9}$. |
| Equality characterization (Schur class) | `BidiscBohr.Strict.original_equality_iff` | $\sum |a_{jk}| K_2^{j+k} = 1$ iff $f$ is a unimodular constant. |
| Explicit rational Schur witness ($r = 303/1000$, degree $24$) | `BidiscBohr.SmallWitness.explicit_witness_303` | Exact Gaussian-integer recurrence certifying violation at $r = 303/1000$. |
| Sharp 62-digit rational upper bound ($r_+ = (A+2)/10^{62}$, degree $150$) | `BidiscBohr.Anchor.Center.explicit_upper_150` | Exact evaluation of the rational half-angle model through degree $150$. |
| Sharp explicit Schur counterexample ($S = 10^{64}$, $r_+ = (A+2)/10^{62}$) | `BidiscBohr.Witness.sharp_explicit_schur` | Concrete rational Schur function over $\mathbb{Q}(i)$ violating the degree-$150$ rectangular Bohr sum. |

All eight declarations are verified against `[propext, Classical.choice, Quot.sound]` by [tools/FinalAudit.lean](tools/FinalAudit.lean).

## Repository layout

Only Lean source files, verification scripts, documentation, and the manuscript are tracked in Git (compiled `.olean` / `.ilean` / `.lake` / `build` artifacts are excluded via `.gitignore`).

| Directory | Files | Contents |
| --- | ---: | --- |
| `lean/core/` | 616 | Analytic theory: Schur–Herglotz reduction, Carathéodory/Newman bounds, Agler realization, Jacobi domination, defect identity, ODE strict concavity, equality & stability |
| `lean/axis/` | 2,976 | One-dimensional angular terminal cover (`raw/` and `difference/` AD certificates) and `PolarTerminal` |
| `lean/matrices/` | 3,667 | Degree-10 SDP, variable-swap symmetry (`zswap/`), 64 direction-0 cubes (`whole-cubes/`), 117 basis memos (`phase-memos/`), and 504 tangent-triangle phase vertices (`whole-vertices/`) |
| `lean/schurcert/` | 2,143 | All 63 wide-mode Schur complement PSD certificates (`SchurWide00`–`SchurWide62`) |
| `lean/witness/` | 2 | Cayley-transform Schur violation (`CayleyViolation.lean`, `SharpCayley.lean`) |
| `lean/final/` | 19 | Top-level assembly (`ZSwapAll`, `AllDirection0Cubes`, `PhaseVerticesGroup00`–`13`, `AllPhaseVertices`, `PhaseTargetBridge`, `Bohr135Final`) |
| `tools/` | 2 | Acceptance & axiom gate (`FinalAudit.lean`) and reproducible verifier (`verify_release.py`) |
| `docs/` | 4 | Formalization status (EN/ZH), SHA-256 `source_inventory.json`, and server validation receipt |
| `paper/` | 2 | English manuscript (`bidisc-bohr-radius.tex` and `bidisc-bohr-radius.pdf`) |

Total verified library closure: **9,421 Lean 4 modules** (every module has an independently compiled `.olean` in the verified server build, and a full comment-stripped lexical scan across all 9,421 modules reports **0** occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`, `native_decide`, `implemented_by`, or `extern`).

## Reproducing the build and audit

Pinned environment: Lean `4.33.1` (`leanprover/lean4:v4.33.1`), pinned `C59a` (`https://github.com/Jac0xb/c59a-bidisc-bohr-lean`, commit `cc352bb1933f15db0ffee7ba0632c93d5b154bb2`), and Mathlib `v4.33.1` (commit `0df444a360eaa60ab8c11dca51a86af692955474`, locked in `lake-manifest.json`).

```bash
git clone https://github.com/intern233/bidisc-bohr-radius.git
cd bidisc-bohr-radius
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
lake build c59a
python3 tools/verify_release.py --build --jobs 8 --output verification-receipt.json
```

The many `*Data.lean`, `*Check.lean`, and `AD*.lean` files are Lean-kernel-checked rational/integer certificates and remain part of the proof source; reproducing the verification requires no external numerical solver.

The server verification receipt is recorded in [docs/validation-2026-12-07.json](docs/validation-2026-12-07.json).

## Related work

An independent, contemporaneous AI-assisted preprint curated by `jiuxun9x` (*An exact characterization of the Bohr radius of the bidisc*, [release v1.0.0](https://github.com/jiuxun9x/exact-value-of-the-bohr-radius-of-the-bidisc/releases/tag/v1.0.0), December 3, 2026) announced the same variational characterization of $K_2$, accompanied by a 22-digit rational enclosure and a Python/Node.js/C++ computational certificate (without formal verification). While both arguments use a two-dimensional Agler compression and an exact matrix-Herglotz perturbation identity, the proof here uses a distinct degree-10 SDP phase-localization and mixed-frequency Fourier-symbol route, additionally establishes strict concavity and uniqueness of $\theta_*$, a 62-digit rational enclosure, positive-real and Schur equality classifications, and quantitative stability, and provides a complete kernel-checked Lean 4 formalization reduced strictly to `[propext, Classical.choice, Quot.sound]`.

## Publication metadata

No open-source license has yet been specified. The rights holders should supply the license, authors, and citation information before formal publication. Third-party dependencies (`C59a`, `mathlib4`, and Kirschenman's degree-10 SDP input data) retain their own licenses.

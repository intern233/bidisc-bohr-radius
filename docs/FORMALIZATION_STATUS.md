# Formalization Status and Audit Record

**English** | [简体中文](FORMALIZATION_STATUS.zh-CN.md)

## Overview

All mathematical theorems in *The exact Bohr radius of the bidisc* (`paper/bidisc-bohr-radius.tex`) are formally proved in Lean 4 (`leanprover/lean4:v4.33.1`) on top of pinned `C59a` (`cc352bb1933f15db0ffee7ba0632c93d5b154bb2`) and Mathlib `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`).

- **Verified library closure**: `9,421` Lean modules (`1,176.34 MB` of Lean source code), all compiled cleanly with zero missing `.olean`s on the server.
- **Standard axioms only**: `tools/FinalAudit.lean` (`lean -DwarningAsError=true`) verifies all 8 top-level theorems strictly depend on `[propext, Classical.choice, Quot.sound]`, with `!isUnsafe` confirmed.
- **Zero forbidden tokens**: Comment- and string-stripped lexical scan across all `9,421` modules reports `0` occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`, `native_decide`, `implemented_by`, and `extern`.
- **Reproducible source lock**: `docs/source_inventory.json` records exact byte counts, SHA-256 digests, and direct project imports for all `9,421` modules and confirms acyclicity of the dependency graph.

## Section-by-section correspondence

| Manuscript section | Core mathematical content | Key Lean modules & declarations |
| --- | --- | --- |
| Section 1 (Main Theorem) | Exact characterization of $K_2$, 62-digit enclosure $A/10^{62} < K_2 < (A+2)/10^{62}$, unique root & unique maximizer $\theta_*$ | `OriginalTarget.lean` (`BidiscBohr.Original.MainStatement`), `Bohr135Final.lean` (`Bohr135.Final.bohr135_main_statement`) |
| Section 2 (Reduction & Homogeneous Bounds) | Schur $\leftrightarrow$ Herglotz equivalence, Carathéodory $\|H_n\|_\infty \le 2$, Newman $\|q\|_1 \le \sqrt{n}\|q\|_\infty$ | `PositiveRealReduction.lean`, `FourierCarath.lean`, `NewmanLayer.lean` |
| Section 3 (Agler Realization & Polar Model) | Bidisc Agler decomposition, unitary realization, 2D Schur complement $W$, trace loss $t = \operatorname{tr}(I - |T|)$, explicit $h_U$ | `AndoDilation.lean`, `GlobalSchurKernels.lean`, `ActiveResolvent.lean`, `ActiveTransfer.lean`, `PolarRotation.lean` |
| Section 4 (Pairwise Domination) | $D^2 \le R$ via Jacobi-polynomial simplicity & differential identity; pairwise modulus domination for all $(u, q)$ | `BinomialSimplicity.lean`, `PairDomination.lean`, `CoefficientDomination.lean` |
| Section 5 (Degree-10 SDP & Lower Bound) | Kirschenman degree-10 SDP residual $\delta < 4.04 \times 10^{-6}$, swap invariance, 64 direction-0 cubes, $4192/13843 \le K_2$ | `DegreeTen.lean`, `ZSwapAll.lean`, `AllDirection0Cubes.lean`, `SchurFullResult.lean`, `Bohr135Final.lean` (`bohr135_degree10_lower_bound`) |
| Section 6 (Phase Localization & Bootstrap) | Tangent-triangle arc covers, 504 exact PSD checks, Hellinger-to-TV bound, transverse leakage, bootstrap $t < 4.5181 \times 10^{-5}$ | `AllPhaseVertices.lean`, `PhaseTargetBridge.lean`, `Bootstrap.lean`, `WinnerLocalization.lean` |
| Section 7 (Defect Identity & Fourier Symbol) | $h_U - h = 2AFB$, positive-definite matrix measure, $128 \times 128$ mixed-frequency symbol lower bound $> 0.0523 t$ | `CompressionDefect.lean`, `SupportMeasure.lean`, `TorusCover.lean`, `TorusAllCharts.lean` |
| Section 8 (Terminal Comparison) | Reduction to 1D angular intervals, `PolarTerminal.terminal_numerics` covering all $t \le 1/20000$ | `PolarTerminal.lean`, `PolarNumericalClosure.lean`, `lean/axis/*` (2,976 modules) |
| Section 9 (ODE Strict Concavity & 62-Digit Enclosure) | Coefficient ODE, exterior cover $\Phi < 0.9998$, interior strict concavity $\Phi_{\theta\theta} < -0.38$, 160-degree anchor enclosure | `SymmetricODE.lean`, `ExteriorCover.lean`, `CurvatureCap.lean`, `AnchorFinal.lean`, `FamilyConclusion.lean`, `CertificateConclusion.lean` |
| Section 10 (Equality & Quantitative Stability) | Positive-real symmetry-orbit equality, quantitative $O(\varepsilon)$ & $O(\sqrt{\varepsilon})$ stability, Schur-class unimodular-constant equality | `PageTwelveInputs.lean`, `StrictEquality.lean`, `Bohr135Final.lean` (`bohr135_page12_positive_equality`, `bohr135_page12_stability`, `BidiscBohr.Strict.original_equality_iff`) |
| Section 11 (Explicit Rational Schur Counterexamples) | $r = 303/1000$ degree-24 witness, $r_+ = (A+2)/10^{62}$ degree-150 family bound, $S = 10^{64}$ explicit $\mathbb{Q}(i)$ Schur witness | `SmallWitness.lean` (`explicit_witness_303`), `EndpointDepth.lean` (`explicit_upper_150`), `CayleyViolation.lean`, `SharpCayley.lean` (`sharp_explicit_schur`) |

## Scope note on the generic supercritical construction

In Section 11, the manuscript also notes a short general remark giving explicit rational-choice tolerances ($|q - \tan(\theta_*/2)| \le (r - K_2)/12$, $S \ge 24/(r - K_2)$) for arbitrary $K_2 < r \le 1/3$. While the existence of a Schur-class counterexample for every $r > K_2$ is proved unconditionally inside `MainStatement` (via `bohrRadius` characterization) and the two concrete explicit rational witnesses (`r = 303/1000` and `r_+ = (A+2)/10^62, S = 10^64`) are formally verified unconditionally (`explicit_witness_303`, `sharp_explicit_schur`), the uniform $r \in (K_2, 1/3]$ quantitative tolerance remark is not separately required by `MainStatement` and is omitted from the verified closure.

## Server validation receipt

See [docs/validation-2026-12-07.json](validation-2026-12-07.json) for the machine-generated verification receipt from `tools/verify_release.py`.

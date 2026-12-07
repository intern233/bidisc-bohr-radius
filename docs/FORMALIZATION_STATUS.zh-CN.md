# 形式化状态与审计记录

[English](FORMALIZATION_STATUS.md) | **简体中文**

## 总览

论文 *The exact Bohr radius of the bidisc*（`paper/bidisc-bohr-radius.tex`）中的全部数学定理均已在 Lean 4（`leanprover/lean4:v4.33.1`）中基于固定版本的 `C59a`（`cc352bb1933f15db0ffee7ba0632c93d5b154bb2`）与 Mathlib `v4.33.1`（`0df444a360eaa60ab8c11dca51a86af692955474`）完成形式化。

- **完整验证闭包**：共 `9,421` 个 Lean 模块（源码 `1,176.34 MB`），在服务器上全部编译通过、零缺失 `.olean`。
- **严格归约三大公理**：`tools/FinalAudit.lean`（在 `-DwarningAsError=true` 下运行）程序化验证全部 8 条顶层定理仅依赖 `[propext, Classical.choice, Quot.sound]`，且全部通过 `!isUnsafe` 检查。
- **零禁用词元**：对全部 `9,421` 个模块剥离注释与字符串后的词法扫描确认 `sorry`、`admit`、`axiom`、`unsafe`、`opaque`、`partial`、`native_decide`、`implemented_by` 与 `extern` 全部为 `0` 命中。
- **源码哈希锁**：`docs/source_inventory.json` 记录全部 `9,421` 个模块的字节数、SHA-256 摘要与项目内直接导入关系，并验证依赖图为无环图。

## 章节对应表

| 论文章节 | 核心数学内容 | 关键 Lean 模块与声明 |
| --- | --- | --- |
| 第 1 节（主定理） | $K_2$ 精确刻画、62 位包围 $A/10^{62} < K_2 < (A+2)/10^{62}$、唯一根与唯一极值角 $\theta_*$ | `OriginalTarget.lean`（`BidiscBohr.Original.MainStatement`）、`Bohr135Final.lean`（`bohr135_main_statement`） |
| 第 2 节（归约与齐次估计） | Schur $\leftrightarrow$ Herglotz 等价性、Carathéodory $\|H_n\|_\infty \le 2$、Newman $\|q\|_1 \le \sqrt{n}\|q\|_\infty$ | `PositiveRealReduction.lean`、`FourierCarath.lean`、`NewmanLayer.lean` |
| 第 3 节（Agler 酉实现与极模型） | 双圆盘 Agler 分解、酉实现、二维 Schur 补 $W$、迹损失 $t = \operatorname{tr}(I - |T|)$、显式 $h_U$ | `AndoDilation.lean`、`GlobalSchurKernels.lean`、`ActiveResolvent.lean`、`ActiveTransfer.lean`、`PolarRotation.lean` |
| 第 4 节（配对支配） | 基于 Jacobi 多项式单根性与微分恒等式证明 $D^2 \le R$ 及对全部 $(u,q)$ 的逐对支配 | `BinomialSimplicity.lean`、`PairDomination.lean`、`CoefficientDomination.lean` |
| 第 5 节（十次 SDP 与下界） | Kirschenman 十次 SDP 残差 $\delta < 4.04 \times 10^{-6}$、交换不变性、64 个方向 0 立方体、$4192/13843 \le K_2$ | `DegreeTen.lean`、`ZSwapAll.lean`、`AllDirection0Cubes.lean`、`SchurFullResult.lean`、`bohr135_degree10_lower_bound` |
| 第 6 节（相位定位与自举） | 切三角形弧覆盖、504 次精确半正定检验、Hellinger–TV 界、横向泄漏与自举 $t < 4.5181 \times 10^{-5}$ | `AllPhaseVertices.lean`、`PhaseTargetBridge.lean`、`Bootstrap.lean`、`WinnerLocalization.lean` |
| 第 7 节（缺陷恒等式与 Fourier 符号） | $h_U - h = 2AFB$、半正定矩阵测度、$128 \times 128$ 混合频率符号下界 $> 0.0523 t$ | `CompressionDefect.lean`、`SupportMeasure.lean`、`TorusCover.lean`、`TorusAllCharts.lean` |
| 第 8 节（一维终端比较） | 一维角度区间覆盖与 `PolarTerminal.terminal_numerics`，覆盖全部 $t \le 1/20000$ | `PolarTerminal.lean`、`PolarNumericalClosure.lean`、`lean/axis/*`（2,976 模块） |
| 第 9 节（ODE 严格凹性与 62 位包围） | 系数一阶 ODE、外区 $\Phi < 0.9998$、内区严格凹性 $\Phi_{\theta\theta} < -0.38$、160 次端点包围 | `SymmetricODE.lean`、`ExteriorCover.lean`、`CurvatureCap.lean`、`AnchorFinal.lean`、`FamilyConclusion.lean`、`CertificateConclusion.lean` |
| 第 10 节（等号刻画与定量稳定性） | 正实部类对称轨道等号、定量 $O(\varepsilon)$ / $O(\sqrt{\varepsilon})$ 稳定性、Schur 类模 1 常数等号 | `PageTwelveInputs.lean`、`StrictEquality.lean`、`bohr135_page12_positive_equality`、`bohr135_page12_stability`、`original_equality_iff` |
| 第 11 节（显式有理 Schur 反例） | $r = 303/1000$ 24 次见证、$r_+ = (A+2)/10^{62}$ 150 次家族上界、$S = 10^{64}$ 显式 $\mathbb{Q}(i)$ Schur 反例 | `SmallWitness.lean`（`explicit_witness_303`）、`EndpointDepth.lean`（`explicit_upper_150`）、`CayleyViolation.lean`、`SharpCayley.lean`（`sharp_explicit_schur`） |

## 关于一般超临界选参注记的范围说明

第 11 节末的注记给出了对任意 $K_2 < r \le 1/3$ 显式选取有理半角（$|q - \tan(\theta_*/2)| \le (r - K_2)/12$）与缩放参数（$S \ge 24/(r - K_2)$）的容差估计。对所有 $r > K_2$ 存在 Schur 类反例的结论已在 `MainStatement` 中无条件证明，且两个具体有理反例（$r = 303/1000$ 与 $r_+ = (A+2)/10^{62}, S = 10^{64}$）均已无条件形式化（`explicit_witness_303`、`sharp_explicit_schur`）；上述关于任意 $r \in (K_2, 1/3]$ 的显式容差注记不为 `MainStatement` 所需，未纳入本验证闭包。

## 服务器验证回执

完整服务器验证输出见 [docs/validation-2026-12-07.json](validation-2026-12-07.json)。

# 双圆盘的精确 Bohr 半径

[English](README.md) | **简体中文**

本仓库包含英文论文 *The exact Bohr radius of the bidisc* 及配套的完整 Lean 4 形式化证明源码。

论文中的全部数学定理——包括双圆盘 Bohr 半径 $K_2$ 的精确变分刻画、宽度为 $2 \times 10^{-62}$ 的 62 位有理包围、唯一极值角 $\theta_*$、十次 SDP 下界 $4192/13843 \le K_2$、正实部类与 Schur 类的等号刻画与定量稳定性定理，以及显式有理 Schur 反例——均已在 Lean 4 中无条件形式化，且全部严格归约至 Lean 的三条标准公理（`propext`、`Classical.choice`、`Quot.sound`）。[形式化状态与审计记录](docs/FORMALIZATION_STATUS.zh-CN.md)

## 问题陈述与论文

对单位双圆盘 $\mathbb{D}^2$ 上满足 $|f(z, w)| \le 1$ 的全纯函数 $f(z, w) = \sum_{j,k \ge 0} a_{jk} z^j w^k$，双圆盘的 Bohr 半径 $K_2$ 是使所有这类 $f$ 均满足 $\sum_{j,k \ge 0} |a_{jk}| r^{j+k} \le 1$ 的最大实数 $r \in (0, 1)$。

对 $\theta \in [0, \pi/2]$，记 $c = \cos\theta$、$s = \sin\theta$，并定义
$$h_\theta(z, w) = \frac{(c + i s)(z + w)/2 - z w}{1 - c(z + w) + z w}, \qquad \Phi(r, \theta) = 2 \sum_{j+k>0} |[z^j w^k] h_\theta|\, r^{j+k}.$$

主定理证明：$K_2$ 是 $\max_{0 \le \theta \le \pi/2} \Phi(r, \theta) = 1$ 在 $(0, 1)$ 中的唯一解，在 $r = K_2$ 处极值角 $\theta_* \in [0, \pi/2]$ 唯一（约为 $0.683834403630715095388003674437$），且满足
$$\frac{A}{10^{62}} < K_2 < \frac{A + 2}{10^{62}}, \qquad A = 30282527949098759482183419406317385572566727691172275322575077.$$

| 文件 | 说明 |
| --- | --- |
| [论文 PDF](paper/bidisc-bohr-radius.pdf) | 完整英文论文稿（含 Lean 4 对应关系附录） |
| [LaTeX 源码](paper/bidisc-bohr-radius.tex) | 论文排版源码 |

## 主要形式化定理

| 论文结果 | Lean 声明 | 范围 |
| --- | --- | --- |
| 主定理（精确 $K_2$、62 位包围、唯一根、唯一极值角 $\theta_*$） | `Bohr135.Final.bohr135_main_statement : BidiscBohr.Original.MainStatement` | 对所有双圆盘 Schur 函数无条件成立（含任意维 Hilbert 空间 Agler 实现）。 |
| 十次 SDP 下界（$4192/13843 \le K_2$） | `Bohr135.Final.bohr135_degree10_lower_bound` | Lean 内核验证的 Kirschenman 十次半正定证书及双变量交换不变性。 |
| 正实部类等号刻画 | `Bohr135.Final.bohr135_page12_positive_equality` | $M_{K_2}(H) = 1$ 当且仅当 $H$ 位于 $1 + 2 h_{\theta_*}$ 的对称轨道中。 |
| 定量稳定性 | `Bohr135.Final.bohr135_page12_stability` | 对 $0 < \varepsilon \le 10^{-9}$ 给出显式 $O(\varepsilon)$ 压缩损失与 $O(\sqrt{\varepsilon})$ 角度/参数偏差界。 |
| Schur 类等号刻画 | `BidiscBohr.Strict.original_equality_iff` | $\sum |a_{jk}| K_2^{j+k} = 1$ 当且仅当 $f$ 为模 1 常数。 |
| 显式有理 Schur 反例（$r = 303/1000$，24 次） | `BidiscBohr.SmallWitness.explicit_witness_303` | 精确高斯整数递推验证 $r = 303/1000$ 处严格越界。 |
| 62 位上端点家族越界（$r_+ = (A+2)/10^{62}$，150 次） | `BidiscBohr.Anchor.Center.explicit_upper_150` | 精确有理半角模型至 150 次截断的严格上界核验。 |
| 62 位上端点显式 Schur 反例（$S = 10^{64}$） | `BidiscBohr.Witness.sharp_explicit_schur` | $\mathbb{Q}(i)$ 上显式有理 Schur 函数在 $r_+ = (A+2)/10^{62}$ 处 150 次即违反 Bohr 不等式。 |

全部 8 条顶层定理均由 [tools/FinalAudit.lean](tools/FinalAudit.lean) 验证仅依赖 `[propext, Classical.choice, Quot.sound]`。

## 仓库目录结构

Git 仅追踪 Lean 源码、验证脚本、文档与论文（编译产物 `.olean` / `.ilean` / `.lake` / `build` 均已通过 `.gitignore` 忽略）。

| 目录 | 文件数 | 内容 |
| --- | ---: | --- |
| `lean/core/` | 616 | 解析理论：Schur–Herglotz 归约、Carathéodory/Newman 界、Agler 酉实现、Jacobi 配对支配、高维缺陷恒等式、ODE 严格凹性、等号与稳定性 |
| `lean/axis/` | 2,976 | 一维终端角度覆盖（`raw/` 与 `difference/` 差分证书）与 `PolarTerminal` |
| `lean/matrices/` | 3,667 | 十次 SDP、变量交换对称性（`zswap/`）、64 个方向 0 立方体（`whole-cubes/`）、117 个基备忘（`phase-memos/`）与 504 个切三角形相位顶点（`whole-vertices/`） |
| `lean/schurcert/` | 2,143 | 全部 63 个宽模态 Schur 补半正定证书（`SchurWide00`–`SchurWide62`） |
| `lean/witness/` | 2 | Cayley 变换 Schur 反例（`CayleyViolation.lean`、`SharpCayley.lean`） |
| `lean/final/` | 19 | 顶层汇合模块（`ZSwapAll`、`AllDirection0Cubes`、`PhaseVerticesGroup00`–`13`、`AllPhaseVertices`、`PhaseTargetBridge`、`Bohr135Final`） |
| `tools/` | 2 | 验收与公理审计门禁（`FinalAudit.lean`）及可复现验证脚本（`verify_release.py`） |
| `docs/` | 4 | 中英文形式化状态、SHA-256 `source_inventory.json` 与服务器验证回执 |
| `paper/` | 2 | 英文论文（`bidisc-bohr-radius.tex` 与 `bidisc-bohr-radius.pdf`） |

完整验证闭包共包含 **9,421 个 Lean 4 模块**；在剥离注释与字符串后的全量词法扫描中，`sorry`、`admit`、`axiom`、`unsafe`、`opaque`、`partial`、`native_decide`、`implemented_by` 与 `extern` 全部为 **0 命中**。

## 复现编译与审计

固定环境为 Lean `4.33.1`（`leanprover/lean4:v4.33.1`）、固定 `C59a`（`https://github.com/Jac0xb/c59a-bidisc-bohr-lean`，提交 `cc352bb1933f15db0ffee7ba0632c93d5b154bb2`）及 Mathlib `v4.33.1`（提交 `0df444a360eaa60ab8c11dca51a86af692955474`，已在 `lake-manifest.json` 中锁定）。

```bash
git clone https://github.com/intern233/bidisc-bohr-radius.git
cd bidisc-bohr-radius
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
lake build c59a
python3 tools/verify_release.py --build --jobs 8 --output verification-receipt.json
```

大量 `*Data.lean`、`*Check.lean` 与 `AD*.lean` 文件为 Lean 内核直接检验的有理/整数证书，属于证明源码；复现全部核验不依赖外部数值求解器。服务器验证回执记录在 [docs/validation-2026-12-07.json](docs/validation-2026-12-07.json)。

## 相关工作

同期独立公开的 AI 辅助预印本（由 `jiuxun9x` 维护，*An exact characterization of the Bohr radius of the bidisc*，[release v1.0.0](https://github.com/jiuxun9x/exact-value-of-the-bohr-radius-of-the-bidisc/releases/tag/v1.0.0)，2026 年 12 月 3 日）给出了相同的 $K_2$ 变分刻画、22 位有理包围及基于 Python/Node.js/C++ 的计算证书（未做形式化验证）。两项工作均基于二维 Agler 压缩与精确矩阵 Herglotz 扰动恒等式，但本工作采用不同的十次 SDP 相位定位与混合频率 Fourier 符号下界路线，进一步证明了 $\Phi$ 的严格凹性与极值角 $\theta_*$ 唯一性、62 位有理包围、正实部类与 Schur 类等号分类及定量稳定性，并完成了严格归约至三大公理 `[propext, Classical.choice, Quot.sound]` 的完整 Lean 4 内核形式化验证。

## 发布信息

尚未指定开源许可证。正式发布前由权利人确定许可证、作者及引用信息。第三方依赖保留各自许可证。

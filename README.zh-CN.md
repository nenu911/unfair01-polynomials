# 不公平 0–1 多项式猜想：等差数列障碍与大间隙界的改进

> 中文版说明 ｜ English: [README.md](README.md)

[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24976083.svg)](https://doi.org/10.5281/zenodo.24976083)
[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24667251.svg)](https://doi.org/10.5281/zenodo.24667251)

本仓库为论文 **《Arithmetic-Progression Obstructions and Improved Large-Gap Bounds for the Unfair 0–1 Polynomial Conjecture》**（Zhiyu Jiang, 2026）的配套材料，内容包括 Lean 4 / Mathlib 形式化证明、LaTeX 源文件与编译稿，以及用于独立复算论文全部数值的 Python 校验脚本。

形式化部分与 [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) 中的 `FormalConjectures/Mathoverflow/339137.lean` 对齐，沿用其 `IsZeroOne` 谓词的定义。

---

## 1. 研究背景与主要结果

### 1.1 定义与主要结果

**定义 1.1.** 若实系数多项式 $f$ 的所有系数均属于 $\{0,1\}$，则称 $f$ 为 0–1 多项式（亦称 Newman 多项式）。若对 $f$ 的任意分解 $f=gh$（其中 $g,h$ 为首一且系数非负的多项式），均有 $g,h$ 同为 0–1 多项式，则称 $f$ 是公平的（fair）；否则称其为不公平的（unfair）。若 $f$ 的每个分解均公平，则称 $f$ 本身公平。

**猜想（不公平 0–1 多项式猜想；Letac 约 1969 年提出）.** 每个 0–1 多项式均公平。该猜想即 MathOverflow 339137 与 Green 公开问题 28 所讨论的对象。

其等价的概率表述为：若独立、有限支撑的整值随机变量 $X,Y$ 之和 $X+Y$ 在其支撑集上均匀分布，则 $X$ 与 $Y$ 各自在其支撑集上亦均匀分布。该猜想目前仍未解决。

本文建立了三项初等且自足的结构性结果：

| # | 结果 | 内容 | 与既有工作的关系 |
|---|---|---|---|
| 1 | 定理 3.1、推论 3.2 | 若 $f(0)=1$ 且 $f$ 不公平，则其去心支撑集 $\operatorname{supp}(f)\setminus\{0\}$ 含非平凡三项等差数列；因此当去心支撑集（或其互反集的去心支撑集）不含 3-AP 时，$f$ 公平，即使其含任意多个倍点对 $(i,2i)$ | 严格推广了 Hasanbegović (2026) 的无倍点对判据：当支撑集含倍点对时既有判据不再适用，而本文结果在该情形下依然有效 |
| 2 | 命题 4.1、推论 4.2 | 给出完整初等证明：不公平分解不存在次数 $\le 4$ 的因子；故次数 $\le 9$ 的 0–1 多项式（规范化 $f(0)=1$）无条件公平 | Ghidelli (2022) 提及而未证明次数 4 的结论，本文补齐并形式化 |
| 3 | 定理 5.1、推论 5.2 | 对双块多项式 $f = x^{n-d_w}w + v$（$v$ 公平），当 $n > \max\{d_w+2d_v,\ (3d_w+d_v)/2\}$ 时，$f$ 的公平性严格归约为其上尾（次数 $\le 2d_w-n$）的公平性；结合结果 2 得到无条件阈值 | 在 $d_w \ge \max\{2d_v+2,\,3\}$ 时将 Hasanbegović 的界严格降低 |

上述结果将结构判据由支撑集不含倍点对推广至支撑集不含三项等差数列，并首次将低次因子排除准则与大间隙阈值相结合，得到一个适用范围明确、可判定的无条件改进；其数值断言均可由机器复核，无需依赖人工审阅的主观确认。

**覆盖度统计**（次数 $1\le n\le 12$、$f(0)=1$ 的全部 4095 个首一 0–1 多项式）：

- 无倍点对判据（作用于 $S$ 或 $S^*$）：认证 **1360** 个（33.2%）；
- 推论 3.2 的 3-AP-free 判据：单独认证 **925** 个（22.6%；其中 162 个满足 $D(S)$ 与 $D(S^*)$ 均非空）；
- 定理 3.1 的完整障碍：认证 **2742** 个（67.0%）。

上述计数均由 `scripts/verify_theorems.py` 通过直接枚举计算得出；脚本在结果与手稿不一致时以非零状态退出。

### 1.2 大间隙界改进的精确适用范围

设无条件阈值为 $n \ge \max\{d_w+2d_v+1,\ \lfloor (3d_w+d_v)/2\rfloor+1,\ 2d_w-9\}$。该阈值严格优于 Hasanbegović 的界，当且仅当 $d_w \ge \max\{2d_v+2,\ 3\}$；在其余参数区间内与既有界取等。无条件情形下可将次数下界至多降低 9；若采用 MathOverflow 339137 已报告的次数 66 计算，至多降低 66；对于结构化尾部项，可实现线性于 $d_w$ 的阶数改进。论文 Remark 5.3 对各参数区间逐一比较，脚本亦对全部 3199 组 $(d_v,d_w)$ 进行了逐点数值校验。

---

## 2. 形式化验证与数值核验

验证由四项相互独立的检查构成，均在 CI 中随每次推送重新执行：

1. **Lean 4 编译。** 工具链与 Mathlib 固定于 `v4.33.1`，`autoImplicit = false`、`relaxedAutoImplicit = false`（与 formal-conjectures 一致），`lake --wfail build` 将警告视为错误。
2. **未完成证明检查。** CI 以正则表达式扫描 `sorry` 与 `admit`，命中即判定失败，从而排除引入未证公理的未完成证明。
3. **公理审计。** `AxiomAudit.lean` 对每条主定理执行 `#print axioms`，仅允许 `propext`、`Classical.choice`、`Quot.sound`，出现 `sorryAx` 即判定失败。
4. **数值核验。** `verify_theorems.py` 不依赖 Lean，以纯 Python 重新计算论文中的全部计数、大间隙实例与区间比较。

**注记 2.1（形式化范围界定）：** 形式化覆盖论文第 2–5 节实际使用的单向形式，并非全部命题。以下结果在手稿中证明，但不在当前形式化范围内：定理 3.1 的双分支细化（Remark 3.4 的覆盖计数以其为基础）；引理 2.1 与 2.4 的充要（iff）形式；推论 5.5（其回文分支依赖经典 Krasner–Ranulac 定理）。此外，`Unfair01Probabilistic.lean` 完整形式化了 MathOverflow 339137 与 Green 问题 28 的双向等价。

---

## 3. 仓库结构

| 路径 | 内容 |
|---|---|
| `Unfair01Structural.lean` | 第 2–5 节结构结果的形式化（约 71 KB，无 `sorry`） |
| `Unfair01Probabilistic.lean` | 多项式表述与概率表述的双向等价（约 24 KB） |
| `AxiomAudit.lean` | 全部主定理的 `#print axioms` 审计 |
| `scripts/verify_theorems.py` | 纯 Python 独立复算：次数 1–12 普查、覆盖分数、大间隙实例、Remark 5.3 区间网格 |
| `paper/unfair_01_polynomials_paper.tex` / `.pdf` | 论文源文件与编译稿（9 页） |
| `.github/workflows/verify.yml` | 上述四项检查的 CI |

**定理与 Lean 声明对照：**

| 论文结果 | Lean 声明 |
|---|---|
| 引理 2.1（提出 $x^t$；下方使用的蕴含方向） | `Unfair01Structural.isFair_X_pow_mul` |
| 引理 2.2（基本系数界；一因子为 0–1 当且仅当另一因子也是） | `Unfair01Structural.coeff_bounds_of_factorization`、`isZeroOne_right_of_left` |
| 引理 2.3（首个非整数点对） | `Unfair01Structural.exists_first_double_pair` |
| 引理 2.4（互反对称；分解转移） | `Unfair01Structural.reverse_factorization` |
| 定理 3.1（3-AP 结论） | `Unfair01Structural.exists_three_ap_of_unfair` |
| 推论 3.2（去心支撑集 3-AP-free） | `Unfair01Structural.fair_of_threeAPFree_punctured` |
| 命题 4.1（次数 $\le 4$ 的因子） | `Unfair01Structural.fair_of_natDegree_le_four` |
| 推论 4.2（次数 $\le 9$，$f(0)=1$） | `Unfair01Structural.fair_of_natDegree_le_nine` |
| 定理 5.1（大间隙尾项归约） | `Unfair01Structural.large_gap_tail_reduction` |
| 推论 5.2（无条件大间隙界） | `Unfair01Structural.large_gap_unconditional` |
| MO 339137 $\leftrightarrow$ Green 问题 28 | `Unfair01Probabilistic.mathoverflow_339137_probabilistic_iff` |

---

## 4. 本地复现

```bash
lake exe cache get
lake --wfail build
lake env lean AxiomAudit.lean
python3 scripts/verify_theorems.py
```

预期结果为：构建无警告、无 `sorry`；公理审计仅出现上述三条标准公理；Python 脚本输出 `All checks passed.` 并以状态码 0 退出。

---

## 5. 学术引用

若使用论文结果，请引用预印本（Zenodo，2026-12-08，CC BY 4.0）：

```bibtex
@misc{jiang2026unfair01preprint,
  author       = {Zhiyu Jiang},
  title        = {Arithmetic-Progression Obstructions and Improved Large-Gap Bounds
                  for the Unfair {0--1} Polynomial Conjecture},
  year         = {2026},
  doi          = {10.5281/zenodo.24976083},
  url          = {https://doi.org/10.5281/zenodo.24976083},
  note         = {Preprint}
}
```

若使用形式化代码或校验脚本，请一并引用存档软件（概念 DOI `10.5281/zenodo.24667251` 恒指向最新版本；v1.0 为 `10.5281/zenodo.24667252`，v1.1 为 `10.5281/zenodo.24667312`）：

```bibtex
@misc{jiang2026unfair01,
  author       = {Zhiyu Jiang},
  title        = {Arithmetic-Progression Obstructions and Improved Large-Gap Bounds
                  for the Unfair {0--1} Polynomial Conjecture},
  year         = {2026},
  doi          = {10.5281/zenodo.24667251},
  url          = {https://github.com/nenu911/unfair01-polynomials},
  note         = {Lean 4 / Mathlib formalization and manuscript}
}
```

---

## 6. 存档记录、学术引用与许可边界

### 6.1 存档记录

- **软件存档。** Zenodo 软件记录于 2026-11-30 发布（v1.1），DOI 由 DataCite 分配，不可回填或修改；概念 DOI 恒指向最新版本。GitHub 公开仓库另含 7 次提交（2026-11-26 至 11-30）与 `v1.0`、`v1.1` 两个标签。
- **预印本存档。** Zenodo 上已建立 *Text → Preprint* 记录，DOI `10.5281/zenodo.24976083`，2026-12-08 发布，采用 CC BY 4.0，并与软件记录相互关联。该记录使论文本身成为可引用、可被 OpenAIRE 与 Google Scholar 采集的对象，而不再仅以软件包形式存在。
- **全文公开。** 论文 `.tex` 与 `.pdf` 随仓库与 Zenodo 存档包一并公开，任何一方均可在任意时间取得同一版本。
- **可复现证据。** Lean 源码、CI 配置与 Python 校验脚本构成可被第三方独立执行的证据，其效力不依赖作者的声明。
- **存档镜像。** Software Heritage 已于 2026-12-08 归档，入口为 <https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/nenu911/unfair01-polynomials>；每次推送后可取得对应 snapshot 与 SWHID。
- **检索入口。** <https://nenu911.github.io/unfair01-polynomials/> 为带 Highwire `citation_*` 元数据与 PDF 直链的引文页，可被 Google Scholar 索引；arXiv 上线或期刊见刊后可撤除，以避免重复索引。

### 6.2 许可协议与形式化证据的效力边界

从知识产权与学术规范的角度看，任何开放许可、DOI 标识符或机器形式化证明均仅保护文本与代码的具体表达形式，而不能对抽象的数学命题或证明思想本身施加排他性独占。在现行学术发表体系下，确立研究优先权与可追溯性主要依赖以下四项客观机制：通过第三方时间戳固定公开时间、建立可公开检索的全文存档、以许可协议明确文本署名义务，以及提供可独立复现的形式化验证代码。

按此四项衡量，当前状态如下：

| 事项 | 现状 | 说明 |
|---|---|---|
| **许可范围** | 根 `LICENSE` 为 MIT（代码与脚本）；`paper/LICENSE` 为 CC BY 4.0（论文文本）；Zenodo 预印本记录声明 CC BY 4.0 | 分许可已落实。CC BY 仅要求署名，不禁止演绎，亦不构成对数学命题的独占 |
| **存档类型** | 已有 *Text/Preprint* 与 *Software* 两类记录 | 学科检索可见性的主要缺口已消除，剩余差异仅在 arXiv 的圈内检索习惯 |
| **arXiv 版本** | 已获 `math.NT` 背书，2026-12-17 已提交；审核/公告中，正式编号待分配 | 公告上线后补入正式编号与链接；当前引用仍以 Zenodo DOI 为准 |
| **作者身份标识** | `CITATION.cff` 仅含电子邮箱，尚无 ORCID | 同名作者情形下可能影响引用归属的判定 |
| **引用要求强度** | README 与 CFF 中的 please cite 属请求而非许可条件 | 对未标注来源的转载缺乏明确约束 |
| **手稿自身标识** | `.tex` 未含版权行与 DOI 行 | PDF 单独流出时无法自证来源；为避免与已存档 PDF 的 md5 不一致，该修订留待下一版 |

另需说明：Git 提交时间取自本地时钟，可被修改；可依赖的时间戳应以上述 DOI 记录与存档包为准。

### 6.3 存档渠道的现状与后续安排

**已完成**

- Zenodo *Text/Preprint* 记录：`10.5281/zenodo.24976083`，2026-12-08，CC BY 4.0，与软件记录 `10.5281/zenodo.24667312` 相互关联；
- arXiv `math.NT` 背书：2026-12-16 获 Peter Müller 背书，arXiv 官方邮件确认；2026-12-17 已提交（临时编号 `submit/8517103`，CC BY 4.0），审核/公告中；
- 分许可：`paper/LICENSE` 为 CC BY 4.0 全文，根 `LICENSE` 仍为 MIT，仅覆盖代码与脚本，边界已在第 7 节写明；
- Software Heritage 归档：已生成 snapshot，入口见 6.1；
- GitHub Pages 引文页：已上线，入口见 6.1。

**待办**

- MathOverflow 339137 的答案草稿见 `docs/mo-339137-answer.md`，需由作者本人发布。该问题的关注者基本覆盖本猜想的活跃研究者，答案本身即可构成带日期的公开记录；
- 向 `google-deepmind/formal-conjectures` 提交 PR，将形式化并入 `339137.lean` 或新增文件；CI 通过及维护者审阅可视为代码层面的第三方确认，亦有助于日后申请 arXiv 背书；
- arXiv 公告上线后，在 README 与引文页补入正式编号和链接，并更新 MathOverflow 答案草稿中的引用信息；如审核要求修改则按要求处理；
- PDF 首页 DOI 行的补入，与下一次改稿一并处理；
- 正式预印本平台（可选）：HAL（<https://hal.science>，对国外作者开放，设数学版块，可分配 DOI）、Preprints.org / Research Square（Crossref DOI，审核约 24–48 小时）、ChinaXiv（中国科学院，国内检索生态较为友好）；

不建议使用 viXra：其无需审核，但信誉成本较高，会削弱研究工作的可信度信号。

若发现未标注来源的使用，可依据 DOI 时间戳、存档包校验值（`.zip` 附 md5）与形式化实现的差异作为证据，向期刊编辑部、存档平台或作者所属单位提出。

---

## 7. 许可

- **代码与脚本**（`.lean`、`scripts/`、CI 配置）：**MIT**，见 [LICENSE](LICENSE)。允许使用、修改与再发布，条件是保留版权声明与许可声明。
- **论文文本**（`paper/` 下的 `.tex`、`.pdf`）：**CC BY 4.0**，见 [paper/LICENSE](paper/LICENSE)。转载须署名，不禁止演绎——与 MIT 的差别仅在于强制署名，二者均不构成对数学命题的独占。

Zenodo 预印本记录采用 CC BY 4.0 声明；软件记录（v1.0 / v1.1）发布时采用 MIT，历史版本不受影响。

## 8. 版本与联系方式

- 预印本 DOI：`10.5281/zenodo.24976083`（2026-12-08）
- 软件概念 DOI：`10.5281/zenodo.24667251`（恒指向最新版本）
- 软件 `v1.0`：`10.5281/zenodo.24667252` ｜ `v1.1`：`10.5281/zenodo.24667312`
- 仓库：<https://github.com/nenu911/unfair01-polynomials>
- 作者：Zhiyu Jiang ｜ zhiyujiang962@gmail.com

手稿附有 AI 使用声明：AI 工具用于文献检索、符号验算与 Lean 形式化草拟，全部数学陈述、证明与参考文献由作者独立核验并负责。

# 不公平 0–1 多项式猜想：等差数列障碍与大间隙界的改进

> 中文版说明 ｜ English: [README.md](README.md)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24667251.svg)](https://doi.org/10.5281/zenodo.24667251)

本仓库是论文 **《Arithmetic-Progression Obstructions and Improved Large-Gap Bounds for the Unfair 0–1 Polynomial Conjecture》**（Zhiyu Jiang, 2026）的配套材料：Lean 4 / Mathlib 形式化证明、LaTeX 源文件与编译稿、以及一个可独立重算论文全部数字的 Python 校验脚本。

形式化部分与 [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) 中的 `FormalConjectures/Mathoverflow/339137.lean` 对齐，沿用其 `IsZeroOne` 谓词的定义。

---

## 1. 它解决了什么问题

**问题本身。** 一个实系数多项式若每个系数都取 0 或 1，称为 **0–1 多项式**（也叫纽曼多项式）。若它分解为两个首一、系数非负的多项式之积 $f = gh$，且 $g,h$ 也都是 0–1 多项式，则称这个分解是**公平的**（fair）；否则是**不公平的**。若 $f$ 的每个分解都公平，就说 $f$ 本身公平。

> **不公平 0–1 多项式猜想**（Letac 约 1969 年提出；MathOverflow 339137；Green 公开问题 28）：每个 0–1 多项式都是公平的。

它的等价概率表述是：若独立、有限支撑的整值随机变量 $X,Y$ 之和 $X+Y$ 在其支撑集上均匀分布，则 $X$ 与 $Y$ 各自也必在其支撑集上均匀分布。猜想整体仍未解决。

**本文补的是三块结构性的、初等的、自足的砖：**

| # | 结果 | 一句话内容 | 相对已有工作的位置 |
|---|---|---|---|
| 1 | 定理 3.1、推论 3.2 | 不公平性会在**第一个非整数点对**处强制产生一个非平凡的**三项等差数列**；因此去心支撑集（或其互反集的去心支撑集）不含 3-AP 的 0–1 多项式一律公平，**即使它含任意多个倍点对 $(i,2i)$** | 严格覆盖 Hasanbegović (2026) 的"无倍点对"判据：后者在不含倍点对时是空条件 |
| 2 | 命题 4.1、推论 4.2 | 完整初等证明：不公平分解不可能有次数 $\le 4$ 的因子；于是**次数 $\le 9$ 的 0–1 多项式无条件公平**（规范化 $f(0)=1$） | Ghidelli (2022) 只"提及而未证明"次数 4 的结论，本文补齐并形式化 |
| 3 | 定理 5.1、推论 5.2 | 双块多项式 $f = x^{n-d_w}w + v$（$v$ 公平）在 $n > \max\{d_w+2d_v,\ (3d_w+d_v)/2\}$ 时，公平性可**严格归约**到次数 $\le 2d_w-n$ 的上尾；结合结果 2 得到无条件阈值 | 把 Hasanbegović 的 $n \ge \max\{d_w+2d_v,\,2d_w\}$ 在 $d_w \ge \max\{2d_v+2,\,3\}$ 时严格压低 |

**三个结果合起来的意义：** 猜想被攻克的典型路线要么是"验证到某个次数"（计算，且不可扩展），要么是"找结构判据"（可扩展，但覆盖窄）。本文把结构判据从"支撑集不含倍点对"推进到"支撑集不含 3-AP"，并第一次把低次因子界限与大间隙阈值拼在一起，得到一个**可判定的、带明确适用区间的**无条件改进——而且改进的每一格都能由机器检查，不是靠"作者相信"。

**覆盖度数字**（次数 $1\le n\le 12$、$f(0)=1$ 的全部 4095 个首一 0–1 多项式）：

- 无倍点对判据（对 $S$ 或 $S^*$）：认证 **1360** 个（33.2%）
- 推论 3.2 的 3-AP-free 判据：单独认证 **925** 个（22.6%，其中 162 个的 $D(S)$ 与 $D(S^*)$ 都非空）
- 定理 3.1 的完整障碍：认证 **2742** 个（67.0%）

这些数字全部由 `scripts/verify_theorems.py` 现算，脚本在数字漂移时以非零码退出。

### 大间隙改进的确切边界（避免过度宣传）

设无条件阈值为 $n \ge \max\{d_w+2d_v+1,\ \lfloor (3d_w+d_v)/2\rfloor+1,\ 2d_w-9\}$。它**严格**优于 Hasanbegović 的界，当且仅当 $d_w \ge \max\{2d_v+2,\ 3\}$；其余区间与原界打平。无条件最多省 **9** 度；若采用 MathOverflow 339137 已报告的次数 66 计算，最多省 **66** 度；对结构化尾部还能省线性多个 $d_w$。论文 Remark 5.3 把这几个区间逐一对比，脚本也逐点复核（3,199 组 $(d_v,d_w)$ 全部一致）。

---

## 2. 凭什么相信这些结论

不是"相信作者"，而是四条彼此独立的检查，全部在 CI 里每次 push 重跑：

1. **Lean 4 编译通过。** 工具链与 Mathlib 钉在 `v4.33.1`，`autoImplicit = false`、`relaxedAutoImplicit = false`（与 formal-conjectures 一致），`lake --wfail build` 把警告当错误。
2. **零 `sorry`。** CI 用正则扫描 `sorry` / `admit`，命中即失败；因此不存在"先用占位符糊过去"的定理。
3. **公理审计。** `AxiomAudit.lean` 对每条主定理执行 `#print axioms`，只允许 `propext`、`Classical.choice`、`Quot.sound`，出现 `sorryAx` 即失败。
4. **数字独立复算。** `verify_theorems.py` 不依赖 Lean，用纯 Python 重算论文里的每一个计数、每个大间隙实例、每处区间比较。

**诚实划界（重要）：** 形式化覆盖的是论文第 2–5 节实际用到的**单向形式**，不是全部命题。以下只在纸面证明，未形式化：定理 3.1 的双分支细化（Remark 3.4 的覆盖计数依赖它）、引理 2.1 与 2.4 的 `iff` 形式、以及推论 5.5（其回文分支引用经典 Krasner–Ranulac 定理）。`Unfair01Probabilistic.lean` 另外完整形式化了 MathOverflow 339137 与 Green 问题 28 的双向等价。

---

## 3. 仓库结构

| 路径 | 内容 |
|---|---|
| `Unfair01Structural.lean` | 第 2–5 节结构结果的形式化（约 71 KB，无 `sorry`） |
| `Unfair01Probabilistic.lean` | 多项式表述 $\leftrightarrow$ 概率表述的双向等价（约 24 KB） |
| `AxiomAudit.lean` | 全部主定理的 `#print axioms` 审计 |
| `scripts/verify_theorems.py` | 纯 Python 独立复算：次数 $1$–$12$ 普查、覆盖分数、大间隙实例、Remark 5.3 区间网格 |
| `paper/unfair_01_polynomials_paper.tex` / `.pdf` | 论文源文件与编译稿（9 页） |
| `.github/workflows/verify.yml` | 上述四项检查的 CI |

**定理 ↔ Lean 声明对照：**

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

预期：构建零警告零 `sorry`；公理审计只出现标准公理；Python 脚本打印 `All checks passed.` 并以 0 退出。

---

## 5. 如何引用

若使用本形式化或其验证的结果，请引用下方存档记录（arXiv 预印本上线后请一并引用；概念 DOI `10.5281/zenodo.24667251` 恒指向最新版；v1.0 的版本 DOI 为 `10.5281/zenodo.24667252`，v1.1 为 `10.5281/zenodo.24667312`）：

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

## 6. 优先权、引用与防剽窃：现状与边界

这一节把"这份工作如何证明是自己的、别人抄了会怎样"讲清楚，避免两种误读：一是以为公开了就等于受保护，二是以为 MIT 许可可以随便搬论文。

### 6.1 已经具备的在先证据

- **第三方时间戳。** Zenodo 记录于 2026-11-30 发布（软件类型，v1.1），DOI 由 DataCite 铸造，不可回填、不可篡改；概念 DOI 恒指向最新版本。GitHub 公开仓库另有 7 次提交（2026-11-26 至 11-30）与 `v1.0`、`v1.1` 两个 tag。
- **全文公开。** 论文 `.tex` 与 `.pdf` 随仓库和 Zenodo 压缩包一起公开，任何人可在任意时刻取到同一版本；文本可比对，事后"独立发现"的主张会撞上公开记录。
- **可执行的核验物。** Lean 源码 + CI + Python 校验脚本构成一份"能被第三方独立重跑"的证据。这比时间戳更强：抄走文字容易，抄不走"能编译、能过公理审计、数字逐项对得上"。
- **引用机制。** `CITATION.cff`、README 的 How to Cite、BibTeX 条目均已就位。

### 6.2 但现有协议防不住什么

必须直说：**没有任何许可、DOI 或形式化能阻止"想法"被剽窃。** 版权只保护表达，不保护数学思想与定理本身；这是法律层面的硬边界，不是本仓库的疏漏。能做的上限是四条：抢先公开形成在先证据、让文本可检索便于取证、用许可与学术规范约束转载、用形式化让"重证"可核对。按这四条衡量，当前状态是：

| 缺口 | 现状 | 后果 |
|---|---|---|
| **许可错配** | 整仓（含 `paper/` 的 `.tex` 与 `.pdf`）只有一份 MIT | MIT 授予复制、修改、再发布、再许可、销售的权利，**唯一义务是保留版权声明与许可声明**（其中含作者姓名），但不要求引用、不禁止改写、也不要求声明改动。因此"整段搬走并附上 MIT 声明"在许可层面即合规；而"改写后署自己的名"这一真正的学术剽窃，MIT 完全约束不到。用软件许可覆盖论文文本，等于自己放弃了最该保留的那项约束 |
| **存档类型** | Zenodo 记录类型是 *Software* | 数学同行按 arXiv / 期刊检索，不搜"软件"记录；优先级在学科内的可见度偏低 |
| **无预印本** | arXiv 需背书，暂无任何预印本平台记录（替代路径见 6.3） | 缺一个学科共同体认得的公开时间戳与可检索入口；Zenodo 的 *Software* 记录不会被当作预印本 |
| **身份消歧** | 仅 `CITATION.cff` 里一个 Gmail；无 ORCID | "Zhiyu Jiang" 同名者多，引用归属易混，也削弱"这是我"的举证 |
| **声明强度** | README 与 CFF 只有 "please cite" | 这是**请求**而非**条件**；对未引用转载没有明确立场 |
| **稿件自身** | `.tex` 里没有版权行、DOI 行或 preprint 标记 | PDF 单独流出时无法自证来源与版本 |

另需注意：Git 提交时间是本地时钟，可被伪造；真正可靠的只有 Zenodo 的发布时间与 DOI 记录。举证时应以 DOI/存档包为准，而不是 commit 时间。

### 6.3 没有 arXiv 时怎么补优先权（按性价比排序）

arXiv 新账号需要背书（endorsement；2026 年 1 月起机构邮箱不再单独算数）。背书只确认"投稿者是真实研究者"，并不评审结论。若一时拿不到，下面几条组合起来能覆盖绝大部分作用，**而且都不需要任何人替你说话**。

**今天就能做（完全自控）**

1. **分许可。** 代码保持 MIT；`paper/` 下的文本改用 CC BY 4.0（允许转载但强制署名），若不愿被改编则 CC BY-NC-ND 4.0。许可证只对"转载文本"有意义，对"重证定理"仍然无效。
2. **Zenodo 增发一条 *Text/Preprint* 记录**（只放 PDF，类型选 Text → Preprint），与现有 Software 记录互链。十分钟，立刻得到一个"预印本"类型、带 DOI、被 OpenAIRE 收割的记录。
3. **Software Heritage 存档仓库。** 在 <https://archive.softwareheritage.org/save/> 提交仓库 URL，得到 SWHID：独立于 GitHub 的永久存档与时间戳，引用时可与 DOI 并列。
4. **PDF 首页加一行** `Preprint — 2026-11-30 — doi:10.5281/zenodo.24667251`，并在 `.tex` 里补版权行；单独流出的 PDF 从此能自证出处。
5. **GitHub Pages 加 Highwire `citation_*` meta 标签**（title / author / date / pdf_url）。Google Scholar 会把这样的页面当论文页索引——没有 arXiv 时，这是让论文进入学术搜索最直接的一步。

**需要一次公开动作（不是背书）**

6. **在 MathOverflow 339137 补一条答案**：三个结果各一句话，附仓库与 DOI 链接，注明证明已形式化。这个问题的关注者基本就是这个猜想的全部活跃研究者；答案自带公开日期，是圈内最有效的"我先说了"。
7. **给 `google-deepmind/formal-conjectures` 提 PR**，把形式化并入 `339137.lean` 或新增文件。CI 通过 + 维护者 review 就是代码层面的第三方确认；merged PR 也会成为日后申请 arXiv 背书的资本（背书人只需确认你是活跃贡献者）。

**确实需要一个预印本平台（均无需背书）**

8. **HAL**（<https://hal.science>）：法国国家开放存档，对国外作者开放，有数学版块，版块审核通常几天，可挂 DOI，被 Google Scholar / BASE / OpenAIRE 收录。
9. **Preprints.org**（MDPI）或 **Research Square**：多学科、免费、Crossref DOI、24–48 小时审核。
10. **ChinaXiv**（中科院，<https://chinaxiv.org>）：中文语境、有"网络首发"时间戳，对国内查重与检索生态更友好。

**不建议**：viXra。无需审核，但信誉成本高，反而削弱"这份工作值得认真对待"的信号。

**仍可后补**：等 MO 答案或 merged PR 出现后再申请 arXiv 背书，通过率会高得多；届时有真正的学科时间戳，再在 Zenodo 补 `is supplemented by` 关联即可。

**发现未引用的使用怎么办**：以 DOI 时间戳 + 存档包（`.zip` 有 md5）+ 形式化差异为证据，向期刊编辑、平台或作者单位举报即可；本仓库的结构让"抄了哪一段"的比对成本很低。

> 一句话结论：现有设置已经能证明"这份工作先公开于 2026-11-30、内容可逐字核验"，足以支撑优先权主张；但它**不是**防剽窃的法律屏障——MIT 覆盖论文文本反而是个漏洞。补一条预印本记录（Zenodo Text/Preprint 或 HAL）与分许可是性价比最高的两步；arXiv 缺背书不致命，MO 答案 + 上游 PR 反而更能替代它。

---

## 7. 许可

当前：整仓 **MIT**（见 [LICENSE](LICENSE)）。即允许自由使用、修改、再发布，条件是保留版权与许可声明。

**注意**：MIT 是软件许可，用作论文文本的许可并不合适，且不构成引用要求。正文的学术使用请遵循第 5、6 节的引用约定；计划中的分许可（代码 MIT + 论文 CC BY 4.0）见 6.3。

## 8. 版本与联系

- 概念 DOI：`10.5281/zenodo.24667251`（恒指向最新版）
- `v1.0`：`10.5281/zenodo.24667252` ｜ `v1.1`：`10.5281/zenodo.24667312`
- 仓库：<https://github.com/nenu911/unfair01-polynomials>
- 作者：Zhiyu Jiang ｜ zhiyujiang962@gmail.com

手稿附有 AI 使用声明（按其目标期刊 *Integers* 的编辑部政策撰写）：AI 工具用于文献检索、符号验算与 Lean 形式化草拟，全部数学陈述、证明与参考文献由作者独立核验并负责。
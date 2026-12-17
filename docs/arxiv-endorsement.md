# arXiv 背书：2026 年规则下的可行路径

> **状态（2026-12-17）：已办结。** 2026-12-16 获 Peter Müller 的 `math.NT` 背书，arXiv 官方邮件确认；2026-12-17 已提交（临时编号 `submit/8517103`，CC BY 4.0），审核/公告中，正式编号待分配。以下规则、候选人与模板保留为过程记录，无需继续发送背书请求。
>
> 本文件是操作手册，不是承诺。规则以 arXiv 官方页面为准：
> <https://info.arxiv.org/help/endorsement.html>。

## 1. 先确认：你确实只剩"个人背书"这一条路

arXiv 的背书规则在 2025-12-10（数学）和 2026-01-21（全站）改过两次：

- **机构邮箱不再单独构成凭证**。2026-01-21 起，arXiv 明确"不再接受机构邮箱作为新作者的唯一背书条件"。
- **数学的自动背书**要求同时满足两条：账号绑定机构邮箱，且你已有一篇被 arXiv 数学版块接受的论文的署名。
- 两条都不满足 → 只剩 **personal endorsement**（个人背书）。
- 背书**按分类**授予：math.NT 的背书不能用于 math.CO，换分类要重新走一遍。
- **背书资格看的是"数学大域"**：arXiv 明确，能为 math.NT 背书的人需要在 math.AC, math.AG, math.AP, …, math.NT, …, math.ST 中**任一类累计 4 篇**，且这些论文的提交时间早于 3 个月前、晚于 5 年前。注意是 4 篇，不是 1 篇——这直接决定了谁能帮你。

## 2. 机制：一次提交换一个六位码

1. 用 arXiv 账号**开始一次新提交**，选定分类（例如 math.NT）。
2. arXiv 会发一封 endorsement request 邮件，里面有**一个链接**和**一个六位字母数字码**（如 `AB12CD`）。
3. 把这个码发给愿意背书的人。对方登录后在 <https://arxiv.org/auth/endorse> 输入，选择"愿意/不愿意"。
4. **每个分类至少一个正面背书**，该分类才算通过。
5. 对方即使拒绝，也不会告诉你原因；未回复等于弃权。

关键点：**背书不是评审**。arXiv 对背书人的原话是"不必细读，也不必验证工作是否正确，只需确认论文属于该领域"。所以对方答应的心理门槛，远低于"当我审稿人"。

**码不一定靠邮件拿。** arXiv 会把六位码同时显示在一个页面上：

```
https://arxiv.org/auth/need-endorsement.php?category_id=math.NT
```

（从提交页的 "request endorsement" 链接进入，URL 里会带 `tapir_dest`，去掉也能打开。）所以邮件丢失或进垃圾箱，不影响你继续——**码在页面上直接可见**，标题是 "Endorsement needed for math.NT"。

## 3. 找谁：三条线，按成功率排序

### 3.1 引用链（最有效）

你论文里已经点名了四位直接对话者。他们收到信时，看到的是"这篇工作引用了我的结果、并推进了它"，而不是陌生人的群发。

| 人选 | 论文 | 分类 | 为什么是他 | 资格判断 |
|---|---|---|---|---|
| **Kevin G. Hare**（滑铁卢大学，kghare@uwaterloo.ca） | arXiv:2307.07363 | math.NT | 低次候选因子的计算基准；本文的次数 ≤4 结论直接接在他工作后面 | 在 math 域发表多篇，2023-07 那篇落在 3 个月–5 年窗口内，**大概率满足 4 篇**——首选 |
| **Luca Ghidelli** | arXiv:2209.09843 | math.PR（cross-list math.NT） | 本文补齐了他"提及而未证明"的次数 4 结论——最自然的致谢理由 | 需核实数学域是否累计 4 篇；若不足，**没有背书资格** |
| **Emina Hasanbegović** | arXiv:2611.14596 | math.GM | 本文正面回答了她关于 large-gap 界的公开问题 | 2026-11 提交、可见论文仅此一篇，**很可能不够 4 篇**，需先查资格 |
| **Max Alekseyev** | MO 339137 的计算（deg ≤ 26） | math.CO / math.NT | 他在这个问题的计算推进里是主要贡献者，数学域论文很多 | 大概率满足 4 篇，且属"读过你工作的人" |
| **T. N. Xuan / D. H. Pham / H. P. Lan** | arXiv:2609.09215 | math.NT | 同领域新近作者 | 新作者通常**尚无背书资格**，优先级低 |
| **MathOverflow 339137 的答题者** | — | math.NT | 他们就是这个问题的活跃研究者，且你的答案会先出现在那里 | 需逐个用下面的工具确认 |

### 3.2 用 arXiv 自己的工具确认资格

打开任一候选论文的摘要页，**页面最底部**有链接：

> **Which authors of this paper are endorsers?**

登录后点击，会列出该文作者中**谁能在该分类背书**。这是唯一权威的资格查询方式——教授头衔、h-index、是否认识你，都不影响这个自动判定。先查，再写信，避免白写。

资格判定的大致条件（arXiv 自述）：在数学背书域内累计 4 篇、提交时间在"3 个月前到 5 年内"、且自己在该域已被背书。人数门槛比想象的高，所以名单要按这个筛。

邮箱怎么找：论文 PDF 首页、作者主页、`arXiv` 摘要页 "Submission history" 里的 view email（提交人邮箱）、或 zbMATH 作者条目。不要用猜测的地址。

### 3.3 社区线（弱一些，但可以叠加）

- **先发 MathOverflow 339137 的答案**（稿子在 `docs/mo-339137-answer.md`），隔一两天再给看过答案的人写信："我在 339137 下写了这个结果，想投 math.NT，如果您觉得位置合适，能否背书？" —— 这就从"陌生人"变成"读过你东西的人"。
- **Lean Zulip / formal-conjectures 的 PR**：适用于 math.LO 或 cs.LO 的 cross-list，主分类仍建议 math.NT。

## 4. 信怎么写

一封有效的请求信只有五件事：

1. 主题行写明分类：`arXiv endorsement request, math.NT`；
2. 一句自我介绍（独立研究者，做 0–1 多项式）；
3. **他哪篇论文的哪一点**让你写这封信；
4. 论文做什么（3–4 句，具体到定理，不要"创新性很强"这类话）+ PDF/DOI 链接；
5. 背书码 + 一句"不回复也完全没问题"。

**禁忌**（arXiv 明文）：不要一次群发多位、不要反复催促同一人、不要请第三方代投、不要找 arXiv 员工求豁免。跟进最多一次，隔 7–10 天。

### 模板 A：给 Hare（math.NT）

```
Subject: arXiv endorsement request, math.NT

Dear Professor Hare,

I am an independent researcher working on the unfair 0-1 polynomial conjecture.
Your computational paper (arXiv:2307.07363) is the reference point for what is
currently known about low-degree candidate factors, and the note below builds
directly on it.

I give an elementary proof that no unfair factorization has a factor of degree
at most 4 - the bound Ghidelli records without proof - whence every 0-1
polynomial of degree at most 9 is fair. The same method sharpens the large-gap
threshold of Hasanbegovic (arXiv:2611.14596). The structural theorems are
formalized, sorry-free, in Lean 4 / Mathlib.

Paper (9 pages): https://doi.org/10.5281/zenodo.24976083
Code: https://github.com/nenu911/unfair01-polynomials

I am making a first submission to math.NT and need an endorsement. If you are
willing, the six-character code is XXXXXX and can be entered at
https://arxiv.org/auth/endorse. If you would rather not, or would prefer not to
reply, that is completely fine - I will not follow up more than once.

Thank you for your time.

Best regards,
Zhiyu Jiang
zhiyujiang962@gmail.com
```

### 模板 B：给 Ghidelli（补他未证的次数 4）

第一段改为：

```
Your 2022 survey (arXiv:2209.09843) notes, without proof, that factors of
degree at most 4 can be ruled out combinatorially. Section 4 of the note below
supplies that proof, together with a Lean 4 formalization, and uses it to push
the unconditional fairness bound to degree 9.
```

### 模板 C：给 Hasanbegović（math.GM）

第一段改为：

```
Your Theorem 4 gives the two-block bound n >= max{d_w + 2 d_v, 2 d_w} and asks
whether it can be improved. The note below answers that question below 2 d_w:
for n > max{d_w + 2 d_v, (3 d_w + d_v)/2} the fairness of f reduces to that of
its upper tail, which with the degree-9 bound gives an unconditional threshold
that is strictly lower whenever d_w >= max{2 d_v + 2, 3}.
```

若她的资格只在 math.GM，就投 math.GM（内容合规），之后再申请 cross-list 到 math.NT。

## 5. 预期与节奏

- 一周无回复 → 换下一位；对同一人最多再发一次，措辞只有一句："just following up once in case the earlier message was missed"。
- 被拒不必解读成对论文的否定：对方只被要求判断"是否属于本领域"，多数拒绝源于"不认识这个人"。
- 现实概率：引用链上的人回复率通常高于冷邮件；同时联系 3–4 位是合理范围（分别写，不抄送）。

## 6. math.NT 走不通时

1. **换 math.GM**：Hasanbegović 是直接对话者，且该分类门槛低、审核快；缺点是读者少，之后可申请 cross-list。
2. **换 math.CO**：若 Hare 或 Ghidelli 在 math.CO 具备资格（同样用"Which authors are endorsers"确认）。
3. **走期刊**：*Integers* 已在目标内；审稿人若认可，往往愿意背书——这是最慢但最稳的路径。
4. **走 formal-conjectures**：PR 合并后你有一份公开的、CI 验证过的贡献记录，再申请背书时"你是谁"这个问题就自动解决了。

## 7. 明确不要做

- 不要伪造或借用机构邮箱、挂靠单位。arXiv 身份政策写得很清楚：可**立即并永久**封禁。
- 不要请第三方代投（proxy submission）。
- 不要给 arXiv 员工写信要求豁免——政策明文不受理。
- 不要同一封信同时发给十个人；arXiv 明确称之为不当行为。

## 8. 当时的准备步骤（已办结）

1. 决定主分类（建议 math.NT；备选 math.GM）。
2. 挑 3 位候选人，逐一用 "Which authors of this paper are endorsers?" 确认资格，并找到邮箱。
3. 在 arXiv 开始一次提交、选定分类；打开 `https://arxiv.org/auth/need-endorsement.php?category_id=math.NT` 拿到六位码（页面上直接显示，不必等邮件），然后按模板 A/B/C 分别发信。

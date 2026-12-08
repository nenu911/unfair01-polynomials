# Draft answer for MathOverflow 339137

> 用法：这是给 <https://mathoverflow.net/questions/339137/> 的答案草稿（英文，MO 用英文）。
> 发布前只需把最后一段的链接换成最终版本；其余可直接贴。**没有替你发**，因为发帖要用你的账号。
> 注意 MO 的惯例：答案要回答问题本身，不能只贴论文摘要；下面按这个写的。

---

Three elementary structural facts seem to be new here; a full write-up with proofs, plus a
`sorry`-free Lean 4 / Mathlib formalization, is at <https://doi.org/10.5281/zenodo.24976083>.

Write $f = gh$ with $g,h$ monic and nonnegative coefficients, and let $b_i, c_i$ be the
coefficients of $g$ and $h$. Following Hasanbegović (arXiv:2611.14596), call $i>0$ a
*doubling pair* if $b_i, c_i \in (0,1)$. His criterion is: $f$ is fair whenever it has no
doubling pair. The three points below sharpen that, and then use the sharpening on the
two-block large-gap question he leaves open.

**1. A local obstruction at the first non-integer pair.** If $f$ is unfair and $f(0)=1$,
then the punctured support $\operatorname{supp}(f)\setminus\{0\}$ contains a non-trivial
three-term arithmetic progression. Consequently $f$ is fair whenever
$\operatorname{supp}(f)\setminus\{0\}$, or the punctured support of its reciprocal, is
3-AP-free — even if $f$ has arbitrarily many doubling pairs $(i,2i)$. For example
$1+\sum_{j=0}^{t} x^{2^j}$ has $t$ doubling pairs and is nevertheless settled by the 3-AP
criterion, while the no-doubling-pair criterion says nothing about it. The obstruction is
local: it only looks at the coefficient pairs at the first index where a pair becomes
non-integral.

**2. No factor of degree $\le 4$.** A complete elementary argument (finite case analysis on
the low coefficient pairs) shows that an unfair factorization cannot have a factor of degree
$\le 4$. Hence every $0$–$1$ polynomial of degree $\le 9$ with $f(0)=1$ is unconditionally
fair. Ghidelli (arXiv:2209.09843) records this degree-4 bound without proof.

**3. The large-gap threshold.** For two-block $f(x)=x^{n-d_w}w(x)+v(x)$ with $v$ fair, if
$n>\max\{d_w+2d_v,\ (3d_w+d_v)/2\}$ then fairness of $f$ reduces strictly to fairness of its
upper tail, of degree at most $2d_w-n$. Feeding in point 2 gives the unconditional bound
$n\ge\max\{d_w+2d_v+1,\ \lfloor(3d_w+d_v)/2\rfloor+1,\ 2d_w-9\}$, which is strictly below
Hasanbegović's $\max\{d_w+2d_v,\,2d_w\}$ exactly when $d_w\ge\max\{2d_v+2,3\}$.

A quick measure of how much the 3-AP criterion buys: among the 4095 monic $0$–$1$ polynomials
of degree $1\le n\le 12$ with $f(0)=1$, the no-doubling-pair criterion certifies 1360
(33.2%), the 3-AP-free corollary 925 (22.6%), and the full obstruction 2742 (67.0%).

None of this settles the conjecture: the 3-AP criterion still leaves a positive-density set of
supports uncovered. The Lean development (Lean 4.33.1, Mathlib, no `sorry`, axiom audit
restricted to `propext`/`Classical.choice`/`Quot.sound`) and an independent Python
recomputation of every number above are in the repository
<https://github.com/nenu911/unfair01-polynomials>, archived at
<https://doi.org/10.5281/zenodo.24667251>.
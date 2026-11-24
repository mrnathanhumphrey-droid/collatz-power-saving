# Reduction: a window large-deviation bound implies σ(n) = O(log n) for all large n (2026-11-24)

**Restatement (11-24 late, approved by the author). The main conjecture is now CF_A (§9):**
$$\sum_{n\in A_l}\ \min_{l<t\le k}x_t(n)^{\lambda^*}\ \le\ 2^{\,l-rk}.$$
- CF_A at the single depth $k_l=\lfloor l/r\rfloor+1$ implies $\sigma(n)\le\lfloor l/r\rfloor+1$ for every $n\in W_l$ (Theorem 9.3).
- **CF_A is not new information: it is LD(θ, c) (§3–5) with the model replaced by its closed-form ceiling (Lemma 4.3).** §9.4 gives exactly which implies which.
- The full-window version CF_W is **false**, and the failure is exact at $k=l+1$ (§9.5).
- §1–§8 below are the original LD write-up. They are kept as the framework, with in-place corrections dated 11-24 late.

> **(AUDIT 11-24: A1 §2(a), L0)** CF_A "for every $k>l$" (§9.2) is the **Collatz-strength extreme**, not the input to the target $T_c$. $T_c$ (the explicit exponent $1-r(1+c)$ at depth $(1+c)\log_2N$) consumes only CF_A at two depths per window, about $(1+c)l$; see the new **Corollary 9.3b** (CF_A[c] ⇒ $T_c$, PROVED as an implication). The status of CF_A[c] itself (open; rests on DCB_κ) is in `DCB_KAPPA_2026_11_24.md` and `AUDIT_2026_11_24/LEDGER.md`.

**Status tags.**
- **PROVED**: complete proof given here. Where a step rests on a published theorem, the theorem is named.
- **SKETCH**: argument outlined, with the missing rigour named.
- **HYPOTHESIS**: assumed, not proved.

No computation was run for this note. Every number is either quoted from `af_deep_model.txt` / `ad_runmin.txt` / `ac_merge.txt` (internal computation logs, not published) or worked by hand and marked *(hand)*. Two hand-checked Diophantine facts (Lemma 1.4(a)) should be machine-checked in exact arithmetic before anything is cited outward.

Definitions were read from `ya_core.py`, `v_moment_k.py`, `ad_runmin.py` and `af_deep_model.py`. §3.4 records how the scripts match the objects defined here.

---

## 0. Notation and constants

- $T(n)=n/2$ ($n$ even), $T(n)=(3n+1)/2$ ($n$ odd). $T(0)=0$.
- $e_i(n)\in\{0,1\}$ is the parity of $T^i(n)$; $o_t(n)=\sum_{i<t}e_i(n)$.
- $x_t(n)=3^{o_t(n)}/2^t$, and $v_t(n)=\log_2 x_t(n)=o_t\log_2 3-t$.
- Window $W_l=[2^l,2^{l+1})$, with $N=2^l$ elements.
- $\sigma(n)=\min\{t\ge1: T^t(n)<n\}$ (with $\min\emptyset=\infty$).
- **Script criterion ("alive").** $n$ is alive at $t$ iff $o_t\ge\lfloor t/\log_2 3\rfloor+1$, iff $3^{o_t}>2^t$, iff $x_t>1$. The middle equivalence holds because $t/\log_2 3\notin\mathbb Z$ for $t\ge1$. Let $A_k=\{n\in W_l: x_t(n)>1\ \forall\,1\le t\le k\}$. In Terras's language, $n\in A_k$ iff the coefficient stopping time $\kappa(n)>k$.
- **Ballot counts.** $B_k=\#\{u\in\{0,1\}^k: 3^{o_t(u)}>2^t\ \forall t\le k\}$, and $S_k=B_k/2^k$. $N_b(l,o)$ is the same count restricted to $o_l=o$. Also $M(k)=2^lS_k=NB_k/2^k$, and $k^*(l)=\min\{k: M(k)<1\}$. This matches `kstar` in `v_moment_k.py`.

**Cramér constants for the parity walk.** Under fair coins the increment of $v$ is $\xi=\log_2 3-1$ or $-1$, each with probability $1/2$. Set $\varphi(\lambda)=\mathbb E\,2^{\lambda\xi}=(1+3^\lambda)/2^{\lambda+1}$.

| symbol | definition | value *(hand)* |
|---|---|---|
| $p^*$ | $\log_3 2=1/\log_2 3$, the critical odd-step frequency | 0.630930 |
| $\lambda^*$ | $\arg\min\varphi$; equivalently $3^{\lambda^*}=\ln 2/\ln(3/2)$ | 0.48808 |
| $\rho$ | $\varphi(\lambda^*)$ | 0.96591 |
| $r$ | $-\log_2\rho=D(p^*\,\|\,\tfrac12)=1-H_2(p^*)$ | 0.05004 (±1e-5) |
| $1/r$ | steps per bit | 19.98 |
| $H_2(p^*)=1-r$ | | 0.94996 |

The identity $-\log_2\rho=D(p^*\|\frac12)$ is proved in Lemma 4.1.

---

## 1. Survival criterion and the Chernoff / running-min reduction

### Lemma 1.1 (affine form). PROVED
For all $n\ge0$ and $t\ge0$,
$$T^t(n)=x_t(n)\,\bigl(n+S_t(n)\bigr),\qquad S_t(n)=\tfrac12\sum_{0\le i<t,\ e_i=1}x_{i+1}(n)^{-1}\ \ge 0.$$
Equivalently, $T^t(n)=x_tn+c_t$, where the correction $c_t=x_tS_t\ge0$ is $>0$ iff $o_t\ge1$.

*Proof.* Each step is the affine map $y\mapsto a_iy+b_i$, with $(a,b)=(3/2,1/2)$ on odd steps and $(1/2,0)$ on even steps. Composing gives $T^t(n)=\bigl(\prod_{i<t}a_i\bigr)n+\sum_i b_i\prod_{i<j<t}a_j$. Here $\prod_{i<t}a_i=x_t$ and $\prod_{i<j<t}a_j=x_t/x_{i+1}$. *(Check: n = 3. $T(3)=\tfrac32(3+\tfrac13)=5$ and $T^2(3)=\tfrac94(3+\tfrac59)=8$.)* ∎

### Lemma 1.2 (direction). PROVED
1. $x_t(n)>1$ implies $T^t(n)>n$. So $x_t>1$ is **sufficient** for being above $n$ at time $t$.
2. It is **not necessary**. $T^t(n)\ge n$ holds iff $x_t\ge n/(n+S_t)$, and that can hold with $x_t$ slightly below 1.
3. Consequently $A_k\subseteq\{n\in W_l:\sigma(n)>k\}$ always.

**Correction to the brief.** The brief says "$x_t>1$ is necessary for alive-and-above but not sufficient". That has the direction backwards. The positive correction makes $x_t>1$ sufficient, not necessary.

**The direction that matters.** An *upper* bound on $\#\{\sigma>k\}$ needs the implication *survivor ⇒ weight ≥ 1*, that is, $\sigma(n)>k\Rightarrow x_t(n)\gtrsim1$. That is the non-trivial direction. It needs either a slack factor (Lemma 1.3) or a Diophantine input (Lemma 1.4).

### Lemma 1.3 (elementary necessary condition, Baker-free). PROVED
If $\sigma(n)>k$ and $k\le n/2$, then $x_t(n)\ge1-t/n\ (\ge\tfrac12)$ for every $1\le t\le k$.

*Proof.* Induct on $t$. Suppose $x_j\ge\frac12$ for all $j<t$.
- The terms of $S_t$ with $i+1<t$ satisfy $\frac12x_{i+1}^{-1}\le1$.
- If step $t-1$ is odd, then $x_t=\frac32x_{t-1}\ge\frac34$, so that term is also $\le1$.
- Hence $S_t\le o_t\le t$.
- $\sigma(n)>k$ gives $T^t(n)\ge n$. By Lemma 1.1, $x_t\ge n/(n+S_t)\ge1-t/n\ge\frac12$. ∎

### Lemma 1.4 (exactness of the script criterion). PROVED, with (a) to be machine-checked and (b) cited
Suppose every pair $(t,o)$ with $1\le t\le k$ and $3^o<2^t$ satisfies
$$1-3^o/2^t\ >\ t/2^{l+1}.\qquad(\mathrm{Gap}_{l,k})$$
Then for every $n\in W_l$ and $t\le k$: $\sigma(n)>t\iff x_s(n)>1$ for all $s\le t$. So the script's "death time" equals $\sigma(n)$, and $\{n\in W_l:\sigma(n)>k\}=A_k$.

*Proof.* The direction ⇐ is Lemma 1.2. For ⇒, let $s$ be the first time with $x_s<1$. Note that $x_s\neq1$ always.
- Step $s-1$ is even, since an odd step would raise $x$ above $x_{s-1}>1$.
- So $S_s=\frac12\sum_{i\le s-2,\,e_i=1}x_{i+1}^{-1}<\frac{s-1}2$.
- $T^s(n)<n\iff 1-x_s>S_s/(n+S_s)$. This is implied by $1-x_s\ge s/(2n)$, which $(\mathrm{Gap}_{l,k})$ gives because $n\ge2^l$. ∎

**(a) Concrete range: $(\mathrm{Gap}_{l,k})$ holds for $l\ge18$, $k\le1538$, and for $l\ge20$, $k\le2592$.** PROVED; machine-verified 11-24 late (`ah_cf.txt`).
- Exact big-integer check. The binding pair is $(t,o)=(1455,918)=3\times(485,306)$, with lhs/rhs = 2.21 at l = 19 and 4.41 at l = 20.
- The smallest $l$ with $\mathrm{Gap}_{l,1538}$ is 18. The largest $k$ with $\mathrm{Gap}_{20,k}$ is 2592.
- $\mathrm{Gap}_{l,k}$ is monotone: it gets weaker as $l$ grows and stronger as $k$ grows. So the l = 20 range applies to every $l\ge20$.
- $\mathrm{Gap}_{l,\,k^*(l)+150}$ holds for every l = 20..38.

The hand derivation below agrees. The original convergent list omitted $1/1$; it is corrected here.
- $\log_23=[1;1,1,2,2,3,1,5,2,23,\dots]$. The convergents are $1/1,\,2/1,\,3/2,\,8/5,\,19/12,\,65/41,\,84/53,\,485/306,\,1054/665,\,24727/15601$.
- $3^o<2^t$ means $t/o>\log_2 3$, an approximation from above.
- The best approximations from above with $o\le970$ are the convergents and intermediate fractions above, ending at $485/306$. The next one is $(485+1054)/(306+665)=1539/971$.
- So for $t\le1538$, $\min(t-o\log_23)=485-306\log_23=0.0014748$, and $1-x_t\ge1-e^{-0.0014748\ln2}\ge0.00102$.
- The requirement is $0.00102>1538/2^{l+1}$, which holds for $l\ge20$.

**This covers every script run** (l = 20..38, k ≤ k* + 150 ≤ about 700). It agrees with Terras's theorem that κ(n) = σ(n) whenever κ(n) ≤ 2593 (as recorded in `LIT_largedev_2026_11_24.md` §B).

**(b) General $l$.** Baker's theorem for two logarithms gives $|t\ln2-o\ln3|\ge t^{-C}$ with an effective $C$; the literature gives explicit constants (Rhin 1987 is commonly cited; **verify the constant before citing**). Then $(\mathrm{Gap}_{l,k})$ holds whenever $2^{l}>k^{C+1}$. In particular it holds for $k\le Kl$ once $l\ge l_0(C,K)$.

### Proposition 1.5 (Chernoff / running-min reduction). PROVED
Let $\lambda>0$ and $1\le l<k$.

- **(i) Exact form.** Under $(\mathrm{Gap}_{l,k})$, which holds e.g. for $l\ge20,\ k\le1538$, or for $l\ge l_0$ with $k=O(l)$:
$$\#\{n\in W_l:\sigma(n)>k\}\ \le\ \sum_{n\in A_l}\ \min_{l<t\le k}x_t(n)^\lambda\ \le\ \sum_{n\in W_l}\ \min_{l<t\le k}x_t(n)^\lambda .$$
- **(ii) Baker-free form.** For every $l$ with $k\le2^{l-1}$:
$$\#\{n\in W_l:\sigma(n)>k\}\ \le\ (1-k2^{-l})^{-\lambda}\sum_{n\in A'_l}\ \min_{l<t\le k}x_t(n)^\lambda,$$
where $A'_l=\{n\in W_l: x_t(n)\ge1-t2^{-l}\ \forall t\le l\}\supseteq A_l$. This is also a union of head parity classes.
- $A'_l=A_l$ whenever no head pair has $0<1-x_t\le t2^{-l}$, i.e. whenever $(\mathrm{Gap}_{l-1,l})$ holds. *(Corrected 11-24 late: the original text said $\mathrm{Gap}_{l,l}$, which is off by a factor of 2.)*
- By Lemma 1.4(a), this holds for ~~$19\le l\le1538$~~ **$19\le l\le2592$**. *(AUDIT 11-24: A2 §1 / item 4. $\mathrm{Gap}_{l-1,l}$ follows from the $l\ge18,\ k\le1538$ range for $19\le l\le1538$, and from the $l\ge20,\ k\le2592$ range whenever $21\le l\le2592$. The original range was understated.)*

*Proof.*
- (i) A survivor lies in $A_k\subseteq A_l$ (Lemma 1.4). It has $x_t>1$ for all $t\le k$, so $\min_{l<t\le k}x_t^\lambda=(\min x_t)^\lambda>1$. All weights are $\ge0$.
- (ii) Lemma 1.3 gives $x_t\ge1-k2^{-l}$ for all $t\le k$. ∎

**Survival criterion used:** $\sigma(n)>k\iff T^t(n)\ge n$ for $1\le t\le k$. We use only the implication from it to $x_t>1$ (or to $x_t\ge1-t/n$). The time set $(l,k]$ can be any subset; a smaller set gives a larger but still valid weight. This is why checkpoints satisfy C ≥ R and the endpoint satisfies E ≥ R, both pointwise.

---

## 2. The exact head (Terras)

### Lemma 2.1 (Terras shift). PROVED
For integers $n,q\ge0$ and $t\ge0$:
- $e_j(n+2^tq)=e_j(n)$ for $j<t$;
- $T^t(n+2^tq)=T^t(n)+3^{o_t(n)}q$.

*Proof.* Induct on $t$; the case $t=0$ is trivial. Apply the case $t$ with $2q$ in place of $q$: $T^t(n+2^{t+1}q)=T^t(n)+3^{o_t}\cdot2q$. This has the same parity as $y=T^t(n)$. One more step sends it to $y/2+3^{o_t}q$ if $y$ is even, and to $T(y)+3^{o_t+1}q$ if $y$ is odd. ∎

### Proposition 2.2 (parity-vector bijection). PROVED
The map $n\bmod 2^l\mapsto(e_0,\dots,e_{l-1})$ is a bijection $\mathbb Z/2^l\to\{0,1\}^l$.

*Proof.*
- The map is well defined by Lemma 2.1.
- Induct on $l$. Residues $r$ and $r+2^l$ mod $2^{l+1}$ share $e_{<l}$.
- $T^l(r+2^l)=T^l(r)+3^{o_l(r)}$ differs from $T^l(r)$ by an odd number, so $e_l$ differs.
- Hence the map is injective, and it is bijective by counting. ∎

### Corollary 2.3 (the window is one point per class). PROVED
Every $n\in W_l$ is $n=2^l\cdot1+r$ with $0\le r<2^l$. So **$q=1$ for every element**, and each residue class mod $2^l$ contains exactly one $n\in W_l$. Hence:
1. $n\mapsto(e_0,\dots,e_{l-1})$ is a bijection $W_l\to\{0,1\}^l$. The uniform measure on $W_l$ pushes forward to iid fair bits. **The head law is exactly uniform for $t\le l$.**
2. $o_l(n)=o_l(r)$ and $T^l(n)=T^l(r)+3^{o_l(r)}$. The head determines $n$; everything after time $l$ is a deterministic function of the head.
3. $\#\{n\in A_l:o_l(n)=o\}=N_b(l,o)$ exactly, and $|A_l|=B_l$.

### Proposition 2.4 (what is exactly uniform). PROVED
Let $L\ge1$ and $0\le h\le L$. Fix a head vector $u\in\{0,1\}^h$. The $2^{L-h}$ integers $n\in W_L$ with head $u$ are exactly $n=r_u+2^hq$ with $q\in[2^{L-h},2^{L-h+1})$, which is a complete residue system mod $2^{L-h}$. The map
$$n\ \mapsto\ T^h(n)\bmod 2^{L-h}=T^h(r_u)+3^{o_h(u)}q\bmod 2^{L-h}$$
is a bijection onto $\mathbb Z/2^{L-h}$, because $3^{o}$ is a unit.

**Remark.** This is the same fact as Corollary 2.3(1): $T^h(n)\bmod2^{L-h}$ determines and is determined by $e_h,\dots,e_{L-1}$. On $W_L$ there are exactly $L$ bits of randomness and no more.

### Remark 2.5 (what is NOT a theorem). PROVED (as a statement about what follows)
Over $W_l$, the residue $T^l(n)\bmod 2^m$ with $m\ge1$ is **not** covered by Terras.
- Over $W_l$ it equals $y(r):=T^l(r)+3^{o_l(r)}\bmod 2^m$. That is a single value $q=1$ of the bijection $q\mapsto T^l(r)+3^{o}q$, read across $r$.
- Equivalently, it is the law of the parity bits $e_l,\dots,e_{l+m-1}$ over the set of $n\bmod2^{l+m}$ whose bits $l,\dots,l+m-1$ are $(1,0,\dots,0)$. That is one coset of $2^l\mathbb Z/2^{l+m}$, not a full system.

The correct exact versions of the scripts' "second block at $t=l$" statement are:
- **(a)** On $W_l$, with head length $l-m$: $T^{l-m}(n)\bmod2^m$ is uniform given the head (Prop 2.4 with $h=l-m$).
- **(b)** On $W_{l+m}$, with head length $l$: $T^l(n)\bmod2^m$ is uniform given the head.

**Uniformity of $T^l(n)\bmod 2^m$ over $W_l$, or over $A_l$, at $t=l$ is an extra equidistribution property. It is part of what LD must supply, not something Terras supplies.**

### Remark 2.6 (why the observed super-uniformity looks lattice-like). SKETCH
Fix a head $u$ of length $l-m$.
- The $2^m$ window integers with that head have $y=T^{l-m}(n)=y_0+3^{o'}q$, with $q\in[2^m,2^{m+1})$. This is an arithmetic progression with odd difference, so it hits every residue mod $2^m$ once.
- Write $y=a+2^mb$ with $a=y\bmod2^m$. Then $T^l(n)=T^m(y)=T^m(a)+3^{o_m(a)}b$ (Lemma 2.1).
- As $q$ runs, $a$ runs over a permutation of $\mathbb Z/2^m$, and $b=(y_0+3^{o'}q-a)/2^m$ is affine in $q$ up to carries.

So $T^l(n)\bmod2^m$ over that block is a deterministic "permutation plus affine carry" sequence, not a random sample. Low-discrepancy, Kronecker-like behaviour is what such sequences typically do. That fits χ² p > 0.99, a fit that is *too good* for iid sampling. Rigour missing: a discrepancy bound for $b\bmod 2^m$ along these progressions.

---

## 3. The model and the hypothesis

### Definition 3.1 (head-exact, iid-tail model)
- Let $\varepsilon_1,\varepsilon_2,\dots$ be iid Bernoulli(1/2) under $\mathbb P$.
- Set $O_t=\sum_{s\le t}\varepsilon_s$, $V_t=O_t\log_23-t$, and $H_l=\{V_t>0,\ 1\le t\le l\}$.
- Define
$$M_{\rm iid}(l,k,\lambda)\ :=\ 2^l\,\mathbb E_{\mathbb P}\Bigl[\mathbf 1_{H_l}\ \min_{l<t\le k}2^{\lambda V_t}\Bigr]=\sum_o N_b(l,o)\ \mathbb E\Bigl[\min_{l<t\le k}2^{\lambda V_t}\ \Big|\ O_l=o\Bigr].$$

### Lemma 3.2 (head-exact). PROVED
$M_{\rm iid}(l,k,\lambda)$ is obtained from $R_{\rm real}(l,k,\lambda):=\sum_{n\in A_l}\min_{l<t\le k}x_t(n)^\lambda$ by one substitution: keep the true head and replace the deterministic tail bits $e_l(n),\dots,e_{k-1}(n)$ by fresh iid fair bits, independently for each $n$. This follows from Corollary 2.3. With the indicator weight $\mathbf 1\{\min_{l<t\le k}V_t>0\}$ in place of $2^{\lambda\min}$, the same construction gives exactly $M(k)=2^lS_k$.

### Lemma 3.3 (exact finite formula; computable by DP over $(t,o)$). PROVED
**Uniqueness of the minimum.** $V_s=V_\tau$ with $s\neq\tau$ would force $\log_23=(s-\tau)/(O_s-O_\tau)\in\mathbb Q$. So the minimiser $\tau$ of $V$ over $(l,k]$ is a.s. unique.

**Decomposition.** Split on $\tau$ and on $d=O_\tau-O_l$. By translation invariance the post-$\tau$ factor is $S_{k-\tau}$:
$$M_{\rm iid}(l,k,\lambda)=\sum_{o}N_b(l,o)\sum_{\tau=l+1}^{k}\sum_{d=0}^{\tau-l}\frac{G(\tau-l,d)}{2^{\tau-l}}\;2^{\lambda((o+d)\log_23-\tau)}\;S_{k-\tau},$$
where:
- $S_j=B_j/2^j$, with $S_0=1$;
- $G(j,d)=\#\{w\in\{0,1\}^j:|w|=d,\ \sum_{i=s+1}^{j}\xi(w_i)<0\ \ \forall\,1\le s\le j-1\}$. Every proper suffix sum is negative, i.e. $V_{l+s}>V_{l+j}$ for $0<s<j$.

**Cost.** After reversing $w$, $G$ is a prefix-barrier count. One DP over $(i,o)$ gives all $G(j,\cdot)$ for $j\le k-l$ in $O(k^2)$. $B_j$ and $N_b$ are ballot DPs of the same size. Everything is an exact finite sum: dyadic rationals times $2^{\lambda v}$.

### Remark 3.4 (the scripts' DP is an upper bound on the model). PROVED (from reading `af_deep_model.py`, `ad_runmin.py`)
- `model_R` tracks $(o,\text{bucket of the running min})$ with buckets $\lceil (v-V_{\min})/h\rceil$, $h=0.05$. The value assigned to each bucket is $\ge$ the true $v$, so every weight is rounded up.
- The initial "no min yet" bucket sits at $V_{\max}=0.6(l+1)+1$, above any reachable $v_{l+1}$, so it collapses correctly at $t=l+1$.
- Hence each printed `log2R_mod` at grid $\lambda$ is $\ge\log_2M_{\rm iid}(l,k,\lambda)\ge\log_2\inf_\lambda M_{\rm iid}$.
- `log2M` is exactly $\log_2(2^lB_k/2^k)$, in integer arithmetic.

**The model is not a bound on the real sum.** That comparison is exactly LD.

### Definition 3.5 (LD(θ, c)). HYPOTHESIS
Fix $\theta\ge0$ and $c>0$, and put $k_l=k^*(l)+\lceil cl\rceil$. **LD(θ, c)** asserts that there is $l_1$ such that for all $l\ge l_1$:
$$R_{\rm real}(l,k_l,\lambda^*)=\sum_{n\in A_l}\ \min_{l<t\le k_l}x_t(n)^{\lambda^*}\ \le\ 2^{\theta l}\,M_{\rm iid}(l,k_l,\lambda^*).$$

**Variant LD$_\lambda$:** the same with any fixed $\lambda\ge\lambda^*$ in both places. It costs $\delta(\lambda)$ in Theorem 5.1 (Lemma 4.3(b)).

**Why fix $\lambda$.** The numerics minimise over $\lambda$ separately on each side. LD needs one common $\lambda$. $\lambda^*$ is canonical, since it is the Cramér tilt. The data optimum is about 0.75–0.80 on the model side.

---

## 4. Model asymptotics

### Lemma 4.1 (tilt; rate = KL divergence). PROVED
Let $\mathbb Q$ make the bits iid with $\mathbb Q(\varepsilon=1)=p^*$. Then:
1. $\mathbb Q(\varepsilon)=\tfrac12 2^{\lambda^*\xi(\varepsilon)}/\rho$. Indeed $\mathbb Q(1)=3^{\lambda^*}/(1+3^{\lambda^*})$, and $3^{\lambda^*}=\ln2/\ln\frac32$ makes this equal to $\ln2/\ln3=p^*$.
2. $\mathbb E_{\mathbb Q}\xi=p^*\log_23-1=0$, so the walk has zero drift under $\mathbb Q$.
3. For any event $E$ in the first $k$ bits: $\mathbb P(E)=\rho^k\,\mathbb E_{\mathbb Q}[2^{-\lambda^*V_k};E]$.
4. $-\log_2\rho=\mathbb E_{\mathbb Q}\log_2(d\mathbb Q/d\mathbb P)=\lambda^*\mathbb E_{\mathbb Q}\xi-\log_2\rho$ per step, which equals $D(p^*\|\frac12)=1-H_2(p^*)=r$.

So **the per-step rate is the Cramér rate of Bernoulli(1/2) odd counts at the line $o=t/\log_23$**. ∎

### Lemma 4.2 (two-sided bounds on survival). PROVED
For $k\ge15$:
$$2^{-1.73}\,k^{-3/2}\,2^{-rk}\ \le\ S_k\ \le\ \rho^k\,\mathbb Q(V_t>0\ \forall t\le k)\ \le\ 2^{-rk}.$$

*Proof of the upper bound.* Apply Lemma 4.1(3) and use $2^{-\lambda^*V_k}<1$ on survival.

*Proof of the lower bound.*
- **Cycle lemma (Spitzer).** If a real sequence has positive sum, some cyclic rotation has all partial sums $>0$. Rotate to start just after the *last* minimum of $P_0,\dots,P_{k-1}$. Hence $S_k\ge\mathbb P(V_k>0)/k$.
- **Binomial bound.** With $o_0=\lfloor k/\log_23\rfloor+1$: $\mathbb P(V_k>0)\ge\binom{k}{o_0}2^{-k}\ge2^{-kD(o_0/k)}/\sqrt{2k}$, using $\binom kj\ge2^{kH(j/k)}/\sqrt{8j(k-j)/k}$.
- $o_0/k\in(p^*,p^*+1/k]$. $D$ is convex with $D'(p)=\log_2\frac p{1-p}\le\log_2\frac73<1.23$ for $p\le0.7$. So $kD(o_0/k)\le rk+1.23$. ∎

**Consequences.**
- From $M(k^*-1)\ge1$ and the upper bound: $k^*(l)\le l/r+1$.
- From $M(k^*)<1$ and the lower bound: $r\,k^*(l)>l-\tfrac32\log_2k^*-1.73$. So $k^*(l)=l/r-O(\log l)$.

### Lemma 4.3 (closed-form upper bound on the model). PROVED
(a) For every $1\le l<k$:
$$M_{\rm iid}(l,k,\lambda^*)\ \le\ 2^l\rho^k\,\mathbb Q(H_l)\ \le\ 2^{\,l-rk}.$$
*Proof.* $m:=\min_{l<t\le k}V_t\le V_k$, so $2^{\lambda^*m}2^{-\lambda^*V_k}\le1$. Then Lemma 4.1(3) gives $\mathbb E_{\mathbb P}[\mathbf 1_{H_l}2^{\lambda^*m}]=\rho^k\mathbb E_{\mathbb Q}[\mathbf 1_{H_l}2^{\lambda^*(m-V_k)}]\le\rho^k\mathbb Q(H_l)$. ∎

(b) For $\lambda\ge\lambda^*$: $M_{\rm iid}(l,k,\lambda)\le2^l\varphi(\lambda)^{l+1}\rho^{k-l-1}$. So $\log_2M_{\rm iid}\le l-rk+(l+1)\delta(\lambda)$, where $\delta(\lambda)=r+\log_2\varphi(\lambda)\ge0$.
*Proof.* Use $m\le V_k$ for the $\lambda^*$ part and $m\le V_{l+1}$ for the $(\lambda-\lambda^*)$ part. The increments after $l+1$ are independent. At $\lambda=0.77$, $\delta\approx0.0156$ *(hand)*.

### Corollary 4.4 (the requested inequality). PROVED
For $k\ge15$:
$$\log_2\min_\lambda M_{\rm iid}(l,k,\lambda)\ \le\ l-rk\ \le\ \log_2M(k)+\tfrac32\log_2k+1.73.$$
Since $k=k^*+\Delta=O(l)$, this is $\log_2M(k)+O(\log l)$. Both sides decrease linearly in $\Delta$: from Lemma 4.2, $\log_2M(k^*+\Delta)=\log_2M(k^*)-r\Delta+O(\log k)$. **The decay per step of depth beyond $k^*$ is $r=1-H_2(\log_32)\approx0.0500$ bits, derived and not fitted.**

**The DP is not needed for the theorem.** Lemma 4.3 replaces it with a closed form.

### Proposition 4.5 (first-passage refinement and the observed slope). SKETCH
**Claim.** With the local limit theorem for zero-drift walks conditioned to stay positive (Vatutin–Wachtel 2009; Caravenna 2005; the walk is non-lattice because $\log_23\notin\mathbb Q$), applied to $\mathbb E_{\mathbb Q}[2^{-\lambda^*V_k};\text{survive}]$:
$$S_k\sim C\,k^{-3/2}\rho^k,\qquad\text{hence}\qquad \frac{d}{dk}\log_2M(k)=-r-\frac{3}{2k\ln2}+o(k^{-1}).$$
The $k^{-3/2}$ factor is the ballot / first-passage correction.

**Comparison with the data**, averaged over $D=0..150$:

| l | k range | predicted slope | observed slope (`log2R_mod`) |
|---|---|---|---|
| 20 | 230–380 | −0.0573 | −0.0562 |
| 30 | 406–556 | −0.0546 | −0.0540 |

- The residual is ≤ 0.0011 and shrinks with $l$; it is a next-order term, not derived.
- **The asymptotic slope is −0.0500, not −0.055.** The −0.055 seen at l = 20..30 is $-r$ plus the $-3/(2k\ln2)$ ballot term.

**Endpoint check.** For the endpoint weight, Lemma 4.1 gives the exact identity $H_{\rm mod}(\lambda^*)=2^l\rho^k\mathbb Q(H_l)$, with slope exactly $-r$ and no polynomial factor. The data have `log2H_mod` slope (1.702 − 5.684)/80 = **−0.0498** at l = 20. ✓

**The gap R_mod − M (observed 2.7–3.0 bits).**
- Rigorous: at most $\tfrac32\log_2k+1.73$ (Cor 4.4).
- Heuristic at $\lambda^*$: $\mathbb E_{\mathbb Q}[\mathbf 1_{H_l}2^{\lambda^*(m-V_k)}]\asymp l^{-1/2}(k-l)^{-1/2}$, which gives a gap of about $\log_2(k/\sqrt l)+O(1)$.
- At the data optimum $\lambda\approx0.77>\lambda^*$, the extra factor $2^{(\lambda-\lambda^*)m}$ suppresses deep minima. The gap is then plausibly $O(1)$ plus slowly growing terms. Observed: 2.74 at l = 20, 2.95 at l = 30.
- Not proved. Not needed.

**$k^*$ asymptotics.** Since $rk^*=l-\frac32\log_2k^*+\log_2C$ with $C\approx2^{3.3}$ (fit at l = 20), $k^*/l\to1/r\approx20$ slowly. Data: $k^*/l$ = 11.5 at l = 20 and 13.5 at l = 30. This matches the records discussion in `LIT_largedev` §D.

---

## 5. The theorem

### Theorem 5.1. PROVED (conditional on LD)
Assume $\theta\ge0$, $c>0$ with
$$r\,c\ >\ \theta\qquad\bigl(\text{i.e. } c>\theta/r\approx19.98\,\theta\bigr),$$
and assume LD(θ, c). Then there is $l_2$ such that for all $l\ge l_2$ and all $n\in W_l$:
$$\sigma(n)\ \le\ k^*(l)+\lceil cl\rceil\ \le\ (1/r+c)\,l+2\ \le\ (19.98+c)\log_2n+2 .$$

*Proof.* Put $k=k_l=O(l)$.
1. For $l\ge l_0$, $(\mathrm{Gap}_{l,k})$ holds (Lemma 1.4(b)). Then Prop 1.5(i), LD and Lemma 4.3(a) give
$$\#\{n\in W_l:\sigma(n)>k\}\le R_{\rm real}(l,k,\lambda^*)\le2^{\theta l}M_{\rm iid}(l,k,\lambda^*)\le2^{(1+\theta)l-rk}.$$
2. By Lemma 4.2, $rk\ge rk^*+rcl>l-\tfrac32\log_2k^*-1.73+rcl$. So the exponent is $<(\theta-rc)\,l+\tfrac32\log_2(l/r+1)+1.73\to-\infty$.
3. For large $l$ the count is $<1$, hence $0$. The last inequality in the display uses $k^*\le l/r+1$. ∎

**General $\lambda$.** Under LD$_\lambda$ with $\lambda\ge\lambda^*$, the same proof needs $rc>\theta+\delta(\lambda)$, via Lemma 4.3(b).

**Baker-free route.** State LD over $A'_l$ and use Prop 1.5(ii). The factor $(1-k2^{-l})^{-\lambda}=1+O(l2^{-l})$ is harmless.

### Corollary 5.2 and honest status. PROVED (the implications)
1. LD(θ, c) with $rc>\theta$ implies that every $n\ge2^{l_2}$ has $\sigma(n)<\infty$, indeed $\sigma(n)=O(\log n)$.
2. Then every orbit enters $[1,2^{l_2})$. Each $n\ge2^{l_2}$ drops below itself, and induction repeats the drop until the orbit is below $2^{l_2}$.
3. If $\sigma(n)<\infty$ for **all** $n\ge2$, then the Collatz conjecture holds, by strong induction: $T^{\sigma(n)}(n)<n$, and the smaller value reaches 1 by hypothesis.
4. With an explicit $l_1$ (hence explicit $l_2$) below the computationally verified range (all $n<2^{68}$ and beyond reach 1), LD therefore implies Collatz. Without an explicit $l_1$, LD implies "no divergent orbits, and all cycles lie below $2^{l_2}$", which leaves a finite check.

**LD is a Collatz-strength hypothesis.** It implies the open strong form $\sigma(n)=O(\log n)$ (Lagarias–Weiss), which is strictly stronger than Collatz.

**The content of the theorem** is the reduction itself. Every $n$ in the window is controlled by an **average** over the window of a positive Chernoff weight, compared against an explicitly computable model. The allowed slack is polynomial in $N$: $2^{\theta l}=N^\theta$, for any $\theta<rc$.

---

## 6. Remarks

### 6.1 What LD demands, in probability terms. PROVED (the bounds), interpretive (the reading)
- **Model side.** $M_{\rm iid}(l,k_l,\lambda^*)\le2^{(1-rc)l-rk^*}\approx 2^{-rcl+O(\log l)}$. The right side of LD is therefore about $2^{(\theta-rc)l}<1$. The average weight per integer is about $2^{-(1+rc-\theta)l}$, well below $1/|W_l|=2^{-l}$. LD controls events of model probability below $N^{-1}$, so it is an "absolute count < 1" statement wearing an average.
- **Trivial bound.** Using only $t=l+1$ (head-exact) gives $R_{\rm real}\le2^{0.586\lambda^*}\sum_{A_l}2^{\lambda^*v_l}=2^{0.286}\,2^l\rho^l\,\mathbb Q(H_l)\lesssim2^{(1-r)l}$.
- **Size of the gap.** LD must beat that by a factor of about $2^{(1-r+rc-\theta)l}\ge2^{H_2(p^*)\,l}=N^{0.95}$. Equivalently, the deterministic tail must deliver about $H_2(\log_32)\cdot l$ bits of large-deviation decay over about $19l$ further steps, with no randomness left after $t=l$ (Cor 2.3(2)). This fits `LIT_largedev` §E: published control reaches parity vectors of length about $\log_2 n$ (Terras) or $c\log n$ (Tao), not $20\log_2 n$.
- **What the data say about θ.** At $D=0$, comparing min-over-λ on each side, the real sum exceeds the model at l = 26 (+0.49 bits), 27 (+0.72) and 30 (+0.98).
  - *Update 11-24 late (`aj_theta_fixed.txt`, `am_theta_big.txt`):* at **fixed λ\***, θ(l) is at most 0.060 (l = 33, +1.99 bits at D = 80, count 2), and 0.049 at l = 34. **LD(0) is false at fixed λ\* too**, but LD(θ, c) with $c>\theta/r$ holds at every measured l for c ∈ {0.5, 1, 1.5}.
  - At λ = 0.77, LD$_\lambda$ fails at l = 27 and 33. This favours λ\*.
  - See §9.6.

### 6.2 Why the endpoint weight is worse than the running min. PROVED (model), data (real)
- **Pointwise:** $\min_{l<t\le k}x_t^\lambda\le x_k^\lambda$, so R ≤ E always.
- **Model:** at $\lambda^*$ the endpoint value is exactly $2^l\rho^k\mathbb Q(H_l)$, which is the upper bound of Lemma 4.3. The running min is smaller by the first-passage factor, of order $k^{3/2}/(l^{1/2}(k-l)^{1/2})$ at $\lambda^*$ (SKETCH). Observed H_mod − R_mod = 3.05 bits (l = 20) and 3.68 bits (l = 30) at D = 0, growing with D because the slopes differ: −0.0498 against −0.056.
- **Real data:** the endpoint gives weight > 1 to every integer that died (dropped below $n$) and later climbed back above $n$. These are pure loss, because survival needs every $t$. Example: at l = 22, E_exact = +4.31 while R_exact = −2.20 (`ad_runmin.txt`). The endpoint fails at l = 22 and 24; the running min certifies both.

### 6.3 Merge families and orbits. Data plus PROVED (bound counts integers)
- **What clusters.** Survivors cluster because window integers share tails.
  - The typical merge is $(a,b)=(1,0)$, i.e. $n_2=T(n_1)$: two points of **one orbit**, both in $W_l$, both deep.
  - Tree-type merges $T^a(n_1)=T^b(n_2)$ with $a\neq b$ also occur. At l = 30, depth 230, the median $(a,b)$ is $(6,5)$.
- **Counts.**
  - Raw counts over l = 20..36 are over-dispersed: total 25 against 16.49 expected, var/mean 4.18, and l = 34 has 10 survivors.
  - Family counts fit Poisson(≈0.97): total 12, var/mean 0.84.
  - The model mean $M(k^*)\approx0.93$–1.0 matches **families**. Integers exceed it by about the mean family size, about 1.5 here.
- **The bound counts integers, and that is what the conclusion needs.** A single surviving integer makes the count ≥ 1. Clustering does not affect the logic of Theorem 5.1.
- **It does affect whether LD is plausible**, in two ways.
  1. LD must hold for *every* large $l$, so heavy-tailed windows (l = 34) matter, not just the mean.
  2. A family-level LD implies the integer-level LD with $\theta$ raised by $\log_2F_{\max}(l)/l$, where $F_{\max}$ is the largest family of survivors in $W_l$.
- **Bounds on family size.** Orbit-type families have $F\le k_l+1=O(l)$. That is PROVED: one orbit has at most $k+1$ points in its first $k$ steps. This costs nothing in θ. Tree-type families have **no proof that $F_{\max}=2^{o(l)}$**. That is a HYPOTHESIS inside LD. Data: the maximum family size is 9 at l = 30, depth 230.
- *Update 11-24 late (`ai_family.txt`).* At the depth with about 1000 survivors, for l = 20..36:
  - mean family size 2.0, flat (slope 0.005 per l);
  - max family size 7–15, with log2(max) slope 0.026 per l, and a fitted polynomial degree of about 0.5 in l;
  - on-orbit families never exceed 5;
  - every family of size ≥ 6 is tree-type.
  
  This is consistent with $F_{\max}=2^{o(l)}$ but does not prove it.

### 6.4 Corpus context
- **Terras bad-class density $2^{-0.05k}$.** This is exactly $S_k$ (Lemma 4.2), with rate $r=1-H_2(\log_32)=D(\log_32\,\|\,\tfrac12)$. That is the KL divergence of the critical odd frequency from 1/2, and Lagarias's Theorem D exponent $\eta=1-H(\theta)$. Together with the $k^{-3/2}$ ballot prefactor (Prop 4.5), it fixes both $k^*(l)\approx l/r$ and the per-step decay.
- **Terras's theorem covers only sets periodic mod $2^k$.** In a window of $2^l$ integers that means $k\le l$. LD is precisely the window statement for $k\approx(20+c)l$.
- **If "KL exponent" means Krasikov–Lagarias 0.84175.** That is a *backward* (predecessor-tree) density exponent: $\#\{n\le x:\ n\text{ reaches }1\}\ge x^{0.84}$. The reduction here is purely forward and does not use it. LD implies Collatz, which would make that exponent 1. There is no implication in the other direction.

---

## 7. Red team of this draft: weakest points

1. **Survival-criterion direction (Lemmas 1.2–1.4).**
   - The brief's phrasing is inverted: $x_t>1$ is sufficient, not necessary.
   - The upper bound needs *survivor ⇒ $x_t>1$*. That needs either the slack factor (1.3) or a Diophantine gap (1.4).
   - Lemma 1.4(a) depended on a hand-derived continued-fraction claim. **Machine-verified 11-24 late:** it holds from l ≥ 18 for k ≤ 1538, with binding pair t = 1455.
   - Lemma 1.4(b) cites Baker/Rhin with a constant not verified here.
   - The Baker-free Prop 1.5(ii) removes the dependence for the theorem, at the cost of stating LD over $A'_l$.
   - The script results are safe either way: (a) covers them, and Terras's κ = σ for κ ≤ 2593 corroborates.

2. **Window and residue uniformity (§2).**
   - On $W_l$ every element has $q=1$. The head determines $n$; all tail bits are deterministic.
   - Exact uniformity holds only for parity vectors of length ≤ $l$ (equivalently, $T^h(n)\bmod2^{l-h}$).
   - "$T^l(n)\bmod2^m$ uniform over $W_l$" is not a theorem (Remark 2.5). The super-uniformity is an observed lattice effect (Remark 2.6, SKETCH).
   - Any argument that "restarts" fresh randomness at $t=l$ uses randomness that does not exist. Such a restart is *exactly* LD's content. A tempting misstatement is Terras on $W_{l+m}$ (true) read as Terras on $W_l$ (false).

3. **Is the DP an upper bound or an estimate? (§3–4)**
   - The scripts' `R_mod` is an **upper bound on the model quantity** at each grid λ, because buckets round up (Remark 3.4). It is **not** a bound on the real sum; that is LD.
   - The theorem does not use the DP. Lemma 4.3 is a closed-form upper bound, $2^{l-rk}$, PROVED.
   - What remains estimate-only: the $k^{-3/2}$ asymptotics, the slope correction, and the 2.7–3.0-bit gap (Prop 4.5, SKETCH). None of them is load-bearing.
   - **Mismatch:** LD is stated at a fixed λ (λ* or any λ ≥ λ*), while the first comparisons took min-over-λ on each side separately. *Resolved 11-24 late:* fixed-λ\* measurements give max θ = 0.060 (§9.6).

**Further, lesser points.**
- $l_1$ in LD is not explicit, so Corollary 5.2 leaves a finite check below $2^{l_2}$.
- $\theta=0$ is already contradicted at l = 26, 27, 30 (min-λ comparison).
- Tree-type merge-family sizes (§6.3) are an unproved sub-hypothesis that LD silently includes.
- The constant 1.73 in Lemma 4.2 assumes $k\ge15$. Smaller $k$ never arises.

## 8. Open items and next decisive builds
*(11-24 late: items 1 and 3 are done; see §9.6 and Lemma 1.4(a). Item 2 stands. The current list is §9.9.)*

1. **Measure LD at fixed λ\*.** Measure $R_{\rm real}(l,k^*+D,\lambda^*)-\log_2M_{\rm iid}(l,k^*+D,\lambda^*)$ for l = 20..38, and fit θ(l). Decision it forces: whether to state LD at λ\* (θ from the data) or at λ ≈ 0.77 (LD$_\lambda$, paying δ ≈ 0.0156). The existing `af` pipeline does this with λ fixed. **It is a run, so it needs sizing and approval**; `af` measured about 400 MB peak, ~500 s, 1 core for l = 20..30.
2. **Prove the $F_{\max}=2^{o(l)}$ bound for tree-type merge families,** or show that it is equivalent to part of LD.
3. **Give an exact-arithmetic certificate for Lemma 1.4(a).**

Files: this note. Inputs: `LEMMAS_2026_11_24.md` (style), `LIT_largedev_2026_11_24.md` (literature and the records check), and internal scripts `{ya_core,v_moment_k,ad_runmin,af_deep_model}.py` with their outputs.

---

## 9. Restatement around CF_A (11-24 late)

New inputs: `ah_cf.txt`, `an_cf_exact.txt`, `al_cf_stress.txt`, `aj_theta_fixed.txt`, `am_theta_big.txt`, `ai_family.txt` and `ak_records.txt` (internal computation logs, not published). They were read only; nothing was run for this section.

Constants: $\lambda^*=0.488077$, $r=0.0500445$, $1/r=19.98223$ (to machine precision, from `ak_records.txt`).

### 9.1 Definitions
- $R_S(l,k):=\sum_{n\in S}\min_{l<t\le k}x_t(n)^{\lambda^*}$, for $S\in\{A_l,\,A'_l,\,W_l\}$.
- $R_{\rm low}(l,k)$ is the same sum over $n\in[0,2^l)$.
- $k_l:=\lfloor l/r\rfloor+1$ and $k'_l:=\lfloor l/r\rfloor+2$. Note $l-rk_l\in[-r,0)$ and $l-rk'_l\le-r$.
- $\mathbb Q(H_l)$ is the probability that the zero-drift tilted walk (Lemma 4.1) stays positive for $l$ steps.
- $\gamma:=\dfrac{(3/2)^{\lambda^*}-(1/2)^{\lambda^*}}{(3/2)^{\lambda^*}+(1/2)^{\lambda^*}}=\dfrac{3^{\lambda^*}-1}{3^{\lambda^*}+1}=2p^*-1\approx0.26186$.

### 9.2 The main conjecture. HYPOTHESIS

> **(AUDIT 11-24: A1 §2(a) fix)** ~~"The main conjecture"~~ — relabel: the all-$k$ CF_A below is the **Collatz-strength extreme** of the CF_A family (Cor 9.3a). It is **not on the path to $T_c$**. The input $T_c$ consumes is the two-depth form **CF_A[c]** of Corollary 9.3b below.

> **CF_A.** There is $l_0$ such that for every $l\ge l_0$ and every $k>l$:
> $$R_{A_l}(l,k)=\sum_{n\in A_l}\ \min_{l<t\le k}x_t(n)^{\lambda^*}\ \le\ 2^{\,l-rk}.$$

**Weak forms.** Each is all the theorem uses:
- **CF_A♭**: the inequality only at $k=k_l$ (or only at $k'_l$).
- **CF_{A'}**: the same with $A'_l$ (Prop 1.5(ii)) in place of $A_l$, at $k'_l$.

**Features.**
- No model, no DP, and no $k^*$: the right side is explicit.
- $A_l$ (alive through $l$) is a union of residue classes mod $2^l$, counted exactly by Terras (Cor 2.3).
- Since $R_A(l,k)$ is non-increasing in $k$ and the bound is decreasing, CF_A at a given $k$ is implied by $\log_2R_A(l,k')\le l-rk$ at any $k'\le k$. This is used in §9.6.

### 9.3 Theorem (CF_A ⇒ σ ≤ ⌈l/r⌉ + O(1))
Let $n\in W_l$. Each implication below is **PROVED**. The only HYPOTHESIS in each line is the CF statement it names, plus the citation where one is marked.

| # | range of l | hypothesis | conclusion | Diophantine input |
|---|---|---|---|---|
| (i) | $18\le l\le129$ | CF_A$(l,k_l)$ | $\sigma(n)\le k_l=\lfloor l/r\rfloor+1$ | none (Lemma 1.4(a), machine-verified) |
| (ii) | $19\le l\le1538$ ~~(stated range)~~ → **$19\le l\le2592$** *(AUDIT 11-24: A2 item 4; the proof of (ii) uses only $A'_l=A_l$, see Prop 1.5)* | CF_A$(l,k'_l)$ | $\sigma(n)\le k'_l=\lfloor l/r\rfloor+2$ | none (Lemma 1.4(a)) |
| (iii) | all $l\ge12$ | CF_{A'}$(l,k'_l)$ | $\sigma(n)\le k'_l$ | **none at all** |
| (iv) | all $l\ge19$ | CF_A$(l,k'_l)$ | $\sigma(n)\le k'_l$ | Ellison 1971, head only (cited; verify) |
| (v) | $l\ge l_B$ | CF_A$(l,k_l)$ | $\sigma(n)\le k_l$ | Baker / Rhin, tail (cited; constant unverified) |

**Proof of (i).**
- Since $k_l\le2578$ for $l\le129$, $(\mathrm{Gap}_{l,k_l})$ holds: use l ≥ 18 with k ≤ 1538 when $l\le76$ (because $k_{76}=1519$), and l ≥ 20 with k ≤ 2592 otherwise.
- Prop 1.5(i) then gives $\#\{\sigma>k_l\}\le R_{A}(l,k_l)\le2^{l-rk_l}<1$.
- A count below 1 is 0. ∎

**Proof of (iii).**
- Lemma 1.3 needs $k'_l\le2^{l-1}$. A survivor through $k'_l$ lies in $A'_l$ and has every $x_t\ge1-k'_l2^{-l}$.
- So $\#\{\sigma>k'_l\}\le(1-\varepsilon)^{-\lambda^*}R_{A'}(l,k'_l)\le(1-\varepsilon)^{-\lambda^*}2^{-r}$, with $\varepsilon=k'_l2^{-l}$.
- This is $<1$ iff $\varepsilon<1-2^{-r/\lambda^*}=0.0686$, which holds for $l\ge12$ ($k'_{12}=241$, $241/4096=0.059$). ∎

**Proof of (ii).** Same as (iii). $A'_l=A_l$ needs $(\mathrm{Gap}_{l-1,l})$, which Lemma 1.4(a) gives for $19\le l\le1538$ ~~.~~ **, and in fact for $19\le l\le2592$** *(AUDIT 11-24: A2 item 4)*. ∎

**Proof of (iv).** For $l>1538$ *(AUDIT 11-24: A2 item 4 — for $l>2592$ suffices)*, $A'_l=A_l$ follows from Ellison's explicit bound $|2^t-3^o|>2^te^{-t/10}$ ($t\ge28$; cited, verify). It gives $1-x_t>e^{-t/10}\ge2^{-0.145l}>l\,2^{-l}$ for every ~~$t\le l$~~ **$28\le t\le l$**. *(AUDIT 11-24: A2 §3 row (iv). The pairs with $t<28$ are covered by Lemma 1.4(a): $\mathrm{Gap}_{l-1,27}$ holds for every $l\ge19$, since $27\le1538$. Ellison is stated only for $t\ge28$, so this has to be said.)* Ellison is used **only for the head** ($t\le l$). It is far too weak for the tail ($t\approx20l$), and the tail never needs it, because Lemma 1.3 handles $t\le k$ with no Diophantine input. ∎

**Proof of (v).** Baker for two logarithms gives $1-x_t\ge c\,t^{-C}$. Then $(\mathrm{Gap}_{l,k_l})$ holds once $2^{l}>(20l)^{C+1}/c$. ∎

**What is unconditional, exactly.**
- The implication "CF_{A'} at $k'_l$ for all $l\ge l_0$ ⇒ $\sigma(n)\le\lfloor\log_2 n/r\rfloor+2$ for all $n\ge2^{\max(l_0,12)}$" uses no Diophantine citation (row iii).
- In the $A_l$ form it is citation-free for $l\le1538$ (rows i–ii). Above that it needs Ellison for the head only (iv), or Baker/Rhin to keep the sharper $k_l$ (v).
- **Nothing in the chain needs Baker for the tail.**
- $A'_l\supseteq A_l$, and they coincide for ~~$19\le l\le1538$~~ **$19\le l\le2592$** *(AUDIT 11-24: A2 item 4)*. So CF_{A'} and CF_A are the same statement on every window that has been or could be tested.

**Corollary 9.3a. PROVED (implication).** If CF_{A'} (or CF_A with Ellison) holds for all $l\ge l_0$, every $n\ge2^{l_0}$ has $\sigma(n)\le19.983\log_2n+2$. Every orbit then enters $[1,2^{l_0})$. If $2^{l_0}$ lies inside the verified range (all $n<2^{68}$ reach 1), the Collatz conjecture follows. **CF_A is Collatz-strength**: it implies the open strong form $\sigma(n)=O(\log n)$, with the explicit constant $1/r$.

**Corollary 9.3b (CF_A at depth ≈ (1+c)l ⇒ the target T_c). PROVED (implication).** *(AUDIT 11-24: A1 §2(a)–(c), L0 — the corollary that no file stated. Proof taken from A1 and re-verified line by line here.)*

**Input.** For $c>0$ let
> **CF_A[c].** There is $l_0$ such that for every $L\ge l_0$ and for **both** $m\in\{\lfloor cL\rfloor,\ \lfloor c(L-1)\rfloor-1\}$: CF_A$(L,L+m)$, i.e. $R_{A_L}(L,L+m)\le2^{L-r(L+m)}$.

**Statement.** Let $0<c\le1$. Assume CF_A[c]. Then there is $N_0$ (ineffective exactly when $l_0$ is) such that for every real $N\ge N_0$:
$$\#\{n\in\mathbb Z\cap[N,2N):\ \sigma(n)>(1+c)\log_2N\}\ <\ 3\cdot2^{r}\,N^{1-r(1+c)},\qquad 3\cdot2^r=3.1059\ldots$$
The Diophantine input is citation-free while $(1+c)L\le2592$ (Lemma 1.4(a)); above that it uses Ellison 1971 as cited in (iv) (not checked from source).

*Proof.*
- **Gap at the depths used.** Every depth below is $k\le(1+c)L$ in a window $W_L$.
  - If $L\ge20$ and $k\le2592$: $\mathrm{Gap}_{L,k}$ by Lemma 1.4(a).
  - Otherwise ($L$ large): pairs with $t\le27$ are covered by Lemma 1.4(a) ($\mathrm{Gap}_{L,27}$, $L\ge18$). For $28\le t\le k$, Ellison gives $1-3^o/2^t>e^{-t/10}\ge2^{-0.1443k}\ge2^{-0.2886L}$ (as $k\le2L$), and this exceeds $k/2^{L+1}\le L/2^{L}$ once $0.7114L>\log_2L$, i.e. for all $L\ge2$. So $\mathrm{Gap}_{L,k}$ holds. *(This is A1's L2 check, done here for $c\le1$.)*
- **Windows.** Put $l=\lfloor\log_2N\rfloor$, so $2^l\le N<2^{l+1}$ and $[N,2N)\subseteq W_l\cup W_{l+1}$. Put $D=(1+c)\log_2N\ge(1+c)l$. If $\sigma(n)>D$ then $\sigma(n)>k$ for every integer $k\le D$.
- **The $W_l$ part.** Take $k_1=\lfloor(1+c)l\rfloor=l+\lfloor cl\rfloor\le D$, i.e. $m=\lfloor cl\rfloor$ in window $L=l$. By Prop 1.5(i) (under $\mathrm{Gap}_{l,k_1}$) and CF_A$(l,k_1)$:
  $$\#\{n\in W_l:\sigma(n)>k_1\}\le R_{A_l}(l,k_1)\le2^{l-rk_1}<2^{\,l-r(1+c)l+r}=2^r\,2^{l(1-r(1+c))}\le2^r N^{1-r(1+c)} .$$
  The strict step uses $k_1>(1+c)l-1$. The last step uses $2^l\le N$ and $1-r(1+c)>0$ (true since $r(1+c)\le0.1001$).
- **The $W_{l+1}$ part.** Take $L=l+1$ and $k_2=\lfloor(1+c)l\rfloor\le D$. Then $k_2-L=\lfloor cl\rfloor-1=\lfloor c(L-1)\rfloor-1=:m$, the second depth of CF_A[c]. For $L\ge l_0$ large enough that $c(L-1)\ge2$ we have $m\ge1$, so $k_2>L$. As before,
  $$\#\{n\in W_{l+1}:\sigma(n)>k_2\}\le2^{\,l+1-rk_2}<2^{1+r}\,2^{l(1-r(1+c))}\le2^{1+r}N^{1-r(1+c)} .$$
- **Sum.** The count over $[N,2N)$ is at most the sum of the two window counts, which is $<(2^r+2^{1+r})N^{1-r(1+c)}=3\cdot2^rN^{1-r(1+c)}$.
- **Threshold.** $N_0=2^{L_1}$ with $L_1$ the least integer $\ge\max(l_0,20)$ such that $c(L_1-1)\ge2$ (window $l$ needs $l\ge l_0$; window $l+1$ is then automatic). ∎

**Notes.**
- **Constant.** $2^r=1.035297$, so $C_0=3\cdot2^r=3.1059$. *A1 §2(c) and the ledger state $C_0<3.1$; the verified value is $C_0<3.106$ (slightly above 3.1). Flagged in the audit CHANGELOG; nothing downstream depends on the third digit.*
- **Why two depths.** CF_A at a larger $k$ does not imply it at a smaller $k$: $R_A$ decreases in $k$, but so does the bound $2^{L-rk}$. Every conditional theorem in the chain (CFA §8, ZU §COLL-B, A2_DENSITY T5, SUBSPACE) is pointwise in $(l,m)$, so asking for two $m$ per window costs nothing (A1 §2(c)).
- **What is and is not proved.** The implication CF_A[c] ⇒ $T_c$ is PROVED (with Ellison cited above $(1+c)L>2592$). **CF_A[c] itself is OPEN**: it reduces, mod the p-adic Subspace Theorem (ineffective $N_0$), to (B**) at rate $2^{-0.1815m}$ uniformly over the $o_p$ large-deviation window, which rests on the single open hypothesis DCB_κ (`DCB_KAPPA_2026_11_24.md`). CFA Thm 1 proves CF_A only for $m\le m_0(l)\approx9.99\log_2l$, which gives no count gain over Terras (A2 §5(b)).
- **Exponent.** $1-r(1+c)$ equals the iid-parity benchmark at depth $(1+c)\log_2N$ (A1 §3, VERIFIED). At the conditional $c\approx0.10$–$0.13$ (DCB_κ) it is about $0.945$.

**Sharpness.**
- The model's typical window maximum is $k^*(l)=l/r-O(\log l)/r$ (Lemma 4.2), so $k_l$ sits about $(1.5\log_2k-3.3)/r$ steps past $k^*$. At l = 49 that is roughly 230 steps.
- Record g30 (l = 49, σ = 886) reaches 90% of $k_{49}=980$ (§9.7).

### 9.4 Relation to LD(θ, c). PROVED
Write $M_{\rm iid}=M_{\rm iid}(l,k,\lambda^*)$. Lemma 4.3 and $M_{\rm iid}\ge M(k)$ give
$$M(k)\ \le\ M_{\rm iid}\ \le\ 2^{l}\rho^k\,\mathbb Q(H_l)\ \le\ 2^{\,l-rk}\ \le\ 2^{1.5\log_2k+1.73}\,M(k).$$
The inequality $M_{\rm iid}\ge M(k)$ holds because the running-min weight exceeds 1 on model survivors.

1. **LD with θ = 0 at $(l,k)$ ⇒ CF_A$(l,k)$**, since $R_A\le M_{\rm iid}\le2^{l-rk}$.
2. **CF_A$(l,k)$ ⇒ LD at $(l,k)$ with $2^{\theta l}=2^{l-rk}/M_{\rm iid}\le2^{1.5\log_2k+1.73}$**, i.e. $\theta_l\le(1.5\log_2k+1.73)/l\to0$.
   - So CF_A for all large $l$ (at depths $k=k^*+cl$) ⇒ LD(θ, c) for **every** θ > 0 and c > 0.
   - At its own depth $k_l$, CF_A gives the sharper conclusion $\sigma\le l/r+2$. LD(θ, c) gives only $(1/r+c)l$.
3. **LD(θ, c) with θ > 0 does not imply CF_A.** It allows $R_A$ to exceed the closed form by up to $2^{\theta l-O(\log l)}$.
4. **Ordering:** LD(0) ⇒ CF_A ⇒ LD(θ) for all θ > 0, with LD's conclusion weaker. None of the three is known. Data (§9.6): LD(0) is **false** (θ(33) = +0.060), while CF_A holds with ≥ 3.1 bits to spare. That gap is exactly the room between $M_{\rm iid}$ and its ceiling $2^{l-rk}$.

**In words:** CF_A = "the real Chernoff sum stays under the model's closed-form ceiling". The ceiling is above the model by roughly $-\log_2\mathbb Q(H_l)$ plus the ballot gap, about 4–6 bits at l = 20..34, growing like $\Theta(\log l)$ (SKETCH, Prop 4.5).

### 9.5 The k = l + 1 identity, and why the full-window version fails. PROVED (identities), data (sign)
At $k=l+1$ the running min is just $x_{l+1}^{\lambda^*}$. Let $n=2^l+r\in W_l$ pair with $r\in[0,2^l)$.
- By Lemma 2.1 the two share $e_0,\dots,e_{l-1}$.
- $T^l(n)=T^l(r)+3^{o_l(r)}$, so $e_l(n)=1-e_l(r)$.
- Hence $\{x_{l+1}(n),x_{l+1}(r)\}=\{\tfrac32x_l(r),\tfrac12x_l(r)\}$.
- Uniformity of the head (Cor 2.3, Prop 2.2) gives $\sum_{r<2^l}x_l(r)^{\lambda^*}=2^l\varphi(\lambda^*)^l=2^l\rho^l$.

**(a) Exact identity.**
$$R_W(l,l+1)+R_{\rm low}(l,l+1)=2^l\rho^l\cdot\bigl((3/2)^{\lambda^*}+(1/2)^{\lambda^*}\bigr)=2^{l+1}\rho^{l+1}.$$

**(b) Bias form.** Let $s(r)=+1$ if $T^l(r)$ is even (so $n=2^l+r$ takes the odd step), and $-1$ otherwise. Let $\beta_W(l)$ be the $x_l^{\lambda^*}$-weighted mean of $s$ over $r<2^l$. Then
$$R_W(l,l+1)=2^l\rho^{l+1}(1+\gamma\beta_W),\qquad R_{\rm low}(l,l+1)=2^l\rho^{l+1}(1-\gamma\beta_W).$$
The CF bound at $k=l+1$ is $2^{l-r(l+1)}=2^l\rho^{l+1}$, **exactly half of the full period**. Therefore
$$\text{margin}_W(l,l+1)=\log_2\frac{1+R_{\rm low}/R_W}{2}=-\log_2(1+\gamma\beta_W),\qquad\text{CF}_W(l,l+1)\iff\beta_W(l)\le0\iff R_W\le R_{\rm low}.$$
*Check (`an_cf_exact.txt`):* l = 5 has $R_W/R_{\rm low}=1.30887$, giving margin $\log_2((1+1/1.30887)/2)=-0.1811$, as listed.

**(c) Why it fails.**
- **In the iid model the W-version holds with equality at k = l + 1.** A fair $e_l$ gives exactly $2^l\rho^{l+1}$. CF_W at $l+1$ is therefore a knife-edge: it needs the deterministic bit $e_l$ to have weighted bias $\le0$, a fine-scale parity property unrelated to survival.
- **Data:** $\beta_W>0$ at every tested l = 5..26. $R_W/R_{\rm low}$ runs 1.309, 1.191, 1.179, 1.058, … down to 1.0002 (l = 26). So CF_W fails at $k=l+1$ by −0.18 bits at l = 5, falling to −0.0002 bits at l = 26.
- *Why the bias is positive (SKETCH).* The heaviest class $r=2^l-1$ (the "−1 family") has $x_l=(3/2)^l$ and $T^l(r)=3^l-1$ even, so $s=+1$. Its weight fraction is exactly $\bigl((3/2)^{\lambda^*}/(2\rho)\bigr)^l=(p^*)^l$, which is 0.10 at l = 5 and decays. The rest of the bias is not explained. Positivity for all l is **not proved**.
- **Deep failures at l = 5, 6, 7** (W min margin −0.547 at k = 53, −0.375 at k = 52, −0.014 at k = 50). In these tiny windows, integers already dead by time $l$ (σ ≤ l) lie on orbits that later climb, so their running min over $(l,k]$ can exceed 1 with no survivor behind them. This is the same "dead-then-recovered" defect that sinks the endpoint weight (§6.2). *(Mechanism inferred; individual integers not inspected.)*

**(d) The A_l version at k = l + 1 is a theorem, for every l ≥ 1.** The same computation over $A_l$ uses $\sum_{n\in A_l}x_l^{\lambda^*}=2^l\rho^l\mathbb Q(H_l)$ (Lemma 4.1(3) plus Cor 2.3) and gives
$$R_A(l,l+1)=2^l\rho^{l+1}\,\mathbb Q(H_l)\,(1+\gamma\beta_A)\ \le\ 2^{\,l-r(l+1)}\cdot\mathbb Q(H_l)\cdot2p^*.$$
Since $\mathbb Q(H_l)\le\mathbb Q(H_1)=p^*$: **margin$_A(l,l+1)\ge-\log_2(2p^{*2})=0.329$ bits for all l.** PROVED.
- The exact margin is $-\log_2\mathbb Q(H_l)-\log_2(1+\gamma\beta_A)$.
- $\mathbb Q(H_l)\asymp l^{-1/2}$ (Sparre Andersen, zero-drift walk; cited, SKETCH), so the margin grows like $\tfrac12\log_2l+O(1)$.
- Data: 2.73 bits (l = 20) to 3.13 (l = 34), an increase of 0.40 against the predicted $\tfrac12\log_2(34/20)=0.38$.

### 9.6 Data tables (read from outputs; no new runs)
Margin = $(l-rk)-\log_2R_S(l,k)$ in bits; positive means the CF inequality holds.

**Table A: l = 5..26, every k from l+1 to k_end** (`al_cf_stress.txt`, `an_cf_exact.txt`).

| l | k_end | CF_W at k=l+1 | CF_W min (k) | CF_A at k=l+1 | CF_A min (k) | log2(R_W/R_A) |
|---|---|---|---|---|---|---|
| 5 | 103 | −0.181 | −0.547 (53) | 1.658 | **1.072 (51)** | 1.58–2.29 |
| 6 | 100 | −0.120 | −0.375 (52) | 1.695 | 1.622 (40) | 1.57–3.36 |
| 7 | 89 | −0.114 | −0.114 (8) | 1.880 | 1.880 (8) | 1.91–3.63 |
| 8 | 89 | −0.040 | same | 2.256 | same | 1.92–3.77 |
| 9 | 130 | −0.013 | same | 2.233 | same | 1.72–2.79 |
| 10 | 130 | −0.0044 | same | 2.270 | same | 1.66–2.71 |
| 11 | 129 | −0.0101 | same | 2.271 | same | 1.73–3.10 |
| 12 | 126 | −0.0002 | same | 2.375 | same | 1.93–3.01 |
| 13 | 154 | −0.0084 | same | 2.445 | same | 1.89–3.22 |
| 14 | 130 | −0.0070 | same | 2.450 | same | 1.98–3.30 |
| 15 | 184 | −0.0034 | same | 2.536 | same | 1.43–2.94 |
| 16 | 173 | −0.0014 | same | 2.648 | same | 2.19–2.92 |
| 17 | 173 | −0.0004 | same | 2.641 | same | 2.21–3.02 |
| 18 | 222 | −0.0010 | same | 2.689 | same | 1.80–2.77 |
| 19 | 232 | −0.0015 | same | 2.684 | same | 1.50–2.75 |
| 20 | 273 | −0.0005 | same | 2.726 | same | 1.27–2.77 |
| 21 | 273 | −0.0008 | same | 2.790 | same | 1.59–2.80 |
| 22 | 295 | −0.0003 | same | 2.792 | same | 1.00–2.79 |
| 23 | 336 | −0.0004 | same | 2.828 | same | 1.10–2.83 |
| 24 | 347 | −0.0004 | same | 2.896 | same | 1.76–2.90 |
| 25 | 425 | −0.0003 | same | 2.896 | same | 0.24–2.90 |
| 26 | 417 | −0.0002 | same | 2.931 | same | 0.59–2.93 |

- "same" means the minimum sits at $k=l+1$. For l ≥ 8 the only W-violation is at $k=l+1$.
- For l ≥ 7 the CF_A minimum is at $k=l+1$, exactly where §9.5(d) controls it.
- **The full window carries 0.2–3.8 bits more weight than $A_l$.** That excess is the dead-head mass.

**Table B: l = 20..34, at fixed λ\*, on the depth grid k = k* + D, D ≤ 100** (`aj_theta_fixed.txt`, `am_theta_big.txt`).

| l | k* | θ(l) at λ* (max log2(R_A/M_iid)/l) | CF_A min margin, k ≥ k* | log2 R_A at k*+100 | l − r·k_l (k_l) | CF_A(l, k_l)? |
|---|---|---|---|---|---|---|
| 20 | 230 | −0.042 | 5.730 | −5.458 | −0.018 (400) | yes |
| 21 | 246 | −0.054 | 6.156 | −5.531 | −0.019 (420) | yes |
| 22 | 264 | −0.035 | 5.913 | −2.810 | −0.020 (440) | yes |
| 23 | 281 | +0.004 | 5.106 | −3.132 | −0.021 (460) | yes |
| 24 | 298 | −0.006 | 5.394 | −4.251 | −0.021 (480) | yes |
| 25 | 316 | +0.007 | 5.320 | −1.138 | −0.022 (500) | yes |
| 26 | 333 | +0.020 | 4.990 | −2.572 | −0.023 (520) | yes |
| 27 | 352 | +0.031 | 4.715 | −2.158 | −0.024 (540) | yes |
| 28 | 370 | −0.003 | 5.624 | −3.309 | −0.025 (560) | yes |
| 29 | 389 | −0.018 | 6.097 | −4.278 | −0.026 (580) | yes |
| 30 | 406 | +0.001 | 5.562 | −3.155 | −0.027 (600) | yes |
| 31 | 425 | +0.007 | 5.445 | −1.893 | −0.028 (620) | yes |
| 32 | 443 | +0.015 | 5.360 | −0.613 | −0.029 (640) | yes |
| 33 | 462 | **+0.060** | **3.883** | −0.263 | −0.029 (660) | yes |
| 34 | 479 | +0.049 | 4.234 (all k ≥ 35: 3.125 at k = 35) | −0.393 (k = 579) | −0.030 (680) | yes |

- **Last column.** $R_A$ is non-increasing in $k$, and $\log_2R_A(k^*+100)<l-rk_l$ in every row. So **CF_A♭ at the theorem's depth $k_l$ holds for l = 20..34**, even though $k_l$ lies beyond the tested grid. l = 33 is the closest: −0.263 against −0.029.
- **LD(θ, c) checks** (from `aj`): at λ\* it holds at every l for c ∈ {0.5, 1, 1.5}. At λ = 0.77 (paying δ = 0.0156) it fails at l = 27 and 33.
- The l = 27..33 CF_A margins are on the D-grid only, not every k.

### 9.7 Record trajectories (`ak_records.txt`)
For one integer, the weight $w(n,k)=\min_{l<t\le k}x_t(n)^{\lambda^*}$ is at most $R_A(l,k)$. So $w(n,k)\le2^{l-rk}$ is a **necessary** condition for CF_A at that window. It is not sufficient. κ = σ for every row, consistent with Lemma 1.4(a), since σ ≤ 1538.

| record | n | l | σ | σ/l | k_l | σ/k_l | min single-integer margin (at k) |
|---|---|---|---|---|---|---|---|
| g25 | 2081751768559 | 40 | 606 | 15.15 | 800 | 0.76 | 6.30 (590) |
| g26 | 13179928405231 | 43 | 688 | 16.00 | 860 | 0.80 | 7.26 (684) |
| g27 | 31835572457967 | 44 | 712 | 16.18 | 880 | 0.81 | 6.65 (697) |
| g28 | 70665924117439 | 46 | 722 | 15.70 | 920 | 0.78 | 8.80 (716) |
| g29 | 739448869367967 | 49 | 728 | 14.86 | 980 | 0.74 | 11.37 (715) |
| **g30** | **1008932249296231** | **49** | **886** | **18.08** | **980** | **0.90** | **3.26 (872)** |
| g31 | 118303688851791519 | 56 | 902 | 16.11 | 1120 | 0.81 | 8.74 (882) |
| g32 | 180352746940718527 | 57 | 966 | 16.95 | 1139 | 0.85 | 7.90 (959) |
| g33 | 1236472189813512351 | 60 | 990 | 16.50 | 1199 | 0.83 | 10.08 (988) |
| g34 | 2602714556700227743 | 61 | 1005 | 16.48 | 1219 | 0.82 | 9.22 (964) |

- No record has any $k$ with a negative margin.
- Our own deep integers (l = 20..37, 41 entries) have margins ≥ 5.1 bits.
- **The tightest case is g30**: 3.26 bits. Up to about nine integers of g30's weight could share its window without breaking CF_A there.
- Every record satisfies Theorem 9.3's conclusion $\sigma\le k_l$.

### 9.8 Remarks
**Precision required. PROVED (scale); interpretive.**
- At the theorem's depth, the right side $2^{l-rk_l}\in[2^{-r},1)$. CF_A♭ is the assertion "the window's Chernoff mass is below 1".
- The window has $N=2^l$ integers, so CF_A asks for the average weight to be controlled at precision about $1/N$, after about $19\,l$ deterministic tail steps.
- The trivial head-only bound (§6.1) is $2^{(1-r)l}$, so CF_A must beat it by $N^{0.95}$.
- Its slack over the iid model is only $\Theta(\log l)$ bits (§9.4). **CF_A is a "model-exact up to polylog" statement at probability scale 1/N.**
- *Model plausibility (SKETCH).* The model's expected count at $k_l$ is $M(k_l)\approx C\,k_l^{-3/2}\,2^{l-rk_l}\lesssim C(l/r)^{-3/2}$, which is summable over $l$. A first-moment Borel–Cantelli heuristic therefore predicts only finitely many windows with a survivor past $k_l$. That is why a depth of $l/r+O(1)$, rather than $(1/r+c)l$, is the natural target.

**Why the A_l restriction is natural, not a patch.**
1. **It loses nothing.** Survivors through $k$ lie in $A_k\subseteq A_l$ (Prop 1.5).
2. **It is a head event.** $A_l$ is a union of residue classes mod $2^l$, so Terras counts it exactly, and the restriction lives entirely in the part we control. The tail, where all the difficulty is, is untouched.
3. **It removes pure loss.** $W_l\setminus A_l$ consists of integers already dead by time $l$. They contribute weight only when their orbits recover. This is the endpoint-weight defect again: 0.2–3.8 bits of $\log_2(R_W/R_A)$ with no survivor behind it.
4. **It is the model's own normalisation.** Lemma 4.3 bounds the head-restricted model by $2^{l-rk}\mathbb Q(H_l)$. The factor $\mathbb Q(H_l)$ is exactly the margin that makes CF_A at $k=l+1$ a theorem (§9.5(d)). The W-version sits on the knife-edge of the model's equality (§9.5(c)).
5. **The restriction is not cosmetic.** CF_W is false, CF_A is true everywhere tested, and the difference is precisely the dead head.

**Families.** Family sizes are flat (§6.3 update). A window of F near-survivors adds about $\log_2F$ bits. Current CF_A margins (≥ 3.1 bits) absorb F up to about 8 at the tightest window. The F_max = 7–15 seen at the ~1000-survivor depth is not the relevant depth, but it is the same order. See red team (1).

### 9.9 Red team of the §9 edits: the two weakest points
1. **CF_A has been tested at small l and mostly at moderate depths.**
   - Direct coverage is every k only for l ≤ 26 (k ≤ k_end), and the D-grid k ≤ k* + 100 for l = 27..34. The theorem's depth $k_l$ is reached only via monotonicity.
   - The minimum margin is not growing uniformly. l = 33 (3.88 on the grid) and l = 34 (3.13 at k = l+1, 4.23 deep) are the lowest since l = 26. The deep margin drops when a window holds a cluster of long survivors: l = 33 has 2 survivors at k* + 80, and l = 34 has 10 at k*.
   - The k = l+1 margin provably grows like ½log2 l. The deep margin is controlled by tree-type clusters, whose size $F_{\max}=2^{o(l)}$ is unproved; observed max 15, slope 0.026 bits per l.
   - A window with about 2^4 deep near-survivors would break CF_A even if the conclusion σ ≤ k_l still held there. **CF_A is strictly stronger than its conclusion**, and the excess is exactly this cluster risk.
2. **The Diophantine boundary and the head set.**
   - The A_l form is citation-free only for 18 ≤ l ≤ 1538, or ≤ 129 at the sharper depth $k_l$.
   - Above that it rests on Ellison (head, row iv) or Baker/Rhin (row v). Neither constant was checked from source here.
   - The fully unconditional row (iii) is stated over $A'_l$, which is known to equal $A_l$ only for ~~l ≤ 1538~~ **19 ≤ l ≤ 2592** *(AUDIT 11-24: A2 item 4)*. For larger l, CF_{A'} could in principle be a different, larger-set conjecture than the tested CF_A, though Ellison rules this out if its statement is as cited.
   - Also: positivity of β_W (why CF_W fails at l+1) is data plus a partial sketch, not a theorem. Nothing in the reduction depends on it.

**Open items (current list).**
1. Push CF_A coverage to every k (not just the grid) at l = 27..36, and directly at $k_l$. That is a run; it needs sizing and approval. `am` measured 1.5 GB and 27 min on 1 core at l = 34.
2. Verify the Ellison 1971 and Rhin 1987 statements from source.
3. Bound tree-type family size, or reformulate CF_A per family with an explicit $F_{\max}$ factor.

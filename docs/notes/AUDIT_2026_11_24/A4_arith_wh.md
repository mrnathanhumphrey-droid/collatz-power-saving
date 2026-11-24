# A4 audit: arithmetic and WH layer (2026-11-24)

**Method.** Re-derived each step by hand. I ran no compute: no Python and no builds. I re-read the ST statement in Bilu, arXiv 0907.2098v1 (HTML), Thm 2.3 / 2.3′.

**Verdicts.** VERIFIED / CORRECTABLE (with the fix) / GAP / WRONG.

**Notation.** $\theta(a,j)=\{\eta2^a3^{-j}/2^N\}\in(-\frac12,\frac12]$.

---

## 0. Headline

| claim | verdict |
|---|---|
| **T1: the black set is a disjoint union of (box-truncated) triangles for every ε < 1/2** | **VERIFIED.** It cannot be broken, including at box corners and edges (§1). It gives **no separation**: for ε > 1/6, black points can sit next to a triangle's hypotenuse, and for ε ≥ 1/13 exits can be black |
| T2: pair-walk exits are white for ε < 1/13 | **VERIFIED** (§2) |
| Change of measure removing κ_h and Freedman | **VERIFIED**, modulo (U) as labelled (§3) |
| c ≈ 0.13–0.14 | **Arithmetic VERIFIED at budget 0.0979.** At the current budget it drops: **c ≈ 0.102** (ε = 0.21) / **0.105** (re-optimised ε ≈ 0.245) at budget 0.2065 with H = 2.3; **≈ 0.099 once H is re-coupled to the budget (H = 2.622)**. Still conditional on DCB_κ (§4) |
| Theorem R2 | **CORRECTABLE.** Fact (F2) and the ordering $K_1>K_2$ are not justified, because a later triangle can be entered through its floor. The case (E3) needs a one-line span fix; after it, R2 holds for every ε < 1/2 (§5) |
| Is separation used downstream? | Only in WH.5 / WH.6 (exits white, R hits), which T2 replaces for ε < 1/13. **At ε ∈ [1/13, 1/2), WH.6 and DCB_R's "R ≤ W+1" are lost.** DCB_κ does not use them. R2, Theorem S, (F1), (F3) and (F4) do not use separation |

---

## 1. T1 (WH_CONSTANTS §2.1)

**The rectangle identity.** From the definition, $\theta(b,k-1)\equiv3\theta(b,k)$ and $\theta(b+1,k)\equiv2\theta(b,k)\pmod1$. Hence $\theta(b,k-1)-\theta(b+1,k)\equiv\theta(b,k)$. This holds exactly mod 1: integer multiples commute with reduction. **VERIFIED.**

**Cone.**
- $C(y)\subset B$: the real multiple $2^{a'-a}3^{j-j'}\theta(y)$ has absolute value at most ε < 1/2, so it is the representative. ✓
- $C(y)$ is down-closed toward the corner. ✓
- $\theta\neq0$ and $\theta\neq\frac12$ on the box, since η is odd and $a<l<N-1$. So every size is finite. ✓

**Nested case.** $x\in C(y_1)$ with $a(x)\ge a_2\ge a_1$ and $j(x)\le j_2\le j_1$ gives $2^{a_2-a_1}3^{j_1-j_2}\lvert\theta_1\rvert\le\varepsilon$. So $y_2\in C(y_1)$, and $\theta_2$ is that real multiple. ✓

**Rectangle case.**
- The bottom row lies in $C(y_1)$ and the right column in $C(y_2)$, because $a(x)\ge a_2$ and $j(x)\le j_1$. ✓
- Induct with $k$ increasing and $b$ decreasing. The candidate value $\theta_c2^{b-a_2}3^{j_1-k}$ has absolute value at most $\lvert\theta_c\rvert\le\varepsilon$, so it is the representative. ✓
- $\theta(y_1)=3^{j_2-j_1}\theta(z)$ as reals, so $C(y_1)\subset C(z)$, and likewise $C(y_2)\subset C(z)$. ✓

**Maximal cones.**
- Two cones that meet are both contained in a third (the join). So the maximal cones are well defined and pairwise disjoint, and their union is B. ✓

**Attempts to break T1.**
1. *Corner outside the box* ($a<0$ or $j>o$). The truncation equals $C((0,j_0))$, $C((a_0,o))$ or $C((0,o))$, because the in-box corner value is the exact real multiple. It is still a cone. ✓
2. *Truncated join.* The join $(\min a,\max j)$ and the whole rectangle lie in the box whenever $y_1,y_2$ do. ✓
3. *A black point adjacent to the left wall* at $(a_*-1,j)$, $j\le j_*$. Its θ is one of $\theta(a_*,j)/2$ or $\theta(a_*,j)/2\pm\frac12$. If black, it must be the first; its cone then meets Δ and is absorbed, which contradicts maximality. So that point is white. ✓
4. *ε > 1/6 below the hypotenuse.* $3\theta$ can wrap: $\theta=0.4\mapsto0.2$. That gives a **black point adjacent to Δ, in a different maximal cone.** This does **not** contradict T1, but it kills separation (see §6).

**Verdict: VERIFIED.**
- The proof is complete and elementary; it needs ε < 1/2 only for "the real value is the representative".
- Red-team item 1 of WH_CONSTANTS (box truncation) is closed by attempts 1 and 2.

**§2.3 (triangle $a$-extent $\le K-\rho$ for ε ≤ 1/2).** The extent is $\log_2(\varepsilon2^K/\lvert r\rvert)+1$. **VERIFIED.**

---

## 2. T2 (WH_CONSTANTS §2.2)

**Hypotenuse exit.**
- $\theta(x')=4\cdot3^{-d}\theta(x)$ as reals, with absolute value in $(\varepsilon,4\varepsilon]$. It is white if $4\varepsilon<\frac12$.
- It is in fact white for all ε < 1/5, since $1-4\varepsilon>\varepsilon$ there. ✓

**Roof exit.**
- $t_b$ is well defined mod 3 once the real lift $\theta(b,j_*)$ is fixed.
- Doubling is exact on row $j_*$ for $b\le a'$, because $2^{a'-a_*}\lvert\theta_*\rvert\le4\varepsilon<\frac12$, using $x\in\Delta$. This needs ε < 1/8. ✓
- So $t_{b+1}\equiv2t_b\pmod3$. ✓
- If $t_{a_*}=0$, then $(a_*,j_*+1)$ is black with value $\theta_*/3$ and its cone strictly contains Δ. That needs $j_*<o$; when $j_*=o$ there is no roof exit. ✓
- Row $j_*+1$: $\lvert(\theta+t)/3\rvert_{\bmod1}\ge(1-4\varepsilon)/3$ for $t\in\{1,2\}$. ✓
- Row $j_*+2$: $T\equiv t\pmod3$ comes from $3\cdot(\theta+T)/9\equiv(\theta+t)/3$. So $T\in\{1,2,4,5,7,8\}$ and the distance is $\ge(1-4\varepsilon)/9$. ✓
- $(1-4\varepsilon)/9>\varepsilon\iff\varepsilon<1/13$. ✓
- All step types $(2,d)$ with $j\le j_*<j+d$ are covered. ✓

**Verdict: VERIFIED.**

**WH.3 / WH.5 / WH.11.**
- WH.3's separation $\frac1{10}\log\frac1\varepsilon$ was "proved by transcription" and never written out: **GAP**, but now unneeded.
- T2 gives WH.5's "every exit is white" rigorously, for ε < 1/13. **VERIFIED via T2.**
- Crossing length ≤ $s/(2\ln2)$ pair steps: **VERIFIED.**

---

## 3. Change of measure (WH_CONSTANTS §4.1)

**Measurability.** σ (the pair sums) fixes $j_i$, the colours and freeness. A free pair keeps $v>0$ in the middle under either order. So the ballot event is measurable with respect to (σ, orders of the non-free pairs), and the free balanced orders are i.i.d. fair, because $pq=qp$. Hence $\lvert\psi\rvert\le\mathbb E_{\mathbb P}f(\sigma)$. ✓

**Tilt invariance.** $\mathbb Q_p(\cdot\mid o)$ is uniform on the sequences with $o$ ones, so it does not depend on $p$. ✓

**Normalisation.** $\mathbb Q_{p'}(H,o)\gg L'^{-3/2}$: $\mathbb P(o)\asymp L'^{-1/2}$ at $p'=o/L'$, times a positive-bridge probability $\gg1/L'$. Standard. ✓

**Hölder step, re-derived.**
- $\mathbb E_{\mathbb P}f\le e^{-\lambda_rW_{\min}}\,(\mathbb E_{\mathbb P}[f^re^{r\lambda_rW_{\rm free}}])^{1/r}\,(\mathbb E_{\mathbb P}e^{r'\lambda_rU})^{1/r'}$.
- Since $c_i\le\cos\pi\varepsilon$ at white points, $f^re^{r\lambda_rW_{\rm free}}\le M_r:=\prod c_i^{r\mathbf 1[\sigma_i=1]}/(1-2p'q'(1-c_i^r))$.
- $M_r$ is a $\mathbb Q_{p'}$ martingale with $\mathbb E M_r=1$, because "free and white" is predictable. So $\mathbb E_{\mathbb P}M_r\le1/\mathbb Q_{p'}(H,o)=\mathrm{poly}$. ✓
- Numerics: $\lambda_2=0.0962$ against $\lambda=0.1028$ at ε = 0.21, i.e. 6.5% lower. ✓

**Verdict: VERIFIED**, modulo:
- (U), the near-zero occupation moment, as labelled;
- $W_{\min}$ being a lower bound on **every** path in $H$. Under DCB_κ, which holds off a set of probability $e^{-cL'}$, add that set's probability as an extra term. That is CORRECTABLE and harmless.

---

## 4. The loss ledger and c

**The ledger at budget 0.0979.** Every table entry I recomputed matches:

| quantity | value |
|---|---|
| λ(0.21) | 0.10284 |
| δ₀(0.21) | 0.07418 |
| δ₀(1/5) | 0.06720 |
| δ₀(1/2) | 0.45217 (= Parseval rate, since $1-2p^*q^*=p^{*2}+q^{*2}$) |
| c(0.21, β = 1) | 0.1381 |
| c(0.21, β = 0.6) | 0.1768 |
| DCB_R | 0.043 |
| §7 ceiling 1/(1+2.3) | 0.303 |

The general formula $c=\delta_0(1-\kappa)/(b+\delta_0(1-\kappa)+H\beta\delta_0)$ follows from "white pair-starts $=((1-\kappa)L'-\beta h)/2$". ✓

### Recompute at the current budget

A2_DENSITY T5 / §A2-loc gives $b=0.2065$ (or 0.256). This uses the source file's formula with $H=2.3$ as written.

| ε | δ₀ | δ₀(1−2ε) | c, b = .2065, β = 1 | c, b = .2065, β = 0.6 | c, b = .256, β = 1 | c, b = .256, β = 0.6 |
|---|---|---|---|---|---|---|
| 0.18 | .05429 | .03475 | .0949 | — | — | — |
| 0.21 | .07418 | .04302 | **.1024** | .1223 | .0916 | — |
| 0.23 | .08925 | .04820 | .1048 | — | — | — |
| 0.25 | .10579 | .05290 | **.1052** | .1305 | **.0958** | .1163 |
| 0.27 | .12382 | .05696 | .1039 | **.1311** | .0953 | **.1177** |
| 0.30 | .15378 | .06151 | .0989 | .1281 | — | .1161 |

**Missed coupling: CORRECTABLE, and it matters.**
- $H=2+t_0/m$, and $t_0$ is set by Prop 2.4's remainder: $2^{-0.332t_0}\le2^{-bm}$, so $t_0=bm/0.332$.
- The 0.295 in the ledger (L10) is exactly $0.0979/0.332$.
- So $H=2.622$ at $b=0.2065$, and $H=2.771$ at $b=0.256$.

With the re-coupled H:

| budget | H | c, β = 1 | c, β = 0.6 | ceiling 1/(1+Hβ) |
|---|---|---|---|---|
| 0.2065 | 2.622 | **≈ 0.099** (ε ≈ 0.24) | **≈ 0.125** (ε ≈ 0.26) | 0.276 |
| 0.256 | 2.771 | **≈ 0.088** (ε ≈ 0.25) | — | — |

**Further adjustments at b = 0.2065.**
- With the r = 2 Hölder loss, H = 2.3 and ε = 0.21: c ≈ 0.099.
- DCB_R (C₀ = 1): c = 0.022 at b = 0.2065, and 0.018 at b = 0.256.
- §7's "c = 0.4 needs …" at $b=0.2065$: the condition becomes $\delta(0.6-0.4X)\ge0.0826$, so even δ = 0.452 needs $X=H\beta/(1-\kappa)\le1.04$. The row "1.2 → δ = 0.33" becomes δ = 0.69, above the ceiling, so impossible.

**All of these c are conditional on DCB_κ, a HYPOTHESIS.** No c > 0 is proved, as the file itself says.

**§5, "no uniform βh + o(l) coverage at fixed ε, PROVED by this example": CORRECTABLE.**
- "Generic η has black density 2ε" is asserted, not proved.
- Fix: average over odd η in the shell. For fixed $(a,j)$, the map $\eta\mapsto\eta w/2^K$ is equidistributed at scale $2^h$ (discrepancy via Theorem S partial quotients, $2^{c'l}\ll2^h$). So some η has at least $(2\varepsilon-o(1))$ of a fixed path's pair-starts black.

---

## 5. SUBSPACE: Theorem S, LB_exp, R2, §9, §10

### Theorem S, against the primary ST statement

Bilu Thm 2.3, as read in the arXiv HTML: S is a finite set of places containing ∞; at each place the forms are linearly independent with algebraic coefficients; $x\in\mathbb Z^n$; sup norm; the inequality is $\le\lVert x\rVert^{-\varepsilon}$; the conclusion is finitely many proper subspaces.

The application matches. Fixed forms $\{X_1,X_2\}$ at ∞, $\{X_1-X_2,X_2\}$ at 2 and $\{X_1,X_2\}$ at 3 are independent and independent of $(o,K,e)$. Primitivity is not required by ST but is used, legitimately, to pin $(A,B)=\pm P_i$.

| step | check | verdict |
|---|---|---|
| gcd step | $(x',y')\in\Lambda(3^o,K-v)$; the cases $K-v\le0$ and $K'\ge1$ both close; coprime with $K\ge1$ forces both odd | VERIFIED |
| 3-part | $e=\min(o,v_3x)$, and $(A,B)$ is primitive in both cases | VERIFIED |
| product of forms | $=\lvert xy\rvert3^{-e}2^{-K}$ | VERIFIED |
| $H(A,B)\le H$ | holds, so the direction of the implication is right | VERIFIED |
| line analysis | $D_i=0$ is the exact line; otherwise $2^K\mid D_i$ | VERIFIED |
| $x\ne0$ | needed, because of $(0,2^K)$ | VERIFIED |
| uniform in $o$ | holds | VERIFIED |
| swap to $\Lambda(3^{-j},2^{2m})$ | exact vector $(1,3^j)$, bound $\lvert xy\rvert\ge2^{2m-K_0}\max(3^j\lvert x\rvert,\lvert y\rvert)^{-\varepsilon}$ | VERIFIED |
| $\log_2H\le2.585l+m$, with an $O(\varepsilon l)$ loss | as stated | VERIFIED |
| LB_exp (§4.1) | — | VERIFIED (mod ST, ineffective) |
| §5.1 "shell −1 is a single η" | it has **two** representatives ($\xi'$ and $\xi'-2^m$; ZU_DECAY_CHECK §2.2). Still a sup problem | CORRECTABLE, wording |

### Theorem R2 (§8)

| step | check | verdict |
|---|---|---|
| §8.1 3-D system | product $=\lvert\eta r_1r_2\rvert2^{-K_1-K_2}/g'^3$; forms independent and fixed; $H(X)\le H$ | VERIFIED |
| Step 1 (Σα = 0) | reduce mod $2^{\min K}$; uses (F4) | VERIFIED (does not need $K_1>K_2$) |
| (E1) | Theorem S on $(r_1,r_2)$, either orientation of $d$; (F3) $c_1\le h-\rho_1$ | VERIFIED |
| (E1) exact pair | total ≤ $j_{\max}\log_23\le h$ (span argument) | VERIFIED |
| (E2) | as (E1) | VERIFIED |
| **(E3)** | **uses (F2)**: "positions in Δ₁ lie in $[a_1,a_2)$, so $c_1\le K_1-K_2$" | **CORRECTABLE**, see below |

**Why (F2) fails.**
- The walk enters triangles through the floor as well as the left wall (SUBSPACE §9.2 itself says so).
- So a triangle met later can have $a_2<a_1$: a corner up and to the left, with its floor above Δ₁, entered from below. Then $K_1-K_2<0$.
- The path can also occupy Δ₁ at $a\ge a_2$ (red-team point 1 of WH_CONSTANTS).
- Nothing proves $K_1>K_2$, $j_1<j_2$, or (F2).

**Fix for (E3).**
1. From (∗), $v_2(u_i-\eta)\ge K_{\max}-C$ for **both** $i$.
2. If either $u_i=\eta$, then both are exact, and the total is ≤ $j_{\max}\log_23\le h$.
3. Otherwise Theorem S gives $\rho_i\ge K_{\max}-C-h-K_0-\varepsilon\log H$ for both $i$.
4. Span bound: all path positions in $\Delta_1\cup\Delta_2$ lie in $[\min a_i,\ N_c-\min\rho_i]$. So $c_1+c_2\le K_{\max}-\min\rho_i\le h+\varepsilon\log H+K_0+C$.

R2 then holds as stated, with no ordering assumption.

**Corrected verdict on R2: VERIFIED (mod ST) after this fix.**
- It is independent of the colour ε < 1/2 via (F1) (§1, 2.3).
- It does not use separation.
- §8.4's lift ("merge $i'..i^*$ … $(K_{i'}-K_{i^*})$") has the same ordering dependence. Apply the same span fix. Its status stays SKETCH.

### §9 staircase

- Re-derived in $(a,v)$ coordinates, with $v_\Delta=0$, so $J_k=a_k+s/\ln2$.
- With $a_{k+1}=a_k+s/\ln2+d_1$, the bottom row of $\Delta_{k+1}$ sits at $j_k+\log_3(1/\varepsilon)$, i.e. just above Δ_k's white band. The wording "$j_{k+1}$ just above" means the bottom row, not the corner.
- The triangles are disjoint in $a$.
- Exits through the roof into the band. With the floor at 0 the ballot path cannot leave through the floor.
- Single-triangle Subspace bound: size $l^{0.6}\le h$. Bounded-R and R2 hold, since $R_0l^{0.6}\ll h$. (F3) holds.
- At small ε it is also consistent with T1 and T2. The pairwise rectangle points $(a_{k+1},j_k)$ lie outside both triangles, so they impose no extra forced relation.

**Verdict: VERIFIED as a statement about the method.**
- The walk-height input $v\le C\sqrt l$ holds with probability $1-\delta$ for $C=C(\delta)$, not $1-o(1)$ at fixed C. The conclusion is unchanged.

### §10

| item | verdict |
|---|---|
| 10.1, the digit bijection given the low bits (2 sign choices) | VERIFIED |
| 10.2, the path blocks are disjoint | VERIFIED |
| 10.3: blocks lie in $[c,N_c)$ while η's free bits are $[0,h)$ with $h\le c+t_0$, so they overlap only in $[c,h)$ | VERIFIED, and route (d) does reduce to constraint independence (= DCB-chain) |
| "Every block lies above η's digits" | slightly overstated (the overlap is $t_0$ bits) | CORRECTABLE, wording |

---

## 6. Downstream use of separation, and the ε regime

| place | uses separation? | status at ε ∈ [1/13, 1/2) |
|---|---|---|
| WH.5, "exits white" | yes (old) | T2 replaces it for ε < 1/13. **Fails above 1/13**: hypotenuse exits can be black for ε ≥ 1/5, and roof exits for ε ≥ 1/13 |
| WH.6, Chernoff, hits ≥ ε′R/2 | via WH.5 | **lost above 1/13** |
| SUBSPACE §5.3(iii), small triangles via exits | via WH.6 | **lost above 1/13.** DCB_κ absorbs it into the free density, a HYPOTHESIS |
| DCB_R, "R ≤ W+1" | via T2 | valid only for ε < 1/13 (the file restricts it correctly) |
| Tao Lemma 7.10 corner separation | — | not used in the dual |
| Theorem S, R2, (F1), (F3), (F4), §10 | no | unaffected |
| §9.2 / §10.2 white bands | stated, not load-bearing | white band is ≥ 1 row only for ε < 1/13 |

---

## 7. ZU §2, §3, §WH spot-check

| item | verdict |
|---|---|
| Lemma 2.3 | VERIFIED. CHECK's fix is right: constant 2, not 2·2^{0.336}, and $t\le l$. The exponent is $\log_2\log_23$ exactly |
| Prop 2.4 | VERIFIED. CHECK's fixes are right: shell −1 has two elements, two runs of length $2^t$, $C\le18$. The exponent 0.332 = ½·log₂log₂3 |
| Lemma 2.5 | VERIFIED |
| Prop 3.1 | VERIFIED |
| WH.4, pair-product formula | VERIFIED. Offset: the swapped odd is the $(j_i+1)$-th, which is cosmetic. $\log\cos y\le-y^2/2$ ✓ |
| WH.7, WH ⟸ DCB | VERIFIED modulo κ_h. κ_h is now removed by §3 |
| WH.2, why exponential weights fail | VERIFIED as a statement about the method: a polynomial tail cannot pay $e^{\delta s'}$, and $Q(x)=\mathbb E\,Q(\text{exit})$ inside a black triangle is exact. That the pointwise $e^{-\delta m}$ bound is actually false needs a lower bound on Q, so it is SKETCH as labelled. Not a proof that exponential decay fails |

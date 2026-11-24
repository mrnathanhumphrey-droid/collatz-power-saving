# WH constants: loss ledger, which losses are artefacts, best constant (2026-11-24)

**Scope.** Pen and paper plus reading. **No compute was run.**

**Read.**
- `ZU_DECAY_2026_11_24.md`: §WH (WH.1–WH.11), §COLL, §COLL-S, §COLL-B.
- `SUBSPACE_LBEXP_2026_11_24.md`: §5.2, §8 (in particular §8.6).
- Tao v7 §7, from a local text extract of arXiv 1909.03562v7 (pp. 35–50): Lemma 7.2, Lemma 7.4 and its proof, (7.50)–(7.51), (7.57).

**Tags.**
- PROVED: a complete argument is written here.
- SKETCH: an outline, with the missing rigour named.
- HYPOTHESIS: assumed, not proved.

**Notation.** As in ZU.
- $\theta(a,j)=\{\eta2^a3^{-j}/2^N\}$, taken as the representative in $(-\tfrac12,\tfrac12]$.
- The pair walk visits $x_i=(2i,j_i)$ and steps by $(2,d)$, $d\in\{0,1,2\}$.
- $p^*=\log_32$, $q^*=1-p^*$, and $2p^*q^*=0.46572$.
- $L'=l-m$ is the prefix length in (B**), and $h=\log_2\lvert\eta\rvert$.

> **(AUDIT 11-24: A1 M1/M2, A2 item 2, A4 §4; ledger "Constant c".)** Every c-value in this file was computed with budget **0.0979** and frequency height **H = 2.3**. Those are the floor-case values. The consistent values are: budget **0.1815** (A2-loc P1, PROVED mod ST, with the rigorous Var bound of CFA §8.1 Lemma V) and **H = 2 + 0.1815/0.332 = 2.547**. Recomputed: **c ≈ 0.104 (β = 1), ≈ 0.127 (β = 0.6) at ε = 0.21; c ≈ 0.10–0.13 overall; exponent ≈ 0.945**, all **conditional on DCB_κ**. See §6.2. **DCB_κ is stated precisely in `DCB_KAPPA_2026_11_24.md`; every mention of DCB$_\kappa$ below refers to that statement.**

---

## 0. Summary

| item | old | new | status |
|---|---|---|---|
| colour threshold ε | $\le e^{-29}$ (separation $\ge\sqrt8$ via Tao's $\frac1{10}\log\frac1\varepsilon$) | the partition into triangles holds for **every ε < 1/2**; pair-walk exits are white for **ε < 1/13** | PROVED (§2) |
| gain per white hit | $\gamma=\pi^2\varepsilon^2/2\approx3.2\times10^{-25}$ | $\lambda(\varepsilon)=-\ln\big(1-2p'q'(1-\cos\pi\varepsilon)\big)$, an O(1) quantity: $0.093$ at $\varepsilon=\frac15$ | PROVED (§3) |
| $\kappa_h$ | sketched, and **not** uniformly positive (it vanishes where the bridge forces the last pairs) | removed from the rate by a change of measure, at a cost of $\mathrm{poly}(l)$ plus one near-zero occupation moment | PROVED, except the occupation tail, which is SKETCH (§4) |
| Freedman slack | ×1/2 | ×1 (exact supermartingale) | PROVED (§4) |
| **new term** | implicit, and negligible at $e^{-29}$ | free black density $\kappa(\varepsilon)\approx2\varepsilon$: the real trade-off once ε = O(1) | SKETCH (§5) |
| δ (bits per position) | $5.4\times10^{-26}\kappa_h$ | 0.040 at ε = 0.21 under DCB$_\kappa$; 0.0049 under the deterministic WH.7 form | SKETCH (§5) |
| **c** | $5.5\times10^{-25}\kappa_h$ | ~~**≈ 0.13–0.14** (β = 1) and **≈ 0.18** (β = 0.6) under DCB$_\kappa$; **≈ 0.043** under the WH.7 form with $C_0=1$~~ **≈ 0.104 (β = 1), ≈ 0.127 (β = 0.6) at ε = 0.21, budget 0.1815, H = 2.547** under DCB$_\kappa$ *(AUDIT 11-24: A1 M1–M2 / §6 verdict — 0.13–0.14 is WRONG as a consistent SKETCH value: it uses budget 0.0979; A4 §4 arithmetic VERIFIED at 0.0979)*. DCB$_R$, $C_0=1$: ≈ 0.022 at budget 0.2065 (A4) | SKETCH, conditional on DCB (§6) |
| route ceiling | — | $c<1/(1+2.3\beta/(1-\kappa))\le0.303$ **for every δ**. *(AUDIT 11-24: A1 M2 — at H = 2.547: $\le1/(1+2.547)=0.282$.)* The pair method has $\delta\le0.452$, which equals the Parseval rate | PROVED (arithmetic, §7) |

**Main findings.**
1. **The $e^{-29}$ is an artefact.** It came from two things, and neither is needed in the dual:
   - Tao's crude separation constant, needed because his Hold jumps are unbounded.
   - The requirement that separation exceed the step length.
   In the dual, the triangle partition follows from an *exact* identity, with no threshold at all. "Exits are white" needs only ε < 1/13, because pair steps are bounded.
2. **With ε = O(1), δ is no longer the binding loss.** The binding terms become the free black density $2\varepsilon$, the frequency height ~~$2.3m$~~ **$2.547m$** with $\beta=1$, and the budget ~~0.0979~~ **0.1815** *(AUDIT 11-24: A1 M1–M2, A2 item 2)*.
3. **c ≈ 0.4 cannot be reached by improving constants inside this route.** At $H\beta=2.3$ the route is capped below 0.303 even with infinite δ. Reaching 0.4 needs two things (§7):
   - $H\beta/(1-\kappa)\lesssim1.2$, i.e. a smaller frequency height or an averaged β;
   - $\delta\gtrsim0.33$, i.e. a cancellation mechanism beyond threshold-white pair swaps. Those swaps give at most $\approx0.064$.

---

## 1. Ledger of the original δ and c (SUBSPACE §8.6). PROVED (as bookkeeping)

$$c\approx\frac{\delta}{0.0979+3.3\,\delta},\qquad \delta=\frac{\gamma\,c_2}{4\ln2},\qquad\gamma=\frac{\pi^2\varepsilon^2}{2},\qquad c_2=2p^*q^*\kappa_h .$$

| # | factor | value | source inequality | intrinsic or artefact? |
|---|---|---|---|---|
| L1 | $\varepsilon^2$ inside γ | $e^{-58}\approx6.5\times10^{-26}$ | WH.5. Separation $\frac1{10}\log\frac1\varepsilon\ge\sqrt8$ makes every exit white. This is Tao's Lemma 7.4 constant, transcribed in WH.3 | **artefact** (§2) |
| L2 | $\pi^2/2$ | 4.93 | WH.4: $\log\cos y\le-y^2/2$ | Taylor bound. Exact: $\lvert\cos\pi\theta\rvert\le\cos\pi\varepsilon$. It matters only at ε = O(1) |
| L3 | $2p^*q^*$ | 0.4657 | WH.4: P(pair balanced) under the tilt | **intrinsic** to the pair method (but see L5) |
| L4 | $\kappa_h$ | unbounded below | WH.5: h-transform ratio of ballot+bridge | **artefact**. Not uniformly positive (at the bridge end a pair can be forced), so it must be removed rather than bounded (§4) |
| L5 | ½ (pairs per position) | 0.5 | WH.4: only pair starts carry a swap | intrinsic to pairing. **No loss at the ceiling**: the pair method's maximal rate $-\log_2(1-2p^*q^*)/2=0.452$ equals the Parseval rate of Prop 3.4 |
| L6 | ½ (Freedman) | 0.5 | WH.7: hits $\ge\frac{c_2}{2}W$ | **artefact** (§4) |
| L7 | $1/\ln2$ | 1.443 | units | — |
| L8 | 0.0979 | $(0.0957+0.1001)/2$ | COLL-B.5: need $\rho^{2m}$, and the suffix collision floor $2^{0.0957m}$ | intrinsic to the CF_A/COLL-B chain. *(AUDIT 11-24: A1 M1, A2 item 2 — CORRECTABLE: 0.0979 assumes (A) at its floor, which needs the open A2-loc.4. With the proved (A) (A2-loc P1, excess $2^{0.2172m}A$) the budget is 0.2065, and with the rigorous Var bound (CFA Lemma V, budget rate $r$ not $2r$) it is **0.1815**. This file did not cite A2_DENSITY.)* |
| L9 | the "1" in 3.3 | — | the decay runs over $L'=l-m$ random prefix positions | intrinsic to the COLL-B split |
| L10 | the "2.3β" in 3.3 | 2.3 | $h\le c+t_0\le2m+0.295m$ (conductors up to $2^{2m}$ in (B**), and Prop 2.4's rate 0.332), with β = 1 coverage per frequency bit. *(AUDIT 11-24: A1 M2, A4 §4 — CORRECTABLE: $t_0=\text{budget}\cdot m/0.332$, and 0.295 is exactly 0.0979/0.332. So $H=2+\text{budget}/0.332$: **2.547 at 0.1815**, 2.622 at 0.2065, 2.771 at 0.256.)* | β = 1 is **genuine pointwise**: ×3 arcs (Prop 3.2) and Rhin-type $\eta=3^j-2^K$ (SUBSPACE §8.3) reach it. Averaging the shells $t\ge0$ could take 2.3 → 2 (§6.3) |
| L11 | $(1-\varepsilon_S)$ | ≈ 1 | the Subspace loss $\varepsilon l$ | negligible |
| L12 | **free black density** | $2\varepsilon$ | omitted in §8.6 ("DCB with $o(l)$ loss") | at $\varepsilon=e^{-29}$ it is $10^{-12}$, harmless. At ε = O(1) it is the main trade-off (§5) |

**Check:** $\gamma c_2/(4\ln2)=3.19\times10^{-25}\times0.4657/2.773=5.36\times10^{-26}\kappa_h$, and $c=\delta/0.0979=5.5\times10^{-25}\kappa_h$. This reproduces §8.6.

**Product of the artefact factors (L1, L2, L4, L6) between old and new δ:** about $10^{24}$. Of that, L1 accounts for $\approx10^{23}$–$10^{24}$, L6 for 2, and L4 for $1/\kappa_h$.

---

## 2. The colour threshold: the dual triangle lemma without separation

### 2.0 How Tao sets ε, and whether its size matters to him. Read in v7, p. 35 and pp. 37–41
- Tao fixes "$0<\varepsilon<1/100$ … a sufficiently small absolute constant", with "implied constants … not depend[ing] on ε".
- ε is used in three places:
  1. **Weakly black at 1/100**, in Claims (i)–(iii) of Lemma 7.4. His square-closing identity is $\theta(j,l)=\theta(j+1,l)-4\theta(j,l-1)$, which has a **coefficient 4**, see (7.15).
  2. **Separation** $\frac1{10}\log\frac1\varepsilon$ must exceed the $O(1)$ distance of the Hold first-passage point from the triangle, (7.50)–(7.51). That $O(1)$ has constants independent of ε, and Hold jumps are unbounded, so ε must be small.
  3. **The gain** $\exp(-\varepsilon^3)$ per white point (Lemma 7.2). He remarks that $\exp(-c\varepsilon^2)$ is available.
- **Its size does not matter to him.** His target is $n^{-A}$, and ε enters only through $C_{A,\varepsilon}$ and the condition $m\ge C_{A,\varepsilon}$.
- **In our exponential setting ε enters the rate directly.** So the transcription in WH.3/WH.5, which turned Tao's separation into $\varepsilon\le e^{-29}$, imported a constant that was free for him and costly for us.

### 2.1 Lemma T1 (partition into triangles for every ε < 1/2). PROVED
**Cone.** For a black point $y=(a,j)$, with $\lvert\theta(y)\rvert\le\varepsilon$, set
$$C(y)=\{(a',j'):a'\ge a,\ j'\le j,\ 2^{a'-a}3^{j-j'}\lvert\theta(y)\rvert\le\varepsilon\}\cap\text{box}.$$
- Since $\theta(a',j')\equiv2^{a'-a}3^{j-j'}\theta(y)\pmod1$ always holds, and the real product has absolute value at most $\varepsilon<\frac12$, the product **is** the representative.
- So $C(y)\subset B$, and on $C(y)$ the values are exact real multiples.
- $C(y)$ is a triangle in the sense of WH.3, with corner $y$ and size $s=\ln(\varepsilon/\lvert\theta(y)\rvert)$.

**Claim.** If $C(y_1)\cap C(y_2)\ni x$, then $C(y_1)\cup C(y_2)\subset C(z)$, where $z=(\min a_i,\max j_i)$.

*Proof.*
- **Nested case.** Say $a_1\le a_2$. If $j_1\ge j_2$, then $y_2\in C(y_1)$, because $\mathrm{dist}(y_1,y_2)\le\mathrm{dist}(y_1,x)\le s_1$ in the log metric. Hence $C(y_2)\subset C(y_1)$ by exactness.
- **Rectangle case.** Let $a_1<a_2$ and $j_1<j_2$, and put $\theta_c:=\theta(a_2,j_1)$.
  - The bottom row $(b,j_1)$, $b\in[a_1,a_2]$, lies in $C(y_1)$, since $b\le a_2\le a(x)$. So $\theta(b,j_1)=2^{b-a_2}\theta_c$ as reals.
  - The right column $(a_2,k)$, $k\in[j_1,j_2]$, lies in $C(y_2)$, since $k\ge j_1\ge j(x)$. So $\theta(a_2,k)=3^{j_1-k}\theta_c$ as reals.
  - The identity $\theta(b,k)\equiv\theta(b,k-1)-\theta(b+1,k)\pmod1$ (WH.3; coefficients 1 and 1) then gives, by induction over the rectangle,
    $$\theta(b,k)\equiv\theta_c2^{b-a_2}3^{j_1-(k-1)}-\theta_c2^{b+1-a_2}3^{j_1-k}=\theta_c2^{b-a_2}3^{j_1-k}(3-2)\pmod 1 .$$
    Each step is exact, because the right-hand side is a real number of absolute value at most $\varepsilon<\frac12$.
  - In particular $\theta(z)=\theta_c2^{a_1-a_2}3^{j_1-j_2}$, and $C(z)\supset C(y_1)\cup C(y_2)$. ∎
- **Consequence.** The cones containing a given black point form a finite set that is closed under joins, so each black point lies in a **unique maximal cone**. Distinct maximal cones are disjoint, and $B=\bigsqcup$(maximal cones).
- No threshold is used beyond $\varepsilon<\frac12$, and **no separation** is used.
- The join $z$ lies in the box whenever $y_1,y_2$ do.

**Remark (where my first attempt went wrong).** A Tao-style "weakly black" closing rule, ($\lVert\theta_{\rm right}\rVert,\lVert\theta_{\rm below}\rVert\le\varepsilon\Rightarrow\lVert\theta\rVert\le\varepsilon/2$), holds exactly for $\varepsilon<\frac15$, and 1/5 is sharp: $\theta=\frac25$ has neighbours $\mp\frac15$. That rule is **not needed**. The rectangle identity uses exact boundary values, so it never asks whether an interior point is black a priori.

### 2.2 Lemma T2 (pair-walk exits are white for ε < 1/13). PROVED
**Setting.** Let $\Delta$ be a maximal triangle with corner $(a_*,j_*)$ and $\theta_*=\theta(a_*,j_*)$. Let $x=(a'-2,j)\in\Delta$ and $x'=(a',j+d)\notin\Delta$.

- **Hypotenuse exit ($j+d\le j_*$).** $\theta(x')=2^{a'-a_*}3^{j_*-j'}\theta_*$ as reals, with absolute value in $(\varepsilon,4\varepsilon]$. It is white if $4\varepsilon<\frac12$.
- **Roof exit ($j+d\in\{j_*+1,j_*+2\}$).**
  - For $b\ge a_*$ with $2^{b-a_*}\lvert\theta_*\rvert<\frac12$, write $\theta(b,j_*+1)\equiv(\theta(b,j_*)+t_b)/3$ with $t_b\in\{0,1,2\}$.
  - Doubling is exact on row $j_*$, so $t_{b+1}\equiv2t_b\pmod3$.
  - **Maximality** gives $t_{a_*}\ne0$. Otherwise $\theta(a_*,j_*+1)=\theta_*/3$ would be black, and its cone would strictly contain $\Delta$.
  - Hence $t_b\ne0$ along the whole row, and:
    - $\lvert\theta(a',j_*+1)\rvert\ge(1-4\varepsilon)/3$;
    - $\theta(a',j_*+2)\equiv(\theta(a',j_*)+T)/9$ with $T\equiv t\not\equiv0\pmod3$, so $\lvert\theta\rvert\ge(1-4\varepsilon)/9$.
  - Here $\lvert\theta(a',j_*)\rvert\le4\varepsilon$, since $(a'-2-a_*)\log2\le s$.
- **Conclusion.** Both bounds exceed ε iff $\varepsilon<\frac1{13}$. So for $\varepsilon<\frac1{13}$, **every pair-walk step out of a triangle lands on a white point.** This is deterministic. ∎
- If $j_*=o$, no roof exit is possible.

**Answer to brief item 1.** The $e^{-29}$ is not a worst-case separation constant that needs averaging. It is a transcription artefact:
- the partition needs no ε at all, beyond $\varepsilon<\frac12$;
- white exits need $\varepsilon<\frac1{13}$.

"White" can be defined with an O(1) threshold, with no separation statement.

### 2.3 Per-triangle bookkeeping. PROVED
A triangle with corner $\theta_*=r/2^K$ has $a$-extent at most $\log_2(\varepsilon2^K/\lvert r\rvert)+1=K-\rho+\log_2\varepsilon+1$.
- For $\varepsilon\le\frac12$ this is at most $K-\rho$. So SUBSPACE (F1) holds as stated for every admissible ε.
- WH.8 and the Subspace arguments (Theorem S, R2, the §8.4 induction) use only (F1)–(F4). They are therefore **independent of ε**.

---

## 3. Gain per white hit: quadratic is sharp only for small θ. PROVED

- **Exact per-pair factor.** Conditionally on the pair sums, a free balanced pair contributes $\lvert\cos\pi\theta\rvert$ (WH.4).
  - For small θ, $\lvert\cos\pi\theta\rvert=1-\pi^2\theta^2/2+O(\theta^4)$.
  - Any average of unit vectors whose phases lie within an arc of length $O(\theta)$ has modulus $1-O(\theta^2)$.
  - **So no pairing or phase estimate can give a gain linear in ε for small θ.** Quadratic is sharp.
- **That is irrelevant once ε = O(1).** By §2, white means $\lvert\theta\rvert>\varepsilon$ with ε up to 1/2. So **every white hit gives an O(1) factor**, $\le\cos\pi\varepsilon$.
- **The rate is exact in the conditional expectation.** Per white free pair-start:
  $$\mathbb E\big[\lvert\cos\pi\theta\rvert^{\mathbf 1[\text{bal}]}\big]\le1-2p'q'(1-\cos\pi\varepsilon)=:e^{-\lambda(\varepsilon)} .$$

| ε | $1-\cos\pi\varepsilon$ | $\lambda$ at $p'=p^*$ | $\delta_0=\lambda/(2\ln2)$ (bits/position, ideal count) |
|---|---|---|---|
| $e^{-29}$ | $3.2\times10^{-25}$ | $1.5\times10^{-25}$ | $1.1\times10^{-25}$ |
| 1/13 | 0.02906 | 0.01363 | 0.00983 |
| 1/8 | 0.07612 | 0.03609 | 0.02604 |
| 1/5 | 0.19098 | 0.09315 | 0.06720 |
| 0.21 | 0.20985 | 0.10283 | 0.07418 |
| 1/4 | 0.29289 | 0.14666 | 0.10579 |
| →1/2 | 1 | 0.62684 | **0.45217 = Parseval rate (Prop 3.4)** |

---

## 4. Removing κ_h and the Freedman factor

### 4.1 Change of measure. PROVED, except (U), which is SKETCH
- **Measurability.** Under $\mathbb P=\mathbb Q(\cdot\mid H,o)$:
  - the pair-sum sequence σ determines the pair starts $x_i$, their colours, and freeness ($v_{2i}>1$);
  - conditionally on σ and on the orders of the non-free pairs, the free balanced orders are i.i.d. fair (WH.4).
  So $\lvert\psi\rvert\le\mathbb E_{\mathbb P}f(\sigma)$, with $f=\prod_{i\ \text{free, white}}c_i^{\mathbf 1[\sigma_i=1]}$ and $c_i=\lvert\cos\pi\theta_i\rvert$.
- **Tilt-invariance.** $\mathbb Q_{p}(\cdot\mid o)$ does not depend on $p$. Take $p'=o/L'$ (on the ballot, $p'\ge p^*$, because $v_{L'}\ge0$). Then
  $$\mathbb E_{\mathbb P}f=\frac{\mathbb E_{\mathbb Q_{p'}}[f\,\mathbf 1_{H,o}]}{\mathbb Q_{p'}(H,o)},\qquad\mathbb Q_{p'}(H,o)\gg L'^{-3/2},$$
  since this is a positive-bridge probability at matched drift.
- **Supermartingale.** Under $\mathbb Q_{p'}$ the $\sigma_i$ are i.i.d., and colour and freeness are predictable. So
  $$M=\prod_{\text{free white}}\frac{c_i^{\mathbf 1[\sigma_i=1]}}{1-2p'q'(1-c_i)}$$
  has $\mathbb E M=1$. Hence $f\le M e^{-\lambda W_{\rm free}}$.
  - **No Freedman slack, and no $\kappa_h$.**
- **Lower bound on free white visits.** $W_{\rm free}\ge W_{\min}-U$, where $W_{\min}$ is the white pair-start count from DCB (§5), and $U=\#\{i:v_{2i}\in(0,1]\}$ counts the near-zero visits.
  - *(AUDIT 11-24: A4 §3, CORRECTABLE and harmless.)* $W_{\min}$ must be a lower bound on **every** path in $H$. Under DCB_κ it holds only off a set of $\mathbb P$-probability $e^{-c_*L'}$; add that probability as an extra term in the bound on $\lvert\psi\rvert$. Built into the statement in `DCB_KAPPA_2026_11_24.md`.
- **Hölder with exponent $r$:**
  $$\lvert\psi\rvert\le\mathrm{poly}(l)\,e^{-\lambda_rW_{\min}}\,\mathbb E_{\mathbb P}[e^{r'\lambda_rU}]^{1/r'},\qquad\lambda_r=-\tfrac1r\ln\big(1-2p'q'(1-\cos^r\pi\varepsilon)\big).$$
  - At $r=2$, $\lambda_2=-\frac12\ln(1-2p'q'\sin^2\pi\varepsilon)$. This is 6% below λ at ε = 0.21.
- **(U) SKETCH.** The bound needs $\mathbb E_{\mathbb P}e^{0.2U}=O(\mathrm{poly}\,l)$ for the ballot meander-bridge, i.e. a geometric tail for the near-zero occupation with rate > 0.2.
  - Return probability from height $x$ to $(0,1]$ is about $V(1)/V(x)$.
  - So I expect a rate of 0.2–0.4. That is not computed.
  - If the rate is smaller, take larger $r$. At $r=5$ the loss is 22% and the requirement drops to rate > 0.09.

**Answer to brief item 3 (κ_h).** κ_h as defined in WH.5 cannot be bounded below uniformly: in the last pairs of a bridge with fixed $o$, a balanced pair can be impossible. It does not need to be bounded. The change of measure puts the conditioning into a $\mathrm{poly}(l)$ prefactor and one exponential moment. **The rate keeps the unconditioned $2p'q'$.**

### 4.2 The $o_p$ dependence. SKETCH
- $p'=o_p/L'\ge p^*$, and $2p'q'$ decreases from 0.4657 as $o_p$ grows.
- **Weighted form.** If COLL-B.3's Jensen step is carried with weights $\mathbb P(o_p)$ (it says it is), the optimum tilt sits at $p'-p^*\approx0.02$. The cost is about 1–2% of λ.
- **Max form**, with a tail cut as in COLL-B.5. At $c\approx0.18$ one needs $p'\lesssim0.82$, where $2p'q'=0.30$. That loses about 35% of λ and gives $c\approx0.12$ instead of $0.14$.

---

## 5. The new trade-off: free black density

**Why §8.6's "grant DCB with $o(l)$ loss" does not survive at ε = O(1).**
- For a generic η, points are black with density $2\varepsilon$, mostly in triangles of size O(1).
- Each such black point has $K-\rho\ge\log_2(1/\varepsilon)$. So $\sum_i(K_i-\rho_i)$ grows linearly in $L'$, which is far above $h\le2.3m$.
- So **no uniform-in-R coverage bound of the form $\le\beta h+o(l)$ can hold at fixed ε** (~~PROVED, by this example~~). Coverage must include a per-triangle or density term.
  - *(AUDIT 11-24: A4 §4, CORRECTABLE.)* "Generic η has black density 2ε" is asserted, not proved, so the example does not yet prove the claim. **Fix:** average over odd η in the shell. For fixed $(a,j)$ the map $\eta\mapsto\eta w/2^K$ is equidistributed at scale $2^h$ (discrepancy via Theorem S partial quotients, $2^{c'l}\ll2^h$), so some η has at least $(2\varepsilon-o(1))$ of a fixed path's pair-starts black. That step supplies the missing example (mod ST); it is written here only at the level A4 gives it, so the tag is CORRECTABLE (fix given), not upgraded.
- This does not contradict SUBSPACE §8: its bounds are for bounded $R$, and the $R\varepsilon\log H$ term absorbs it.
- At $\varepsilon=e^{-29}$ the term is $\approx10^{-12}L'$, which is why §8.6 could ignore it.

**Two forms of DCB, and the δ each gives** (decay $\ge\frac{\lambda}{\ln2}W_{\min}$ bits):

| hypothesis | white pair-starts $W_{\min}$ | effective δ (bits/position) |
|---|---|---|
| **DCB$_R$** (WH.7 form). For every path, black pair-starts $\le\beta h/2+C_0R+o(l)$, where $R$ is the number of crossings. With T2 (ε < 1/13), $R\le W+1$ | $(L'-\beta h)/(2(1+C_0))$ | $\lambda/(2\ln2(1+C_0))$. At $C_0=1$ and ε → 1/13: **0.00491** |
| **DCB$_\kappa$** (structured + free). For every η, outside a $\mathbb P$-probability $e^{-cL'}$, black pair-starts $\le\beta h/2+\kappa(\varepsilon)L'/2+o(l)$, with $\kappa(\varepsilon)=2\varepsilon$ (the generic density). *(AUDIT 11-24: A1 L10, A3 §4 B.5, A4 §3 — precise statement, including uniformity over the $o_p$ LD window of width ~√(ml), in `DCB_KAPPA_2026_11_24.md`.)* | $((1-2\varepsilon)L'-\beta h)/2$ | $\delta_0(1-2\varepsilon)$, with the coverage term rescaled by $1/(1-2\varepsilon)$ |

Notes on these forms:
- DCB$_R$ with $C_0=1$ allows the adversarial pattern black, white, black, white on every path. That is very pessimistic.
- DCB$_\kappa$'s structured part is exactly the medium-triangle GAP. Its free part is a large-deviation statement for the black fraction along the meander, for fixed η: SUBSPACE §8.5 route (b). HYPOTHESIS.
- Under DCB$_\kappa$ T2 is not needed, so ε ranges over all of $(0,\frac12)$.

**Optimising ε under DCB$_\kappa$. PROVED (arithmetic, given the hypothesis).**
$$c(\varepsilon)=\frac{\delta_0(1-2\varepsilon)}{0.0979+\delta_0(1-2\varepsilon)+2.3\beta\,\delta_0} .$$

| ε | $\delta_0(1-2\varepsilon)$ | c (β = 1) | c (β = 0.6) |
|---|---|---|---|
| 1/13 | 0.00832 | 0.065 | 0.071 |
| 1/8 | 0.01953 | 0.110 | 0.130 |
| 0.18 | 0.03475 | 0.135 | 0.168 |
| 1/5 | 0.04032 | 0.138 | 0.175 |
| **0.21** | 0.04302 | **0.138** | 0.177 |
| 0.23 | 0.04819 | 0.137 | **0.179** |
| 1/4 | 0.05290 | 0.134 | 0.178 |
| 0.30 | 0.06151 | 0.124 | 0.166 |

- **Ceiling of threshold-white pair swaps under the free density.** $\max_\varepsilon\delta_0(\varepsilon)(1-2\varepsilon)\approx0.064$ bits per position, at $\varepsilon\approx0.33$.

**(AUDIT 11-24: A1 M1–M2, A2 item 2, A4 §4 — the table above uses budget 0.0979 and H = 2.3, which are superseded; arithmetic VERIFIED by A4 at those values.)** Recomputed with the same formula at the consistent values, **budget 0.1815, H = 2.547**, $c=\delta_0(1-2\varepsilon)/(0.1815+\delta_0(1-2\varepsilon)+2.547\beta\,\delta_0)$ (hand arithmetic, $\delta_0$ from §3):

| ε | $\delta_0$ | $\delta_0(1-2\varepsilon)$ | c (β = 1) | c (β = 0.6) |
|---|---|---|---|---|
| 0.18 | 0.05429 | 0.03475 | 0.098 | 0.116 |
| **0.21** | 0.07418 | 0.04302 | **0.104** | **0.127** |
| 0.23 | 0.08925 | 0.04820 | 0.105 | 0.132 |
| 0.25 | 0.10579 | 0.05290 | 0.105 | 0.134 |
| 0.27 | 0.12382 | 0.05696 | 0.103 | 0.133 |
| 0.30 | 0.15378 | 0.06151 | 0.097 | 0.129 |

So **c ≈ 0.10–0.13**, flat in ε over [0.21, 0.27]. All conditional on DCB_κ. (For comparison, A4 at budget 0.2065: c ≈ 0.099 (β = 1) / 0.125 (β = 0.6) with H = 2.622.)

---

## 6. Best constant

### 6.1 What is PROVED
- **No c > 0 is PROVED.** Every route still needs DCB, which needs the medium-triangle chain bound (SUBSPACE §8.4–8.5, GAP).
- **PROVED in this note:**
  - T1 (partition for ε < 1/2);
  - T2 (white exits for ε < 1/13);
  - the change of measure and supermartingale (κ_h and Freedman removed), modulo (U);
  - the conditional rate formulas of §5;
  - the ceilings of §7.

### 6.2 Best SKETCH

> **(AUDIT 11-24: A1 M1–M2 / §6 verdict, A2 item 2, A4 §4; ledger "Constant c".)** All values in the list below (kept for history) use budget 0.0979 and H = 2.3 and are **WRONG as consistent SKETCH values**. The consistent recomputation (ledger formula $c=\delta/(b+\delta(1+H\beta/(1-\kappa)))$, $\delta=\delta_0(1-\kappa)$, $\kappa=2\varepsilon$; $\delta\approx0.0430$ at ε = 0.21):
> - **budget $b=0.1815$, $H=2.547$: c ≈ 0.104 (β = 1), ≈ 0.127 (β = 0.6)** at ε = 0.21; re-optimising ε moves these by ≤ 0.007 (§5 table).
> - **Exponent** $1-r(1+c)\approx0.945$ (benchmark: Terras/Lagarias $1-r=0.950$).
> - **Route upper bound** $1/(1+H\beta)\approx0.28$ at β = 1.
> - Corrections still to apply on top (from the list below, scaled): (U) Hölder −2%, weighted $o_p$ −1–2%, max-form $o_p$ cut ≈ −13% (A1 M2); the $o_p$-window constant $c'$ is unquantified (A1 M3, GAP).
> - **All conditional on DCB_κ** (`DCB_KAPPA_2026_11_24.md`). No c > 0 is PROVED.
> - DCB$_R$ with $C_0=1$: c ≈ 0.022 at budget 0.2065 (A4 §4).

- ~~**Under DCB$_\kappa$ (β = 1), with ε ≈ 0.21: c ≈ 0.138 before the corrections.**~~ *(AUDIT 11-24: superseded, see box; old value kept for history.)*
  - With the $r=2$ Hölder loss for (U): **c ≈ 0.135**.
  - With weighted $o_p$: c ≈ 0.133.
  - With the max-form $o_p$ cut: c ≈ 0.12.
- **With β = 0.6** (the bd_arcs fit, not derived): **c ≈ 0.17–0.18**.
- **Under the deterministic DCB$_R$ with $C_0=1$** (T2, ε → 1/13): **c ≈ 0.043**.
- **Both are about $10^{23}$ times §8.6's $5.5\times10^{-25}\kappa_h$.**
- **Caps not binding:** COLL.2 ($0.451l$).

### 6.3 Averaging the sup over ξ. SKETCH, small gain
- **Shells $t\ge0$** (Prop 2.4) enter through an average of $\lvert\psi\rvert$ over $\approx2^t$ frequencies in a progression.
  - A counting lemma would say: $\#\{\eta:\text{excess coverage}\ge x\}\le\mathrm{poly}\cdot2^{t-x}$. That is the COLL.5 single-triangle count, now unconditional by Theorem S, plus a chain count, which is GAP.
  - Since $\lambda/\ln2\ll1$ bit per position, the average is dominated by $x=O(1)$. So these shells cost no βh.
  - This changes $H$ from 2.3 to 2: **c 0.138 → 0.149** (β = 1, ε = 0.21). *(AUDIT 11-24: A1 M1–M2 — at budget 0.1815 the change is from H = 2.547 to H = 2; values computed at 0.0979 are superseded.)*
- **Shell −1 is ~~a single η per ζ~~ two representatives per ζ ($\xi'$ and $\xi'-2^m$)** *(AUDIT 11-24: A4 §5 wording; ZU_DECAY_CHECK §2.2; still a sup problem)*, and **β = 1 there is genuine**. ×3 arcs ($\eta=3^k$) make the first $k\log_23$ positions inert by the identity in Prop 3.2. Rhin-type $\eta=3^{j}-2^{K}$ do the same through one non-exact triangle.
- **Replacing the sup by an ℓ² over prefix frequencies in COLL-B.3** turns the problem into a prefix collision bound for a $2m$-bit window from $L'$ random positions. COLL.3 shows that this ratio runs the wrong way (circular). Done crudely, it needs $2m\le0.904(l-m)$, i.e. $m\le0.30l$, plus that circular input.
- **So the sup over ξ at shell −1 is structural in this route. New ideas are needed here (§7).**

---

## 7. What blocks c ≈ 0.4

**General form.** With frequency height $Hm$, coverage exponent β, free density κ and effective rate δ:
$$c=\frac{\delta}{0.0979+\delta\,(1+H\beta/(1-\kappa))}\ <\ \frac1{1+H\beta/(1-\kappa)} .$$

> **(AUDIT 11-24: A1 M1–M2, A4 §4.)** Replace 0.0979 by the consistent budget **0.1815** and use $H=2.547$. Then: the δ-independent cap at β = 1 is $c<1/3.547=0.282$ (β = 0.6: $<0.396$). **c = 0.4** needs $\delta(0.6-0.4X)\ge0.4\cdot0.1815=0.0726$, $X=H\beta/(1-\kappa)$ (A4 did this at 0.2065: $\ge0.0826$). Hand values at 0.1815: $X=1.2$ → δ ≥ 0.605, above the 0.452 ceiling, **impossible** (the table's "0.33" is superseded); $X=1.0$ → 0.363; $X=0.5$ → 0.182; $X=0$ → 0.121. The table and items below were computed at 0.0979 and are kept for history. c ≈ 0.4 needs new ideas (smaller H, cancellation beyond threshold whiteness), as the ledger states.

**PROVED (arithmetic).**
1. **The δ-independent cap.** At $H=2.3$ and $\beta=1$, $c<0.303$ **for any δ**. At $H=2.3$ and $\beta=0.6$, $c<0.42$.
2. **The δ ceiling.** Every pair-swap method has $\delta\le0.452$, the Parseval rate. Threshold-white pair swaps with free density $2\varepsilon$ have $\delta\le0.064$.
3. **What c = 0.4 needs.** $\delta\,(0.6-0.4H\beta/(1-\kappa))\ge0.0392$:

| $H\beta/(1-\kappa)$ | δ needed for c = 0.4 |
|---|---|
| 2.3 (current, β = 1) | impossible |
| 1.38 (H = 2.3, β = 0.6) | 0.82, above the 0.452 ceiling: impossible |
| 1.2 (H = 2, β = 0.6) | 0.33 |
| 1.0 | 0.20 |
| 0.5 | 0.098 |
| 0 | 0.065 (≈ current threshold δ) |

4. **What c = 0.1–0.2 needs.**
   - c = 0.1 at $H\beta=2.3$ needs $\delta\ge0.0146$. That is met under DCB$_\kappa$ for every ε ∈ [0.12, 0.4].
   - c = 0.2 at $H\beta=2.3$ (with κ = 0) needs $\delta\ge0.058$. It is not met once the free density is counted: the best is 0.043 effective. It would need the averaged-gain improvement (item B below).

**Blocks, each named.** None of them is fixable by tuning constants.
- **(A) The frequency height and pointwise β.** $H=2.3$ comes from (B**)'s conductors up to $2^{2m}$ (COLL-B's joint character) and Prop 2.4's $t_0=0.295m$. β = 1 is real at shell −1 (×3 arcs). Getting $H\beta\lesssim1.2$ needs one of:
  - a COLL decomposition whose prefix character has conductor at most about $2^{m(1+\kappa)}$;
  - an exceptional-set treatment of the ×3-arc and Rhin-type frequencies inside COLL-B.3 that does not turn into the circular prefix ℓ². **New idea needed.**
- **(B) Threshold whiteness gives δ ≤ 0.064; the data show about 0.40 bits per position.**
  - Equidistributed θ at white points would give $\mathbb E\ln(1-0.4657(1-\lvert\cos\pi\theta\rvert))=-0.201$ per pair, i.e. δ ≈ 0.145. Getting there needs arithmetic beyond DCB: equidistribution of θ along the path, not just a coverage bound.
  - Getting near 0.4 needs cancellation from the pair-sum randomness itself, for example a multi-level (pairs of pairs) swap hierarchy or a transfer-operator bound. **New idea needed.**
  - A partial step is plausible: the three successor values $4\theta,(4\theta+t)/3,(4\theta+T)/9$ cannot all be barely white (§8 item 3). That is HYPOTHESIS, with a gain of up to about 2× in δ.
- **(C) The free density κ = 2ε** is the price of a large threshold. It is intrinsic to threshold counting, and is removed only by (B)'s averaged gain.
- **(D) The budget 0.0979 and the "1" ($L'=l-m$)** are intrinsic to CF_A/COLL-B and were not examined here. *(AUDIT 11-24: A1 M1, A2 item 2 — the budget consistent with what is proved is 0.1815, not 0.0979.)*

---

## 8. Next builds and the decision each forces
1. **Free-density large deviation (DCB$_\kappa$ free part).**
   - Prove: for every η, the meander's black fraction exceeds $2\varepsilon+\tau$ with probability at most $e^{-I(\tau)L'}$, given T1's triangle structure. The zero drift and the floor/roof geometry (WH.9) are the inputs.
   - **Decision forced:** whether the SKETCH constant is c ≈ 0.14 (DCB$_\kappa$) or c ≈ 0.04 (DCB$_R$, $C_0=1$). *(AUDIT 11-24: A1 M1–M2, A4 §4 — at the consistent budget: c ≈ 0.10–0.13 (DCB$_\kappa$) against ≈ 0.02 (DCB$_R$, A4 at 0.2065).)*
   - It is also route (b) of SUBSPACE §8.5 for the medium triangles. If it extends to sizes up to $\sigma l$, it would close the GAP probabilistically. That is the decision between "c > 0 PROVED mod ST" and "the chain arithmetic is needed".
2. **(U) occupation tail** for the ballot meander-bridge.
   - **Decision forced:** whether the change of measure costs 6% or 22% of λ. Neither changes c by more than 0.01.
3. **Two-step gain lemma.**
   - Using the path's randomness in $d$ over one pair step, show that a barely-white point cannot have all three successors barely white.
   - **Decision forced:** whether δ can move past the 0.064 ceiling of threshold counting toward 0.145, i.e. c from 0.14 toward 0.25 at $H\beta=2.3$.
4. **(A), new decomposition.** This is the only route to c ≈ 0.4.
   - **Decision forced:** whether the (B**) frequency height $2.3m$ is intrinsic to CF_A or to COLL-B's joint-character step.

---

## 9. Red team: my three weakest points

1. **T1 for ε < 1/2 replaces a separation-based lemma with a much simpler argument, so it deserves suspicion.**
   - The rectangle identity is exact, and each step uses only $\theta(b,k)\equiv\theta(b,k-1)-\theta(b+1,k)$ together with real boundary values of absolute value at most $\varepsilon<\frac12$.
   - Box truncation: a corner on $a=0$ or $j=o$ was checked only for T2's roof case, where $j_*=o$ allows no roof exit. *(AUDIT 11-24: A4 §1 attempts 1–2 — closed: a truncated cone is still a cone, and the truncated join stays in the box. T1 VERIFIED for every ε < 1/2; it gives no separation for ε > 1/6.)*
   - I did not recheck SUBSPACE's (F2) ("path positions in triangle 1 lie in $[a_1,a_2)$") under T1. In the configuration $a_1<a_2$, $j_1<j_2$ the path could in principle sit in Δ₁ at $a\ge a_2$ before entering Δ₂. I neither proved nor refuted this. It affects §8's chain bound, not the constants here. *(AUDIT 11-24: A4 §5 — resolved: (F2) and the ordering are indeed unjustified; SUBSPACE Thm R2 is repaired by a span fix in (E3) and then holds for every ε < 1/2. §8.4 gets the same fix, status SKETCH.)*
2. **DCB$_\kappa$ is a new hypothesis form, and $\kappa=2\varepsilon$ is the generic value, not a worst case over η.**
   - A special η could make the θ-field black with density above 2ε along the typical slope. That would be a periodic-like field, for example η near a ×3 arc but not on it.
   - Its excess would then have to be charged to βh. Nothing here shows that it is.
   - If DCB$_\kappa$ fails and only DCB$_R$ holds, the SKETCH constant is 0.043, not 0.14.
   - §8.6's own "β = 1, $o(l)$" form is inconsistent at fixed ε (§5), so it is not an available fallback.
3. **The constants imported unchanged.** These are 0.0979, $H=2.3$, $t_0=0.295m$, and COLL-B's claim that the $o_p$ mixture is Jensen-weighted. *(AUDIT 11-24: A1 M1–M2 — confirmed as the weak point: consistent values are 0.1815, $H=2.547$, $t_0=0.547m$; §6.2 recomputed. A3 §4 B.5 — the $o_p$ range is a large-deviation window of width ~√(ml), not the bulk.)*
   - All are SKETCH upstream (COLL-B.6, SUBSPACE §5.1). The last one decides between c ≈ 0.133 and c ≈ 0.12.
   - (U)'s tail rate is estimated, not computed.
   - The β = 0.6 column extrapolates a data fit (WH.9) that was not derived.

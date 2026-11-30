# Open problems

*Updated 2026-11-30. Only the status note and the second-route list below are new; P1–P7 are unchanged.*

**Status note (2026-11-29).** P1–P7 belong to the $H_S$ route. Since they were written, a second route (a port of Takagi's 2026 Z-number counting method; notes not yet in this repository) has given, on paper and with an ineffective $N_0$, a power saving past the Terras exponent: $\#\{n\le N:\sigma(n)=\infty\}\le C\,N^{0.9488094}$, and the same saving $\delta^*=1.146\cdot10^{-3}$ for $\#\{n\in[N,2N):\sigma(n)>(1+\eta)\log_2N\}$ when $\eta\ge1/26$ (every fixed $\eta>0$ gets some saving $\delta(\eta)\le r\eta$). It is checked so far only by internal AI red teams and hand checks; see [STATUS.md](STATUS.md) §0. So "no power saving past Terras is known" is no longer the situation. What P1 would still add is $T_c$ in its strong form: the independent-parity exponent $1-r(1+c)$, which the second route does not claim.

Open problems of the second route (to be written out as self-contained problems with the notes):
- **Effective $N_0$ with a useful $\delta$.** It is gated by two statements on the joint 2-adic / 3-adic closeness of $\{2,3\}$-numbers along a path:
  - **ME-S1, straddling form** (updated 2026-11-30). It reduces to an event-exclusion lemma on each band row (see [README.md](README.md), "The effective side, in one statement"). The size half and exact per-row size tests are proved uniformly in $k$; every tested row is excluded. **Open problem:** on rows where the band-edge partial quotient $A$ of $\theta$ is large, show the event is still impossible. A sufficient pair: (a) $A\le 9F'^2(N-n)^2/(1+\varepsilon)$, a polynomial-in-$k$ bound on one partial quotient of an explicit ratio of Padé values; (b) the band-edge convergent misses at least one prime in $[N-n,N+n]$. Both hold on all rows measured (3,614 and 1,062 rows); neither is proved.
  - **ME-S2, budget form.** Every operative path has enough good blocks, with the low-band excess paid from a fixed budget. Open, and ranked first.
- Smaller items: an explicit $k_0$ for the Padé route to minimal ME-S1 (explicit under an effective $abc$ conjecture), and a recomputation of the effective theorem under the block-Hölder improvement.

Each problem below can be read without the rest of the repository. It has a statement, its context, what is known, and what would count as a solution. Notation follows `docs/notes/` and is restated where it is needed. To claim a problem, open an issue (see [CONTRIBUTING.md](CONTRIBUTING.md)).

**Common notation.**
- $T$ is the Collatz shortcut map, and $\sigma(n)=\min\{t\ge1:T^t(n)<n\}$.
- $p^*=\log_32=0.630930$ and $q^*=1-p^*$.
- $r=1-H_2(p^*)=0.050045$.
- $l$ is the window exponent, $m$ the tail length, and $L'=l-m$ the prefix length.
- "mod ST" means "given the $p$-adic Subspace Theorem", which makes the constants ineffective.

| # | problem | kind | effect if solved |
|---|---|---|---|
| P1 | $H_S$, the medium-triangle chain bound | research (the open hypothesis) | $T_c$ for an explicit $c>0$, mod ST |
| P2 | effective equidistribution of short ×3-orbits mod $2^N$ | research | part (ii) of DCB$_\kappa$; $c$ from 0.03 toward 0.10 |
| P3 | Ellison's bound (or a weaker sufficient form) in Lean | formalisation | the sharp constant $3\cdot2^r$ in Lean; closes the CF$_A$ → CF$_{A'}$ seam |
| P4 | tighten $c$; what blocks $c\approx0.4$ | research / bookkeeping | a better exponent |
| P5 | the cross-class inequality A2-loc.4 | research | (B**) rate 0.1815 → 0.0729 |
| P6 | Prop M, Theorem S, ballot Lemma 1.3 in Lean | formalisation | moves three PROVED-PAPER nodes to PROVED-LEAN |
| P7 | the COLL ⇒ CF$_A$ Plancherel step in Lean | formalisation | first Lean link of the pen chain |

---

## P1. $H_S$: the medium-triangle chain bound

**Setting.**
- Fix the target constant $c_T>0$, the (B**) rate $b=0.1815$, a colour threshold $\varepsilon\in(0,\tfrac15)$, and a size cut $S\ge0$.
- For large $l$, take $m\in\{\lfloor c_Tl\rfloor,\ \lfloor c_T(l-1)\rfloor-1\}$, $L'=l-m$ and $P=\lfloor L'/2\rfloor$.
- **Paths.** $u\in\{0,1\}^{L'}$. Write $o_a(u)$ for the number of ones among the first $a$ bits, and $v_a=o_a\log_23-a$.
  - The ballot event is $H(u)$: $v_a\ge0$ for all $a\le L'$.
  - For $o_p\in[p^*L',\ p^*L'+0.44\sqrt{mL'}]$, let $\mathbb P$ be the uniform-in-weight law $\mathbb Q_{p'}(\cdot\mid H,\ o(u)=o_p)$. It does not depend on $p'$.
- **Field.**
  - The conductor exponent is $\mathfrak c\in(m,2m]$, and $N=L'+\mathfrak c$.
  - η is odd with $|\eta|\le2^{\mathfrak c+t_0}$, where $t_0=\lceil bm/0.332\rceil+\lceil C_t\log_2l\rceil$.
  - On the box $[0,L')\times[1,o_p]$ put $\theta(a,j)=\big(\eta\,2^a3^{-j}\bmod2^N\big)_{\rm centred}/2^N\in[-\tfrac12,\tfrac12)$.
  - A point is **black** if $|\theta|\le\varepsilon$.
- **Cones.** For black $y=(a,j)$, the cone $C(y)=\{(a',j')\in\text{box}:a'\ge a,\ j'\le j,\ 2^{a'-a}3^{j-j'}|\theta(y)|\le\varepsilon\}$.
  - On $C(y)$, θ is the exact real multiple (WH_CONSTANTS T1).
  - Black points partition into maximal cones.
  - $\mathrm{InBig}_S(x)$ means $x$ lies in a cone of in-box size $>S$, where size $=\ln(\varepsilon/|\theta_{\rm corner}|)$, measured inside the box.
- **Pair-starts.** $x_i=(2i,\ o_{2i}(u)+1)$ for $i<P$.
  - $B_{\rm out}=\#\{i<P: o_{2i}(u)+1>o_p\}$.

**Statement ($H_S(\varepsilon,S,\beta,\kappa_{\rm med},I)$).** There are a function $f(l)=o(l)$ (one function, uniform in all other parameters), a threshold $l_1$, and a rate $I>b\,c_T\ln2/(1-c_T)$, such that for all $l\ge l_1$ and all $m,o_p,\mathfrak c,\eta$ as above:
$$\mathbb P\Big(\#\{i<P:\mathrm{InBig}_S(x_i)\}+B_{\rm out}\ >\ \tfrac12\big(\beta\log_2|\eta|+\kappa_{\rm med}L'\big)+f(l)\Big)\ \le\ e^{-IL'} .$$
The useful parameters are $\beta=1$, $\kappa_{\rm med}$ as small as possible (at most $2\varepsilon$), and $S=1.39$ (the smallest useful cut, where triangles touch at most one pair-start per visit). The frozen form is in `docs/notes/DCB_KAPPA_2026_11_24.md`, §Frozen statement, with ten resolved ambiguities.

**The arithmetic core: the ladder system.** The known obstruction is a *staircase*: $R\approx l^{0.4}$ triangles of size $s\approx l^{0.6}$, with corners on one slope-$p^*$ ladder. Such a staircase exists for η iff, for $k=1..R$,
$$r_k:=\eta\,3^{-j_k}\bmod2^{K_k}\ (\text{centred}),\qquad |r_k|\le\varepsilon e^{-s}2^{K_k},\qquad K_k=N-a_k,$$
with $j_k\log_23=a_k+s/\ln2$ and $a_{k+1}=a_k+s/\ln2+2$. Equivalently, there are $R$ simultaneous non-exact 2-adic near-coincidences $\eta\equiv3^{j_k}r_k\pmod{2^{K_k}}$ in a single ×2×3 orbit (LARGE_EPS §3.1).

**A dimension-uniform Subspace bound would suffice.**
- Put $X=(\eta,u_1,\dots,u_R)/\gcd$ with $u_k=3^{j_k}r_k$.
- The forms are: the coordinates at ∞ and at 3; $X_0$ and $X_k-X_0$ at 2.
- They give a product $\le|\eta\prod r_k|\,2^{-\sum K_k}$.
- For fixed $R$, the Subspace Theorem confines $X$ to finitely many hyperplanes, and a recursion handles them (SUBSPACE §8).
- What is missing is control **uniform in $R$** up to $R\approx l^{1/2}$: the number and height of the exceptional subspaces grow with the dimension, and the losses accumulate.

**What is known.**
- One triangle: coverage $\le h+O(\varepsilon_S\log H)$ (Theorem S; PROVED mod ST).
- Two triangles: Theorem R2 (PROVED mod ST after the span fix, all ε < 1/2).
- Bounded $R$: structure PROVED mod ST, bookkeeping SKETCH (SUBSPACE §8.4).
- **Probability alone cannot prove $H_S$.** The staircase and the "carpet" (a plane-filling family of triangles) are consistent with every proved local and bounded-$R$ constraint (LARGE_EPS §1.5–1.6, §2.1). Any proof must use arithmetic of η beyond Theorem S, R2 and bounded $R$.
- **Heuristic.** Counting η that realise a staircase gives $\#\{\eta\}\lesssim2^{h-(1-o(1))L'}\ll1$ (independence assumed; SKETCH). No η realising one is known.
  - The exact family $\eta=3^Jr$ gives one cone.
  - Rhin-type $\eta=3^j-2^K$ gives one triangle.
- The route (d) information inequality breaks at digit independence (SUBSPACE §10).
- An unaudited, unpublished attempt applies 3-D Subspace to consecutive ladder pairs. It gets a lossless gluing identity and reduces the chain bound to a no-cancellation inequality for small η. Ask before duplicating it.

**What counts as a solution.**
- (a) A proof of $H_S$ for some admissible $(\varepsilon,S,\beta,\kappa_{\rm med},I)$, mod ST, with $c>0$ from the formula in P4.
- (b) A proof of the chain bound on the ladder system, uniform in $R\le l^{1/2}$, which is the case that blocks.
- (c) A construction of η violating $H_S$. That would be a result about this route: the hypothesis would need restating.
- Partial results that count: the exceptional-set form (P2, and ROUTE_F §2.2); $H_S$ restricted to $|\eta|\le2^{1.78m}$ (ROUTE_F §4.2).

---

## P2. Effective equidistribution of short ×3-orbits mod $2^N$

**Statement (entry form, one dimension).** For odd η with $|\eta|\le2^h$, depth $K\le2m$ and a run of $L\asymp N$ consecutive exponents $j\in[J_0,J_0+L)$, bound
$$\#\{j:\ \|\eta\,3^{-j}/2^K\|\le\varepsilon\}\ \le\ (2\varepsilon+\tau)L+o(L)$$
for every $\tau>0$ and all η **outside an exceptional set** whose size is $2^{o(N)}$ per dyadic shell of $|\eta|$.

**Statement (goal form, two dimensions).** The same for the ×2×3 field $\theta(a,j)=\{2^a3^{o-j}x\}$ sampled along a ballot path, as in P1: the black fraction along the path exceeds $2\varepsilon+\tau$ with probability at most $e^{-I(\tau)L'}$. This is part (ii) of DCB$_\kappa$ (DCB_KAPPA §2). The denominators are powers of 2.

**Context.** Granting P1 at $\kappa_{\rm med}=2\varepsilon$ is what moves $c$ from $\approx0.03$ to $\approx0.10$. The "for every η" form is **false**: the exact family $\eta=3^Jr$, and the analogue $1/(2^n-1)$, violate it. So an exceptional set is necessary.

**What is known** (LIT_X2X3, LIT_LATTICE3).
- **Bourgain–Lindenstrauss–Michel–Venkatesh** (ETDS 2009), rational case: needs $(ab,Q)=1$. That excludes $Q=2^N$.
- **Gayfulin–Moshchevitin** (arXiv 2301.08212), Thm 1: accepts $2^N$, but gives density only (an orbit point in every interval of length $(\log\log\log Q)^{-1/8+\epsilon}$). That is the wrong direction.
- **Vandehey** (arXiv 1606.07911): covers $m=2^K$, $b=3$, but saves only for orbit lengths $L\ge2^{K(1+o(1))/\log_2K}$. We have $L=O(K)$.
- Complete-orbit equidistribution works only to depth $K\le\log_2L+2$.
- **Structural reason.** In $\mathbb Z_2$, ×3 is an isometry: an odometer with zero entropy. Rigidity theorems draw on positive entropy, or on a denominator coprime to $ab$.
- The literature supports **metric / exceptional-set** statements. That fits ROUTE_F's large-values lemma (PROVED mod ST): $\#\{|\eta|\le2^h:|\psi_N(\eta)|\ge\beta\}\le\mathrm{poly}(l)\beta^{-2}(2^h+A'3^{o_p})/\binom{L'}{o_p}$.

**What counts as a solution.**
- (a) Either form above, with an exceptional set small enough for ROUTE_F §3 to absorb.
- (b) A proof that no statement of this shape can hold at $L\asymp K$. That would redirect P1 to the pure sup problem ("shell −1").
- (c) A literature pointer that settles either (a) or (b).

---

## P3. Ellison's bound in Lean (or the weaker form actually needed)

**Statement.** Ellison (1971): $|2^x-3^y|>2^xe^{-x/10}$ for $x\ge12$, $x\notin\{13,14,16,19,27\}$, and all $y$. A Lean target:
```lean
theorem ellison {x y : ℕ} (hx : 28 ≤ x) :
    (2:ℝ) ^ x * Real.exp (-(x:ℝ) / 10) < |(2:ℝ) ^ x - (3:ℝ) ^ y|
```
- Source: W. J. Ellison, *On a theorem of S. Sivasankaranarayana Pillai*, Sém. Théorie des Nombres de Bordeaux 1970–71, Numdam STNB_1970-1971____A10_0.
- The statement has been read only in Waldschmidt, arXiv 0908.4031 §2.2.2.

**Why it matters.**
- `Spine.lean` proves $T_c$ from CF$_{A'}[c]$ with every $C>3\cdot2^r$. It works over $A'_L\supseteq A_L$, and every bound carries the window factor $(1-2L/2^L)^{-\lambda^*}>1$.
- With Gap$_{L,k}$ available for all large $L$ and $k\le2L$:
  - `lemma_1_4_set` gives the count over $A_L$ with factor exactly 1, hence the sharp $<3\cdot2^rN^{1-r(1+c)}$;
  - $A'_L=A_L$ holds for every $L\ge19$, so the pen chain's CF$_A[c]$ feeds the Lean spine directly.

  This closes the one cited seam on the proved side.

**A weaker sufficient form.** This is our own elementary reduction; check it.
- Gap$_{L,k}$ with $k\le2L$ asks $1-3^o/2^t>t/2^{L+1}$ for $1\le t\le k$ and $3^o<2^t$.
- Since $2^{L+1}\ge2^{t/2+1}$, it suffices that $|2^t-3^o|>t\,2^{t/2-1}$ for all $t\ge t_0$, with $t<t_0$ certified by `gapLoop` (which already reaches 2592).
- Any **explicit irrationality measure** for $\log3/\log2$ gives this for large $t$. An example is Rhin's (exponent ≈ 13.3, [V-sec] in LIT_LATTICE3): it gives $1-3^o/2^t\gg t^{-(\mu-1)}$.
- So a full Baker-type theory is not required. The crossover point $t_0$ must be computed, to see whether a kernel certificate can reach it.

**Routes.**
- (a) An explicit Padé-approximation irrationality measure for $\log3/\log2$, plus a finite certificate.
- (b) A two-logarithm linear-forms bound (Laurent; Baker–Wüstholz; Matveev). This is a large formalisation.

**What counts as a solution.** A merged Lean proof, with no axioms beyond the standard three, of either Ellison's form for $x\ge28$ or the weaker sufficient form. Then derive `Gap L k` for all $L\ge L_0$, $k\le2L$, and restate `cor_9_3b_bakerfree` with $C=3\cdot2^r$ over CF$_A[c]$.

---

## P4. Tighten $c$; what blocks $c\approx0.4$

**Statement.** In this route the constant is
$$c=\frac{\delta}{b+\delta\big(1+H\beta/(1-\kappa)\big)},\qquad c<\frac1{1+H\beta/(1-\kappa)}.$$
- $b=0.1815$ is the (B**) rate (P5 would make it 0.0729).
- $H=2+b/0.332=2.547$ is the frequency height.
- β is the coverage exponent: 1 pointwise; 0.6 is a data fit.
- κ is the free black density, $\approx2\varepsilon$.
- δ is the effective decay rate per position. Under DCB$_\kappa$, $\delta=\delta_0(\varepsilon)(1-2\varepsilon)$.

Improve any term **with proof**, and update the ledger.

**What is known** (WH_CONSTANTS §6–8, LARGE_EPS §4).
- The cap at β = 1 is $c<0.282$ for every δ.
- Threshold-white pair swaps give $\delta\le0.064$. The data suggest about 0.40 bits per position.
- Every pair-swap method has $\delta\le0.452$, the Parseval rate.
- **$c=0.4$ needs both of the following:**
  - (A) $H\beta/(1-\kappa)\lesssim1$: a COLL decomposition whose prefix character has conductor $\le2^{m(1+\kappa)}$, or an exceptional-set treatment of ×3-arc and Rhin-type frequencies;
  - (B) $\delta\gtrsim0.36$: cancellation from the pair-sum randomness beyond threshold whiteness (pairs-of-pairs swaps, or a transfer-operator bound).

**Smaller well-posed pieces.**
1. **(U), the near-zero occupation moment** of the ballot meander-bridge (WH_CONSTANTS §4.1). It is SKETCH today. It decides whether the change of measure costs 6% or 22% of λ.
2. **Two-step gain lemma.** A barely-white point cannot have all three successors $4\theta$, $(4\theta+t)/3$, $(4\theta+T)/9$ barely white. This would give up to about 2× in δ.
3. **Height cut from route (f).** Prove ROUTE_F §4.2's $h^*\approx1.78m$ in the max-form $o_p$ window. Today it holds for bulk $o_p$ only, and is SKETCH. It gives $c\approx0.114$.
4. **First-order losses in Prop M's $g_S$**: −1% to −3% (LARGE_EPS §4.2).

**What counts as a solution.** A proved improvement of one term, with the recomputed $c$, or a proof that a named block is intrinsic (a statement about the method).

---

## P5. The cross-class inequality A2-loc.4

**Statement.** Fix $o_p$, a suffix odd count $k$, and $o=o_p+k$. Let $w(s)$ be the suffix weights ($s\in\{0,1\}^m$, $o_s=k$), and let $g_k(s)$ be the top-bit image of A2_DENSITY §1.
- Split the law of $g_k$ as $\nu=\sum_c\nu_c$, where $\nu_c$ is carried by suffixes with $C_s\equiv c\pmod{3^K}$ ($C_s$ is the Terras correction term).
- Prove that, for $K\approx0.767m$,
$$\sum_{c\ne c'\bmod3^K}\langle\nu_c,\nu_{c'}\rangle\ \le\ 2^{o(m)}\sum_sw(s)^2 .$$

**Context.** (A) is proved mod ST through a 3-adic sieve that pays Minkowski across classes. That leaves an excess of $2^{0.2172m}$ over the collision floor, and sets the (B**) rate at $b=0.1815$. The inequality above removes the excess and gives $b=0.0729$. The frequency height falls from $H=2.547$ to $\approx2.22$, and $c$ improves (P4).

**What is known.**
- This is a joint 2-adic (top bits) / 3-adic (tail residue) decorrelation.
- Through Fourier mod $3^K$ it needs pair-character decay of about $2^{-0.69m}$ on average: exponential, not $n^{-A}$.
- Tao's Prop 1.14 / 1.17 do not supply it:
  - they give only polynomial gains;
  - the partner suffix is forced by a 2-adic shift, so the gaps are not independent;
  - the law is $\mathbb Q^2\cdot3^k$-tilted, with odd fraction ≈ 0.90.

**What counts as a solution.** A proof (mod ST is fine) of the inequality at any $2^{\gamma m}$ loss with $\gamma<0.2172$, with the new rate $(e_A+0.0500)/2$ worked out. A proof that the inequality fails would also count.

---

## P6. Formalise Prop M, Theorem S, and ballot Lemma 1.3

Three PROVED-PAPER nodes become PROVED-LEAN.

**(a) Prop M** (`docs/notes/DCB_KAPPA_2026_11_24.md` §Frozen statement F; proof in LARGE_EPS §2.2–2.3).
- Hypotheses:
  - $0<\varepsilon<\tfrac15$, $S\ge0$, $A_S=\lfloor S/(2\ln2)\rfloor+1$;
  - a box $[0,L')\times[1,J]$, an odd η, and $p'\in(0,1)$;
  - $c_{\rm ex}=(1-p')^2$ and $\psi(\theta)=-\ln(1-c_{\rm ex}(1-e^{-\theta}))$;
  - $\mu>0$ and $\alpha\in[0,1]$ with $\mu(1-\alpha)A_S\le\psi(\mu\alpha)$;
  - any $b_S\ge0$.
- Conclusion:
$$\sum_u\mathbb Q_{p'}(u)\,\mathbf 1[B_{>S}(u)+B_{\rm out}(u)\le b_S]\,e^{-\mu W(u)}\le\exp\big(-\mu(1-\alpha)(\lfloor L'/2\rfloor-b_S-2A_S)\big).$$
- The proof is Lemma E (a case analysis on exits) plus an exponential supermartingale plus Ville.
- **Suggestion:** everything is a finite sum over $\{0,1\}^{L'}$. Proving the supermartingale step by induction on $L'$ avoids measure-theoretic martingales.

**(b) Theorem S** (SUBSPACE §3). State the needed case of the Subspace Theorem (Ridout's form, Bilu Thm 2.3) as a hypothesis `def RidoutStatement : Prop`, with a docstring citing the source. Then prove Theorem S from it:
- for every $\varepsilon>0$ there is $K_0$ such that for all $o,K$ and $(x,y)\in\Lambda(3^o,K)$ with $x,y\ne0$ and $x\ne3^oy$,
$$|xy|\ge2^{K-K_0}H^{-\varepsilon},\qquad H=\max(3^o|y|,|x|).$$
- The proof is a gcd reduction plus the Subspace step.

**(c) CFA_HEAD Lemma 1.3.**
- Statement: $Q_N\le4.1446\,N^{-1/2}+0.585\,N^{-1}$, where $Q_N$ is the probability that the zero-drift tilted walk is a strict ladder epoch at $N$.
- Proof: reversal, ladder heights, Wald, Doob's $L^2$ maximal inequality. Mathlib has martingale and Doob-type maximal inequalities; check which form fits.
- Then derive CFA_HEAD Thm 1 / Cor 1.3, so that CF$_A$ holds for $k\le l+9.99\log_2l-47$.

**What counts as a solution.** A merged PR that satisfies [CONTRIBUTING.md](CONTRIBUTING.md): frozen statements first, no axioms, `#print axioms`, mutant audit.

---

## P7. The COLL ⇒ CF$_A$ Plancherel step in Lean

**Statement** (CFA_HEAD §8.1). Let ν be a probability on $\mathbb Z/2^m$, $h:\mathbb Z/2^m\to\mathbb R$, and $\mu=2^{-m}\sum_yh(y)$. Then
$$\Big|\sum_y(\nu(y)-2^{-m})(h(y)-\mu)\Big|\le\sqrt{\varepsilon_{\rm coll}\,\mathrm{Var}(h)},\qquad\varepsilon_{\rm coll}=2^m\sum_y\nu(y)^2-1=\sum_{\xi\ne0}|\hat\nu(\xi)|^2 .$$
- Add Lemma V: for $h_m=2^{\lambda^*\min_{1\le s\le m}V_s}$ under the uniform measure, $\mathrm{Var}(h_m)\le\mathbb Eh_m^2\le(3/2)^{\lambda^*}\rho^m$.
- Also add the definition `COLL l m : Prop`.

**Context.**
- `Parseval.lean` in the source project already proves $\sum_\xi\|\mathrm{dft}\,\Phi(\xi)\|^2=N\sum_r\|\Phi(r)\|^2$ for `ZMod N`. Its declarations sit in namespace `ZMod`; move them into the project namespace to avoid future Mathlib clashes.
- The full link CF$_A(l,l+m)$ ⇐ COLL also needs CFA_HEAD Thm 2, the exact factorisation $\mathrm{CF}_A(l,l+m)\iff\mathbb E_\nu h_m\le\rho^m/Q_l$. That can be a separate step.

**What counts as a solution.** The inequality, Lemma V, and a `COLL` definition, all in Lean. The full statement `CFA l (l+m) ← COLL l m` is a stretch goal.

# Audit A2: the reduction layer (2026-11-24)

**Scope.** REDUCTION_LD §1–§5 and §9, plus CFA_HEAD Thm 1, Lemma 2.1, Thms 2–3, §3.1–3.2 and §8. For the (B**) rates I also read ZU_DECAY §COLL-B and A2_DENSITY §5 and §A2-loc.
**Method.** Every step was re-derived by hand. No processes, no builds. Constants were recomputed by hand: λ* = 0.488078, ρ = 0.965907, r = 0.050045, p* = 0.630930, γ = 0.261860, p*²+q*² = 0.534285 = 2^−0.90435, (3p*²+q*²)/2 = 2^−0.58810.

**Verdicts.** V = VERIFIED, C = CORRECTABLE, G = GAP, W = WRONG.

---

## 1. REDUCTION §1: survival criterion

| claim | verdict | note |
|---|---|---|
| L1.1, affine form $T^t=x_t(n+S_t)$ | V | Checked n = 3, t = 1, 2. |
| L1.2, $x_t>1$ is sufficient, not necessary; $A_k\subseteq\{\sigma>k\}$ | V | |
| L1.3, $\sigma>k$, $k\le n/2$ ⇒ $x_t\ge1-t/n$ | V | Induction is sound, including the odd last step ($x_t\ge3/4$, so its term is ≤ 2/3). |
| L1.4, Gap ⇒ {σ>k} = A_k | V | $S_s<(s-1)/2$, and Gap gives $1-x_s>s/(2n)>S_s/n\ge S_s/(n+S_s)$. |
| CF of log₂3 and its convergents 1/1 … 24727/15601 | V | Recomputed from [1;1,1,2,2,3,1,5,2,23]. |
| δ₀ = 485 − 306·log₂3 = 0.00147478; ε₁ = 665·log₂3 − 1054 = 6.298e-5 | V | |
| Gap holds for l ≥ 18, k ≤ 1538, with binding pair (1455, 918) | **V (hand proof)** | See the argument after this table. |
| Gap holds for l ≥ 20, k ≤ 2592; 2592 is the largest such k | **V (hand proof)** | See the argument after this table. |
| Prop 1.5(i): count ≤ Σ_{A_l} min x_t^λ | V | See (a) below. |
| Prop 1.5(ii): Baker-free form over $A'_l$ | V | |
| "$A'_l=A_l$ for 19 ≤ l ≤ 1538" | C (understated) | $\mathrm{Gap}_{l-1,l}$ follows from $\mathrm{Gap}_{20,2592}$ whenever 21 ≤ l ≤ 2592. So the range is 19 ≤ l ≤ 2592. |

**Hand proof of the two Gap ranges.**
- The vectors (485, 306) and (1054, 665) form a basis of ℤ², since their determinant is 1. Write any pair as $(t,o)=j(485,306)+i(1054,665)$. Then $t-o\log_23=j\delta_0-i\varepsilon_1$.
- **Range k ≤ 1538.** For $t\le1538$ with $t-o\log_23>0$, one needs $i\le0$, because $i\ge1$ forces $t\ge1539$. So $t\le485j$ and the excess is at least $j\delta_0$.
  - The worst case is $i=0$, $t=1455$, where lhs = $1-2^{-3\delta_0}=0.003062$.
  - At l = 18 the rhs is $1455/2^{19}=0.002775$, so the ratio is 1.10. At l = 19 it is 2.21; at l = 17 it is 0.55, which fails.
  - For $j\ge4$ the lhs is ≥ 0.0041 against rhs ≤ 0.0029.
- **Range k ≤ 2592.** Here $i=1$ enters.
  - (1539, 971) has excess $\delta_0-\varepsilon_1=0.0014118$, and its ratio at l = 20 is 1.33.
  - (2593, 1636), i.e. $j=1$, $i=2$, has excess 0.001349, lhs 0.000935 and rhs 0.001236. It fails.
  - So 2592 is exact, and it matches Terras's 2593.

**(a) Direction of the survival criterion. V.**
- The bound uses only survivor ⇒ $x_t>1$ for all $t\le k$. Under $\mathrm{Gap}_{l,k}$ that is exactly Lemma 1.4 (⇒).
- So each survivor lies in $A_k\subseteq A_l$ and has weight $>1$. All other weights are ≥ 0.
- Without Gap, Prop 1.5(ii) pays $(1-k2^{-l})^{-\lambda}$ and uses $A'_l$. That is also correct.
- The brief's "necessary" wording is correctly flagged as inverted in the file.

## 2. REDUCTION §2–§5

| claim | verdict | note |
|---|---|---|
| $3^{\lambda^*}=\ln2/\ln1.5$, λ* = 0.48808, ρ = 0.96591 | V | |
| r = −log₂ρ = D(p*‖½) = 1 − H₂(log₃2) = 0.050045 | V | H₂(p*) = 0.949955, recomputed. |
| L4.1: tilt, zero drift, change of measure $\mathbb P(E)=\rho^k\mathbb E_{\mathbb Q}[2^{-\lambda V_k};E]$ | V | |
| L4.2: $2^{-1.73}k^{-3/2}2^{-rk}\le S_k\le2^{-rk}$ | V | Cycle lemma, binomial bound, and D′(0.7) = 1.222 all check. |
| L4.3(a): $M_{\rm iid}\le2^l\rho^k\mathbb Q(H_l)\le2^{l-rk}$ | V | Uses $\min\le V_k$ and the change of measure. |
| L4.3(b) and δ(0.77) = 0.0156 | V | δ = 0.015655. |
| Cor 4.4, Thm 5.1 (conditional on LD) | V | The exponent arithmetic in step 2 checks. |

## 3. REDUCTION §9

| claim | verdict | note |
|---|---|---|
| $l-rk_l\in[-r,0)$ | V | The interval is in fact open, since r is irrational. |
| Thm 9.3(i): k₁₂₉ = 2578, k₁₃₀ = 2598, k₇₆ = 1519 | V | |
| Thm 9.3(iii): threshold 0.0686 and $k'_{12}=241$ | V | $1-2^{-r/\lambda^*}=0.068603$, and 241/4096 = 0.0588. |
| Thm 9.3(iv): Ellison $e^{-t/10}=2^{-0.1443t}$ | V (cited) | The case t < 28 is covered by Lemma 1.4(a); this should be said explicitly. |
| §9.4 ordering LD(0) ⇒ CF_A ⇒ LD(θ>0); $M_{\rm iid}\ge M(k)$ | V | |
| §9.5(a): $R_W+R_{\rm low}=2^{l+1}\rho^{l+1}$ at k = l + 1 | V | The pairing r ↔ 2^l + r flips $e_l$, and $(3/2)^\lambda+(1/2)^\lambda=2\rho$. |
| §9.5(b): bias form, γ = 2p* − 1, and CF_W ⟺ $\beta_W\le0$ | V | Check value: −0.1811 at l = 5. |
| §9.5(d): CF_A(l, l+1) margin ≥ $-\log_2(2p^{*2})=0.3289$ bits for all l | **V** | |
| CF_A ⇒ σ ≤ ⌊l/r⌋ + O(1) | V | This is an implication only. |

## 4. CFA_HEAD

| claim | verdict | note |
|---|---|---|
| L1.1: $\sum_{A_l}x_l^\lambda=2^l\rho^lQ_l$ | **V** | $2^{\lambda v_l(u)}=(2\rho)^l\mathbb Q(u)$, plus the Terras bijection. |
| Thm 1: the 3/2 factor, $\lambda\log_2\tfrac32=0.285507$, and the condition $r(k-l)\le\log_2(1/Q_l)-0.2855$ | **V** | |
| Q₅ = 0.2754 | V | By hand: $Q_5=p^{*4}(1+2q^*)=0.27542$. |
| m₀ table (L = 5, 20, 20000 → 31, 48, 148) | V | Spot-checked. |
| L1.3: $Q_N\le4.1446N^{-1/2}+0.585N^{-1}$ | **V** | σ² = log₂3 − 1 exactly. Wald's identity applies because the (epoch, height) ladder pairs are i.i.d. The term $1/p^*-1=\log_23-1$ comes from the −1 in $\mathbb E[R_N+1]$. |
| Cor 1.3: $m_0\ge\lfloor9.991\log_2l-46.7\rfloor$, and the sharp constant +5.95 | V | |
| L2.1: $T^l(n_u)\equiv3^o(2+Z_u)\bmod2^m$ and $T^l(r_u+2^lq)=3^o(1+q+(z_u\gg l))$ | **V** | $C_u=3^oz_u$; $r_u=2^l-(z_u\bmod2^l)$ because $v_2(z_u)=a_1<l$. |
| Thm 2: factorisation | V | |
| Thm 3: full-period identity $=M_{\rm iid}(l,l+m)=2^l\rho^lQ_l\mu_m$, with $\mu_m\le\rho^m$ | **V** | |
| Fair-share equivalence: CF_A(l, l+m) ⟺ $\mathbb E_\nu h_m\le\rho^m/Q_l$ | V | |
| §3.1: "EQ(l, m; 1/Q_l) ⇒ CF_A(l, k) for **all** k ≤ l + m, since $h$ is monotone" | **C** | Monotonicity runs the wrong way: $h_{k-l}\ge h_m$. Fix: assume EQ(l, m′; 1/Q_l) for every m′ ≤ m. |
| §3.2: sup-decay ε_l ⇒ CF_A for $m\le(\log_2(1/\varepsilon_l)+\tfrac12\log_2l-O(1))/(\tfrac12+r)$, giving 1.82δl, and "A ≳ 5" | V, then C | Correct as written. It sharpens with the variance bound V-bound in §5 below: $\lVert h_m\rVert_2\le1.105\rho^{m/2}$, so the denominator becomes $\tfrac12+\tfrac r2$ and 1.82 becomes **1.905**. |
| §3.3: $m_{\rm pw}=13.277\,l$ | V | $1-r-\lambda\log_2\tfrac32=0.66445=-\log_2p^*$. |

## 5. CFA §8: the ℓ² route

| claim | verdict | note |
|---|---|---|
| 8.1: $\lvert\mathrm{dev}\rvert\le\sqrt{\varepsilon_{\rm coll}\mathrm{Var}(h_m)}$ and $\varepsilon_{\rm coll}=\sum_{\xi\ne0}\lvert\chi\rvert^2=2^m\sum\nu^2-1$ | **V** | Cauchy–Schwarz after centring, plus Plancherel. |
| Collision floor: $\sum_u\mathbb P(u)^2=(p^{*2}+q^{*2})^l\,\mathbb P'(H_l)/Q_l^2$ | **V** | It is ≍ $l\cdot2^{-0.90435l}$, not $2^{-0.904l}$: there is an extra factor $Q_l^{-2}\asymp l$. The §9 data agree. |
| 8.1 SKETCH: "Var(h_m) decays at rate at most r" | **C, and now PROVED** | Since $\min_s V_s\le V_1\le\log_2\tfrac32$ and $\le V_m$, we get $h_m^2\le(3/2)^\lambda2^{\lambda V_m}$. Hence **$\mathrm{Var}(h_m)\le\mathbb Eh_m^2\le1.219\,\rho^m$ (V-bound)**. The heuristic true size is $\asymp\rho^mm^{-3/2}$, because $2\lambda^*>\lambda^*$. |
| 8.2: "PROVED" ceiling $m\le0.822\,l$ (or 0.861 l) | **W (as PROVED)** | See the first note after this table. |
| 8.3: COLL_K ⇒ CF_A for $m\le(0.90435\,l-\log_2(4Kc'))/(1+2r)=0.8221\,l$ | V; C (sharper) | Valid as written; $\mathrm{Var}\le1$ also holds by Popoviciu, giving ≤ 0.37. With the V-bound the condition becomes $m(1+r)\le0.90435\,l-\log_2(4.88Kc')$, so **m ≤ 0.8613 l**, rigorously. |
| COLL budget $\mathbb P(Y=Y')\le2^{-m}\big(1+O(Q_l^{-2}2^{-0.1m})\big)$ | V, but pessimistic | See the second note after this table. |
| 8.4.3: $t_0\ge1.657m$, so m ≤ 0.6036 l | V (arithmetic) | With the rigorous budget $\rho^m$ it becomes $t_0\ge1.581m$, so m ≤ 0.632 l. |

**Why 8.2 fails as a proved ceiling.**
- The only proved lower bound is $\varepsilon_{\rm coll}\ge2^mS_2-1$, together with $\varepsilon_{\rm coll}\ge0$. It bites only once $2^mS_2\ge2$, i.e. $m\ge0.904\,l-\log_2(c'l)+1$.
- The step from $\varepsilon\ge2^mS_2-1$ to $m(1+2r)\le0.904\,l-\log_2\mathrm{Var}$ drops the −1. At m = 0.822 l one has $2^mS_2\approx l\,2^{-0.082l}\ll1$, so there is no contradiction.
- The ceiling also needs a *lower* bound on Var, and none is proved.
- The file's own data contradict reading 0.822 l as a floor: at small m, ε is below the random level.
- **Fix:** 0.822 l (or 0.861 l) is where *random-level* collision mass, $\varepsilon\approx(2^m-1)S_2$, meets the budget. It is the range of COLL_K, not a proved barrier. The proved obstruction lies near 0.904 l − log₂ l, and only given a lower bound on Var.

**The COLL budget.**
- $\varepsilon+1=2^m\,\mathbb P(Y=Y')$ is exact.
- The budget is $\mathrm{need}^2/\mathrm{Var}$, with need = $\rho^m/Q_l-\mu_m\ge\rho^m/(2Q_l)$ once $Q_l\le\tfrac12$. That is sound, and $\mu_m\le\rho^m$ is sound.
- With the V-bound, a rigorous sufficient budget is $\varepsilon_{\rm coll}\le\rho^m/(4.88\,Q_l^2)$, i.e. **rate r = 0.0500, not 2r = 0.1001**.

### (b) What CF_A on k ≤ l + m buys as a count

Under $\mathrm{Gap}_{l,l+m}$ (l ≥ 20 and l + m ≤ 2592, or Baker; alternatively Ellison with $A'$), Prop 1.5(i) gives
$$\#\{n\in W_l:\sigma(n)>l+m\}\le2^{\,l-r(l+m)}=N^{1-r}2^{-rm}.$$

- **Comparison.** The free Terras bound is $\#\{\sigma>l+m\}\le\#\{\sigma>l\}=|A_l|\asymp N^{1-r}l^{-3/2}$. CF_A beats it only when $rm>1.5\log_2l+O(1)$, i.e. **m ≳ 30 log₂ l**.
- **Thm 1's proved range adds no count information.** Its range is m₀ ≈ 10 log₂ l. At $m_0$ its count is about $N^{1-r}l^{-1/2}$, which is worse than $|A_l|$.
- **Linear range.** With m = cl the count is $N^{1-r(1+c)}$, a power saving of $N^{-rc}$ over Terras: $N^{-0.041}$ at c = 0.822 and $N^{-0.043}$ at c = 0.861.
- **Count below 1** needs k ≈ l/r ≈ 20 l, which is far beyond any range here, whether proved or conditional.

### (c) The (B**) rate: which number belongs to which assumption

The general form is $\beta_{**}\le2^{-\frac{e_A+e_B}{2}m}\cdot(\cdots)$. Here $e_A$ is the exponent of $2^m\sum\mathrm{Coll}$, and $e_B$ is the budget rate.

| input for (A) | $e_A$ | rate with the file's budget $e_B=2r=0.1001$ | rate with the rigorous budget $e_B=r=0.0500$ (V-bound) |
|---|---|---|---|
| (A) at the floor (poly loss): COLL-B.5 | 0.0957 | **0.0979** (0.098 is the same number rounded) | **0.0729** |
| T4, proved mod Subspace, excess $2^{0.3162m}A$ | 0.4119 | **0.2560** | **0.2310** |
| A2-loc P1 (τ = 0.24024 m), excess $2^{0.2172m}A$ | 0.31295 | **0.2065** | **0.1815** |
| COLL-S.3's 0.148 | — | slip; correct value 0.0979 | — |

- All exponents re-derived: $1-0.90435=0.0957$; $1-0.5881=0.4119$; the T3 sum ≤ 1.52·2^−0.5881m; the P1 optimum x = 0.3162/1.3162 = 0.24024, giving 0.4119·0.75976 = 0.31295.
- **So which is right:** 0.0979 and 0.098 are the floor case. 0.256 is what is currently proved for (A), mod Subspace (Theorem S). 0.2065 is the current best, via A2-loc, mod Subspace. Each is a valid sufficient requirement. Each relaxes by 0.025 once the budget uses Var ≤ 1.22ρ^m.
- **Downstream to recheck:** the A2_DENSITY and ZU_DECAY data-heuristic ranges (0.405 l, 0.35 l, 0.367 l) and the Parseval-cap ranges were computed with $e_B=0.1001$. Example: the COLL-B.5 Z-fit at rate 0.0729 gives m ≤ 0.414 l, not 0.405 l. I did not audit the fits themselves.

## 6. Summary of non-V items
1. **W.** CFA 8.2 ceiling 0.822 l is labelled PROVED. It drops the −1 in $2^mS_2-1$ and needs an unproved lower bound on Var. It is the COLL_K (random-level) range, not a barrier.
2. **C (improvement).** Var(h_m) ≤ 1.219 ρ^m is PROVED in two lines. The rigorous COLL budget rate is therefore r, not 2r. This moves (B**) to 0.0729 / 0.2310 / 0.1815, COLL_K to 0.8613 l, and the §3.2 constant from 1.82 to 1.905.
3. **C.** CFA 3.1: "EQ at m ⇒ CF_A for all k ≤ l + m" needs EQ at every m′ ≤ m.
4. **C (minor).** REDUCTION: $A'_l=A_l$ holds for 19 ≤ l ≤ 2592, not just to 1538. Ellison row (iv) should name Lemma 1.4(a) for t < 28.
5. **Scope fact (not an error).** CF_A on k ≤ l + m gives #{σ > l+m} ≤ N^{1−r}2^{−rm}. It beats free Terras only for m ≳ 30 log₂ l. Thm 1's range gives no count gain. Linear conditional ranges give an N^{−0.04} saving. The decisive depth is k ≈ 20 l.

No GAPs were found in the PROVED chains audited (REDUCTION §1, §4, §5, §9; CFA Thm 1–3, L1.3, L2.1, 8.1). All hand arithmetic checked to the stated precision.

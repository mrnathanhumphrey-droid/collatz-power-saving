# A1 audit: theorem statement, scoping, and whether the chain delivers it (2026-11-24)

Auditor: independent. Read only. No compute, no builds. Web used only for two citation checks (arXiv 2402.03276v3 HTML; Lagarias 1985 CECM HTML node4).

Verdicts: **VERIFIED / CORRECTABLE (fix given) / GAP (missing step named) / WRONG**.

Abbreviations: RED = REDUCTION_LD, CFA = CFA_HEAD, ZU = ZU_DECAY, ZUC = ZU_DECAY_CHECK, A2 = A2_DENSITY, SUB = SUBSPACE_LBEXP, WHC = WH_CONSTANTS, LI = LIT_INSELMANN, LLD = LIT_largedev, LL3 = LIT_LATTICE3.

---

## 1. The precise target statement

**Objects** (as in RED §0).
- $T(n)=n/2$ for even $n$, $(3n+1)/2$ for odd $n$. $\sigma(n)=\min\{t\ge1:T^t(n)<n\}$ ($\min\emptyset=\infty$). This is the same σ in every file (RED §0, LLD conventions).
- $x_t(n)=3^{o_t(n)}/2^t$, where $o_t$ counts the odd steps among $T^0(n),\dots,T^{t-1}(n)$.
- $l$ is the window exponent: $W_l=[2^l,2^{l+1})$. $m$ is the number of tail steps past the head, so the depth is $k=l+m$. $r=1-H_2(\log_32)=0.0500445$. $\lambda^*=0.488077$.
- $A_l=\{n\in W_l:x_t(n)>1\ \forall t\le l\}$ (ballot heads; $|A_l|=B_l$).
- CF_A(l,k): $\sum_{n\in A_l}\min_{l<t\le k}x_t(n)^{\lambda^*}\le2^{l-rk}$.

**Target (T_c).** There exist an explicit constant $c>0$ and an (ineffective) $N_0$ such that for every real $N\ge N_0$:
$$\#\{n\in\mathbb Z\cap[N,2N):\ \sigma(n)>(1+c)\log_2N\}\ \le\ C_0\,N^{1-r(1+c)}\qquad(C_0\le 3.1).$$
- This counts over a **window**, not over $[1,x]$. A $\le x$ version follows by summing dyadic windows, since the exponent is $<1$.
- $N$ need not be a power of 2 (see 2(c)).
- $N_0=2^{l_0}$, where $l_0$ is the threshold from which the CF_A input holds. It is ineffective through $K_0(\varepsilon)$ of Theorem S (SUB §3), which is used in A2 T2 and in the SUB single-triangle and R2 bounds.
- The constant 0.05 in the team's wording is a rounding of $r$. Since $r>0.05$, the 0.05 form is implied. The "$+o(1)$" is not needed if CF_A holds exactly; it is needed only if CF_A holds up to a $2^{o(l)}$ factor.

**Input that T_c actually consumes.** It does **not** consume RED §9.2's CF_A ("every $k>l$"), which is Collatz-strength. It consumes only
$$\textbf{CF}_A[c]:\quad\text{CF}_A(L,\,L+m)\ \text{ for all }L\ge l_0\text{ and }m\in\{\lfloor cL\rfloor,\ \lfloor c(L-1)\rfloor-1\}$$
(one $m\approx cL$ per window, up to $O(1)$). That is exactly the "linear range" the chain files target (CFA §8, ZU COLL, A2, SUB, WHC).

---

## 2. Dependency chain, link by link

Notation: L*n* is a link. "out" is what the producer proves; "in" is what the consumer needs.

| # | Link | file § | status of link | match check |
|---|---|---|---|---|
| L0 | T_c ⇐ CF_A[c] + Gap | **not written in any file** | GAP (write-up only) → CORRECTABLE | see (a)–(c) below |
| L1 | count ≤ $R_{A_l}(l,k)$ under Gap$_{l,k}$ | RED Prop 1.5(i), Lemma 1.4 | VERIFIED | same σ; same $A_l$; no extra factor |
| L2 | Gap$_{l,k}$ for $k\le(1+c)l$, all large $l$ | RED Lemma 1.4(a) (l ≤ 1538, machine-checked) + Ellison 1971 (cited, unverified) | CORRECTABLE | RED §9.3(iv) uses Ellison for the head only. It also covers the tail here, because $k\le1.2l$: $e^{-t/10}\ge2^{-0.173l}\gg t2^{-l-1}$ |
| L3 | CF_A(l,l+m) ⟺ $\mathbb E_\nu h_m\le\rho^m/Q_l$ | CFA Thm 2, Thm 3 | VERIFIED (exact identities) | $\nu$ = law of $Y_u$ under $\mathbb Q(\cdot\mid H_l)$, the **tilted, ballot-conditioned** measure. Consistent thereafter |
| L4 | CF_A ⇐ COLL: $\varepsilon_{\rm coll}\le{\rm need}^2/{\rm Var}(h_m)$ | CFA §8.1 | VERIFIED | ${\rm Var}(h_m)\le(3/2)^{2\lambda^*}=1.49$ under uniform measure, so the "Var = Θ(1)" used downstream is a valid **upper** bound, not just data. need $\ge\rho^m/(2Q_l)$ uses $Q_l\le\frac12$ ✓ |
| L5 | COLL ⇐ (A) × (B**), $O(m^4)$ coupling loss | ZU COLL-B.1–B.4 (PROVED), B.5 (o_p tail SKETCH) | VERIFIED as identity; tail SKETCH | measure: $p\mid o_p$ is $\mathbb Q(\cdot\mid H_{L'},o_p)$, since the suffix-survival weight depends only on $o_p$ (COLL.1 conditional independence) ✓ |
| L6 | (A) with excess $2^{0.2172m}A$ | A2 T1–T4 + A2-loc P1 (PROVED mod ST) | CONDITIONAL (Ridout / p-adic Subspace) | **feeds a budget of 0.2065, not 0.0979; see M1** |
| L7 | COLL ⇐ (B**) at rate $\beta_{**}\le2^{-0.2065m}A^{-1/2}Q_l^{-1}/{\rm poly}$ | A2 T5 + A2-loc | CONDITIONAL | arithmetic re-checked: $(0.31295+0.1001)/2=0.2065$ ✓ |
| L8 | (B**) ⇐ prefix $\psi$ on shells $\lvert\eta\rvert\le2^{c+t_0}$, $c\le2m$ | SUB §5.1 (transcription of ZU Prop 2.4) | SKETCH | Prop 2.4 itself is VERIFIED (ZUC, with fixes $C\le18$, $t\le l$). **$t_0$ depends on the rate; see M2** |
| L9 | $\lvert\psi\rvert\le{\rm poly}\cdot e^{-\lambda W_{\min}}$ | ZU WH.4 + WHC T1, T2, §4 change of measure | PROVED except (U) occupation tail (SKETCH) | ✓ |
| L10 | $W_{\min}\ge((1-2\varepsilon)L'-\beta h)/2$ | **DCB_κ** (WHC §5) | **OPEN.** Structured part = medium-triangle chain (SUB §8.4–8.5, §9, §10: GAP). Free part = black-density large deviation (HYPOTHESIS) | the bounded-R part is PROVED mod ST (SUB §8), but see M4 |
| L11 | single-triangle and R ≤ R₀ coverage $\le h+O(R\varepsilon l)$ | SUB Thm S, §5.2, Thm R2, §8.4 | CONDITIONAL (ST); §8.4 bookkeeping SKETCH | see M4 |

### (a) Does CF_A on $k\le l+m$, $m\le cl$ give the count at depth $(1+c)l$ with exponent $1-r(1+c)$? VERIFIED (via L1 + L2), CORRECTABLE in presentation
- Put $k=\lfloor(1+c)l\rfloor$. Prop 1.5(i) gives $\#\{n\in W_l:\sigma>k\}\le R_{A_l}(l,k)\le2^{l-rk}\le2^r\,2^{l(1-r(1+c))}$.
- **RED §9.3 never states this.** Its Theorem uses CF_A only at $k_l=\lfloor l/r\rfloor+1\approx20l$, and its corollaries are "σ = O(log n)" (Collatz-strength). That depth lies far outside every ceiling of the chain: COLL.2 $0.451l$, the ℓ² ceiling $0.822l$, the WH-route cap $c<0.303$, and the averaging ceiling $13.28l$.
- **Fix:** add a corollary to RED §9, "CF_A[c] ⇒ T_c", proved from Prop 1.5(i) at $k=(1+c)l$ plus Gap via Lemma 1.4(a)/Ellison. With that corollary, §9's "main conjecture" CF_A (all $k$) should be relabelled as the Collatz-strength extreme, not as the input to T_c.

### (b) CF_A is over $A_l$. Does the σ-count follow with no extra factor? VERIFIED (under Gap)
- Under Gap$_{l,k}$, $\{n\in W_l:\sigma(n)>k\}=A_k\subseteq A_l$ (Lemma 1.4). On $A_k$, $\min_{l<t\le k}x_t^{\lambda^*}>1$, and all weights are $\ge0$. So count ≤ $R_{A_l}$, with factor exactly 1.
- The Baker-free variant (Prop 1.5(ii)) costs $(1-k2^{-l})^{-\lambda}=1+O(l2^{-l})$, but it is stated over $A'_l\supseteq A_l$, while every chain bound is over the ballot heads $U_l\leftrightarrow A_l$.
- So for $l>1538$ the chain needs $A'_l=A_l$, or Gap directly. Either way that means Ellison (or Baker/Rhin), **cited but not checked from source** (RED §9.9 #2). This is an honest dependency: CONDITIONAL on a published theorem, not a gap in logic.

### (c) Window $[2^l,2^{l+1})$ vs $[N,2N)$. CORRECTABLE (not handled in any file)
For $2^l\le N<2^{l+1}$, $[N,2N)\subset W_l\cup W_{l+1}$, and $D:=(1+c)\log_2N\ge(1+c)l$.
- **The $W_l$ part.** Use $k_1=\lfloor(1+c)l\rfloor\le D$. The count is $\le2^{l-rk_1}\le2^rN^{1-r(1+c)}$.
- **The $W_{l+1}$ part.** Use $k_2=\lfloor(1+c)l\rfloor\le D$, i.e. $m=\lfloor cl\rfloor-1$ in window $l+1$. The count is $\le2^{l+1-rk_2}\le2^{1+r}N^{1-r(1+c)}$.
- So $C_0\le2^r+2^{1+r}<3.1$.
- This needs CF_A at **two** $m$-values per window, not one. That is why CF_A[c] is stated with $m\in\{\lfloor cL\rfloor,\lfloor c(L-1)\rfloor-1\}$. CF_A at a larger $k$ does **not** imply it at a smaller $k$: $R_A$ decreases in $k$, but so does the bound. The chain's conditional theorems are pointwise in $(l,m)$, so this costs nothing.

### Mismatches found in the chain (beyond (a)–(c))

**M1. Budget inconsistency between WHC and A2. CORRECTABLE (it changes c).**
- WHC uses the budget 0.0979 throughout (L8: "intrinsic to the CF_A/COLL-B chain") to get $c\approx0.13$–$0.14$.
- 0.0979 assumes (A) at its floor ($2^{0.0957m}$, poly loss) (COLL-B.5).
- A2 proves (A) only with excess $2^{0.2172m}A$ (A2-loc P1). Reaching the floor needs the cross-class inequality A2-loc.4, which is a GAP.
- So the budget consistent with what is proved is **0.2065** (or 0.256 without A2-loc). WHC cites A2 nowhere.

**M2. Frequency height $H$ is tied to the budget. CORRECTABLE.**
- $t_0$ must make Prop 2.4's remainder $2^{-0.3322t_0}$ fall below the rate, so $t_0={\rm rate}\cdot m/0.3322$.
- That gives $H=2+t_0/m$ = 2.295 at 0.0979 (WHC's 2.3), **2.622 at 0.2065**, and 2.77 at 0.256.
- Recomputing WHC's §5 formula $c=\delta_0(1-2\varepsilon)/(B+\delta_0(1-2\varepsilon)+H\beta\delta_0)$ with $\beta=1$ (hand arithmetic):

| B, H | ε=0.21 | ε=0.23 | ε=0.25 | ε=0.30 |
|---|---|---|---|---|
| 0.0979, 2.3 (WHC) | 0.138 | 0.137 | 0.134 | 0.124 |
| **0.2065, 2.622** | 0.097 | **0.099** | 0.098 | 0.092 |
| 0.256, 2.77 | — | — | 0.088 | — |

- **Corrected SKETCH constant: $c\approx0.10$ (β = 1), not 0.13–0.14.** This is before WHC's own downward corrections: (U) Hölder −2%, weighted $o_p$ −1–2%, max-form $o_p$ cut ≈ −13%.
- The route cap at $H=2.622$, β = 1 becomes $c<1/(1+2.622)=0.276$.
- Exponent at $c=0.10$: $1-0.0500445\times1.10=0.9450$, versus the baseline $0.9500$.

**M3. The $o_p$ tail constraint $m\le c'\epsilon^2l$ (COLL-B.5) is unquantified. GAP (constant).**
- It interacts with the $p'=o_p/L'$ dependence of λ (WHC §4.2). The max-form cut gives $c\approx0.12$ at budget 0.0979, so roughly 0.087 at 0.2065.
- Until $c'$ is computed, it is not known that this cap is non-binding.

**M4. SUB (F2) under WHC's T1 is unchecked (WHC red team #1). GAP inside a "PROVED (mod ST)" result.**
- SUB Thm R2 uses (F2), "path positions in triangle 1 lie in $[a_1,a_2)$".
- WHC notes that with $a_1<a_2$, $j_1<j_2$ the path may sit in Δ₁ at $a\ge a_2$.
- Neither file resolves this. Thm R2 should be downgraded to SKETCH until (F2) is proved, or the coverage is re-split by path stretches, as SUB §10.2 does.

**M5. Status tags drift.**
- SUB §0 still says (A) "needs (A2) and the composed-Beatty step". A2 T1 removed the composition, and (A) is now PROVED mod ST with excess.
- SUB §10.5 quotes rate 0.256; A2-loc lowered it to 0.2065.
- CFA §8.3's linear range $0.822l$ is conditional on COLL$_K$, and ZU COLL.6 #1 notes the same-prefix term does **not** fit COLL$_K$ as written.

Each of these is cosmetic, but they make it hard to read the current status off any one file.

**M6. Measure and range consistency across links. VERIFIED.**
- Tilted + ballot measure throughout L3–L11.
- Suffix survival is dropped only as an upper bound (A2 §4, A2-loc.3).
- $Z^{-2}=O(m)$ via CFA Lemma 1.3 ✓.
- Every range cap exceeds the target $c$: COLL.2 0.451, Parseval 0.638 (A2 T5), ℓ² 0.822.

---

## 3. Benchmark formula. VERIFIED
- Under iid fair parities, a window integer survives to depth $k$ with probability $S_k$, and $2^{-1.73}k^{-3/2}2^{-rk}\le S_k\le2^{-rk}$ (RED Lemma 4.2, proved).
- $r=-\log_2\varphi(\lambda^*)=D(p^*\|\tfrac12)=1-H_2(p^*)$, with $p^*=\log_32=1/\log_23$ (RED Lemma 4.1).
- The rate is the KL divergence at the boundary $p^*$, because $D(p\|\frac12)$ increases on $p>\frac12$, so the Cramér infimum over $\{p\ge p^*\}$ sits at $p^*$. The ballot (all $t\le k$, not only the endpoint) costs only $k^{-3/2}$.
- So the iid count at depth $a\log_2N$ is $N^{1-ar}\cdot\Theta(k^{-3/2})=N^{1-a(1-H_2(p^*))+o(1)}$. ✓
- T_c's exponent **equals** the iid benchmark. It asks the deterministic tail to match the iid model in exponent for $(1+c)l$ steps, not to beat it.
- $H_2(0.630930)=0.94996$ re-checked by hand from the RED and ZUC constants ✓.

## 4. Novelty claim
- **Baseline $N^{0.95}$ past depth $\log_2N$. VERIFIED (in-house).** $\#\{n\in W_l:\sigma>l\}=B_l\le2^{l(1-r)}$ (Cor 2.3 + Lemma 4.2), and for $k>l$ the trivial bound is monotonicity. CFA Thm 1 (proved) pushes the depth to $l+9.99\log_2l-47$, which improves the count by only a polylog factor ($Q_l\asymp l^{-1/2}$), with exponent still $1-r$.
- **Lagarias 1985 Thm D.** The theorem exists (CECM node4: "For all …, … Here H is the entropy function"), but its formulas are images, so the exact form is [M]. It is a natural-density bound for each fixed $k$ (full periods mod $2^k$). It gives no window count at $k>\log_2N$. The reading "Thm D ⇒ $N^{0.95}$ at depth $\log_2N$ only" is VERIFIED in substance.
- **Inselmann 2402.03276v3.** Re-fetched the HTML:
  - Def 2.6 (∗-dense, $0<D\le1$), Thm 2.18 (envelope out to $\log_2m/(1-\log_2\sqrt3)$) and the map T match LI verbatim.
  - No numerical D appears in the text read (0–100k of 150k characters).
  - The paper has no σ (first-descent) statement; only τ.
  - So LI's reading is VERIFIED.
  - LI's estimates "D ≲ 7.5e-4 at depth 1, ~1e-8…1e-11 at 1.4" are the auditor-unverified [D] reconstructions. They are plausible from the quoted lemma transforms, but they are not Inselmann's claims and should be cited as "our reconstruction".
- **Overall.** The claim "first explicit exponent below $1-r$ for $\sigma>a\log_2N$, $a>1$" is **not contradicted** by any source checked. The search is not exhaustive (LI §5: Lagarias bibliographies post-2024 and forward citations of 2402.03276 not checked). Two caveats in wording:
  1. The exponent is explicit only once $c$ is explicit. Today $c$ is SKETCH-level (≈0.10 after M1–M2), conditional on DCB_κ.
  2. Our $N_0$ is ineffective, while Inselmann's D is effective in principle (never computed). Say "explicit exponent, ineffective threshold".
- **Moot until proved:** no novelty claim can be made outward for an unproved statement.

## 5. Status ledger (files as they stand)

**PROVED** (hand; independently re-checked where marked)
- RED Lemmas 1.1–1.3, 1.4(a) (machine-checked), Prop 1.5, Prop 2.2/Cor 2.3, Lemmas 4.1–4.3.
- CFA Lemma 1.1, Thm 1, Cor 1.2/1.3: CF_A(l,k) for $k\le l+m_0(l)$, $m_0\approx9.99\log_2l-47$. **This gives T_c-type counts only at depth $l+O(\log l)$, with no exponent gain.**
- CFA Thm 2, Thm 3, §8.1 (ℓ² reduction), §8.2 (ceiling $0.822l$).
- ZU Lemmas 2.1–2.5, Prop 2.4 + Cor (ZUC: correct with fixes; $C\le18$; Lemma 2.3 only for $t\le l$), Prop 3.1, Prop 3.4.
- ZU COLL.1, COLL.2, COLL-B.1–B.4; WH.4.
- WHC T1, T2, §3, §4 change of measure (mod (U)), §7 caps.
- A2 T1, T3.

**CONDITIONAL**
- On the p-adic Subspace Theorem / Ridout (cited via Bilu, [V-sec]): Theorem S, LB_exp (SUB §3–4); A2 T2, T4, A2-loc P1 [(A) with excess $2^{0.2172m}A$]; A2 T5 [COLL ⇐ (B**) at 0.2065]; SUB §5.2 single-triangle; SUB Thm R2 (and see M4).
- On Ellison 1971 / Baker–Rhin (cited, not checked from source): Gap$_{l,k}$ for $l>1538$, i.e. link L2.

**SKETCH**
- SUB §5.1 (shell reduction for the prefix), §8.4 (bounded-R bookkeeping).
- WHC (U) occupation tail, $o_p$ dependence, free density $\kappa=2\varepsilon$, and the constant $c$ (stated 0.13–0.14; **≈0.10 after M1–M2**).
- COLL-B.5 $o_p$ tail (M3).
- CFA §3.2.
- All data-heuristic ranges (0.35–0.41 $l$).

**OPEN**
- DCB_κ:
  - structured part = the medium-triangle chain (SUB §8.5, §9, §10: GAP; route (b) shown insufficient; route (d) GAP at digit-independence);
  - free part = the black-density LD (HYPOTHESIS).
- A2-loc.4 cross-class inequality (affects only the constant).
- Hence (B**), COLL on $m\le cl$, CF_A[c], and **T_c are all open.**
- RED §9.2's full CF_A (all $k$) is Collatz-strength and is not on T_c's path.

## 6. Verdict summary

| claim | verdict |
|---|---|
| T_c as informally stated (quantifiers, σ, window) | CORRECTABLE: state as in §1, with $C_0<3.1$, window handling (c), and CF_A[c] as the input |
| T_c follows from CF_A at $k\approx(1+c)l$ | VERIFIED, but GAP in write-up: no file states it; RED §9 uses CF_A only at $k\approx l/r$ |
| Count over $A_l$ with no extra factor | VERIFIED under Gap; Gap for $l>1538$ is CONDITIONAL on Ellison/Baker |
| $[N,2N)$ vs dyadic window | CORRECTABLE: two windows, two $m$ values, $C_0<3.1$ |
| Benchmark $N^{1-a(1-H_2(p^*))}$ = iid prediction | VERIFIED (up to $k^{-3/2}$, absorbed) |
| 0.05 vs r | VERIFIED as a rounding (implied, since $r>0.05$) |
| Baseline $N^{0.95}$ (Terras/Lagarias) past depth $\log_2N$ | VERIFIED in-house; Thm D formula [M] |
| Inselmann gives no stated D; σ not treated | VERIFIED (source re-read); the "≲1e-8" figure is our reconstruction, not his |
| Novelty | not contradicted; search not exhaustive; moot until proved |
| $c\approx0.13$ (WHC) | **WRONG as a consistent SKETCH value**: it uses budget 0.0979, but the proved (A) gives 0.2065 and $H=2.62$; consistent SKETCH $c\approx0.10$ |
| Chain to CF_A[c] closed | **GAP**: DCB_κ (medium-triangle chain + free-density LD); also M3 ($o_p$ tail constant), M4 ((F2) in Thm R2), (U) |

## 7. Statement we can stand behind today

For the Collatz shortcut map $T$ and $\sigma(n)=\min\{t\ge1:T^t(n)<n\}$, it is **proved** that for every $l\ge1$ and every $k\le l+m_0(l)$, with $m_0(l)\ge\lfloor9.99\log_2l-47\rfloor$, the tilted Chernoff sum over ballot heads obeys CF_A(l,k). Hence, for every large window, $\#\{n\in[2^l,2^{l+1}):\sigma(n)>k\}\le2^{l-rk}$, with $r=1-H_2(\log_32)\approx0.0500$. This covers depths up to $l+O(\log l)$ only, so it gives no improvement in the exponent over the Terras/Lagarias $N^{1-r}$ bound. It is further proved that the target $\#\{n\in[N,2N):\sigma(n)>(1+c)\log_2N\}\le3.1\,N^{1-r(1+c)}$ (for $N\ge N_0$) follows from CF_A at the two depths $L+\lfloor cL\rfloor$ and $L+\lfloor c(L-1)\rfloor-1$ for all large $L$, using Ellison's (cited) bound for $L>1538$. CF_A at linear depth has been reduced, modulo the p-adic Subspace Theorem and hence with an ineffective $N_0$, to a decay bound (B**) for a prefix 2-adic characteristic function at rate $2^{-0.2065m}$. (B**) in turn rests on the open hypothesis DCB_κ: a coverage bound for unboundedly many medium black triangles, plus a black-density large deviation. Granting DCB_κ, the consistent sketched constant is $c\approx0.10$ (exponent ≈ 0.945), not 0.13. The exponent $1-r(1+c)$ would equal the iid-parity benchmark, and no published explicit exponent below $1-r$ at depth beyond $\log_2N$ was found (Inselmann 2402.03276 gives an unstated D and treats only τ). Nothing beyond depth $l+O(\log l)$ is proved today.

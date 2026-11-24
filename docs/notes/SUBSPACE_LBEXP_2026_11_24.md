# Does the p-adic Subspace bound prove LB_exp (and (B))? (2026-11-24)

**Scope.** Pen and paper plus web reading. **No compute was run.**

**Read.**
- `ZU_DECAY_2026_11_24.md`, all of it: §WH, §COLL, §COLL-S, and §COLL-B, which was added during this task and restates (B) as (B**).
- `LIT_LATTICE3_2026_11_24.md`, all of it, especially §2.2.
- `CFA_HEAD_2026_11_24.md` §8.

**Tags.**
- PROVED: a complete argument written here.
- PROVED (mod ST): complete, given the p-adic Subspace Theorem as quoted in §1.
- SKETCH: an outline, with the missing rigour named.
- GAP: a named step with no proof.
- [V-sec]: the statement was read in a secondary source.

---

## 0. Verdict

**LB_exp is PROVED (mod ST), with ineffective constants.** This covers both (A1) and the COLL.5 form.
- For every fixed $c'>0$ and every fixed ratio $m/l\le c_{\max}$, there is an ineffective $l_0(c',c_{\max})$ such that, for all $l\ge l_0$:
  - every partial quotient of $(3^{\pm j}\bmod2^K)/2^K$ is $<2^{c'l}$, for all $j\le l$ and $K\le l+m$;
  - the only exception is the partial quotient attached to the exact vector.
- No middle-scale restriction is needed.
- The exact family is excluded by Subspace and handled by the geometric caps (§3c).
- Two corrections to LIT_LATTICE3 §2.2 are needed: add the hypothesis $x\ne0$, and take $e=\min(o,v_3(x))$. Neither changes the result.

**(B) does not follow. The status is: LB_exp PROVED (ineffective), but (B**) needs the multi-triangle (chain) coverage bound DCB-chain. GAP at that step.**

> **(AUDIT 11-24: A1 L8–L11, M2, M5; A4.)** Current status, read off the audits:
> - The (B**) rate now required is **$2^{-0.1815m}A^{-1/2}Q_l^{-1}/\mathrm{poly}(l)$** (A2-loc P1 + CFA §8.1 Lemma V), not 0.098 or 0.256 as quoted in places below. The rate fixes the shell height: $t_0=\text{rate}\cdot m/0.332$, so $h\le Hm$ with $H=2+\text{rate}/0.332=2.547$ (was 2.3 at 0.0979).
> - (A) is **PROVED (mod ST) with excess $2^{0.2172m}A$** (A2_DENSITY T1–T4 + A2-loc P1). The "(A) needs (A2) and the composed-Beatty step" statements below are stale: A2 T1 removed the composition (A1 M5).
> - DCB-chain is the **structured part of DCB_κ**, the one open hypothesis on this route. DCB_κ is stated precisely in `DCB_KAPPA_2026_11_24.md`.
> - Theorem R2 (§8) is VERIFIED (mod ST) **after the span fix** written into §8.2 (E3); it holds for every colour threshold ε < 1/2 (A4 §5).
- Subspace gives the **single-triangle** coverage bound pointwise in ζ, for every conductor in $(2^m,2^{2m}]$:
  - coverage $\le\log_2\lvert\eta\rvert+\varepsilon l+O_\varepsilon(1)$;
  - the $\varepsilon l$ loss is harmless at the corrected rate $2^{-0.098m}$, for $m=cl$ and $\varepsilon\ll c$.
- It does **not** give the joint bound over chains of triangles.
  - Two triangles: the pairwise 2-D bounds provably do not suffice (§5.3 i). ~~A 3-D Subspace argument plausibly does (SKETCH).~~ **Updated by §8: R = 2 is PROVED (mod ST).**
  - A bounded number $R$ of large triangles: ~~$(R+1)$-dimensional Subspace, SKETCH.~~ **Updated by §8.4: the induction is written; SKETCH only for the bookkeeping of constants.**
  - **Unboundedly many medium triangles**, with sizes in $[S,\theta l]$: GAP. Subspace is not uniform in the dimension. **Still GAP after §8; grouping does not evade it (§8.5).**

**Update (R = 2 build, §8).**
- **Two black triangles on one path have total coverage $\le\log_2\lvert\eta\rvert+2\varepsilon\log_2H+C(\varepsilon)$.** PROVED (mod ST).
  - This is a 3-D Subspace argument.
  - Every exceptional plane reduces to one of three cases: the exact family; a "lift" relation that merges the two triangles; or $K\le C(\varepsilon)$, which is impossible since $K>m$.
- **No η with two full-length triangles exists for $l\ge l_0$.** The pairwise-insufficiency of §5.3(i) is an artefact of using only 2-D constraints.
- **Bounded $R$** closes by induction on $R$, with loss $R\varepsilon\log H+C(\varepsilon,R)$.
- **Uniformity is lost exactly when $R\to\infty$.** This is the medium-triangle GAP. Merging into super-triangles discards the inner arithmetic and gives only the trivial geometric bound.
- **The linear constant of the route, even granting the medium case, is $c\approx5\times10^{-25}\kappa_h$** (§8.6).

**Update (route (b), §9).**
- **Route (b) cannot close the medium gap by probability alone.** This is PROVED, as a statement about the method.
  - A "staircase" of about $l^{0.4}$ triangles, each of size $l^{0.6}$, satisfies:
    - the WH.3 geometry, including separation and the white band above each roof;
    - every bounded-$R$ Subspace constraint of §8;
    - yet it traps the zero-drift ballot walk for a fraction $1-o(1)$ of its length, with probability $1-o(1)$.
  - **The zero transverse drift is what makes this possible.** The walk enters a triangle through its whole left wall, a catchment of length $s/\log2$, not near a corner as in Tao.
- **A 1/s′ tail, even if granted, gives only $2^{-\Theta(l/\log l)}$**, i.e. $m\lesssim l/\log l$. A linear range needs an exponential tail, and that is arithmetic.
- **Averaging over ζ does not help.** It moves the problem to prefix and suffix energies, which are as open as COLL.
- **The medium gap is purely arithmetic: DCB-chain in unbounded dimension.**

**Update (route (d), §10). GAP at "disjoint digit blocks ⇒ independent constraints".**
- **"Black" does force digit information. PROVED.** A triangle pins a block of binary digits of the 2-adic number $w_{j}=\eta3^{-j}$. Equivalently, it pins η's own bits in that block as a function of η's lower bits, with 2 choices.
- **The path-based blocks of distinct triangles are positionally disjoint. PROVED.**
- **But every block lies at bit positions $\ge c$**, while η has only $h\le c+t_0$ significant bits. So the blocks do **not** consume η's digits. *(AUDIT 11-24: A4 §5 §10 row, wording — slightly overstated: blocks and η's free bits overlap in $[c,h)$, i.e. up to $t_0$ bits. The reduction to constraint independence (= DCB-chain) is VERIFIED.)* They are nonlinear constraints (multiplication by different units $3^{-j_i}$) on the same $h$ free bits.
- **The staircase of §9.2 is consistent with positional disjointness.** So (d) fails exactly there.
- Making (d) work needs the **independence** of these constraints. That is DCB-chain again, now visibly a ×2/×3 digit-independence statement for $\eta/3^{J}$ in $\mathbb Z_2$.
- It is already nontrivial for $\eta=1$, where it becomes a joint-runs statement for the 2-adic digits of $3^{-j}$. I know of no tool for that (§10.4).
- **COLL is not reached by this route.**

---

## 1. The Subspace Theorem used. [V-sec]

The source is Bilu, *The many faces of the Subspace Theorem*, Sém. Bourbaki 967, arXiv 0907.2098, **Thm 2.3** (Schlickewei's version over $\mathbb Q$). I read it today via the arXiv HTML; the wording below is paraphrased.

**Statement.**
- Let $S$ be a finite set of places of $\mathbb Q$ containing $\infty$.
- For each $p\in S$, let $L_{1p},\dots,L_{np}$ be linearly independent linear forms with algebraic coefficients.
- Then for every $\varepsilon>0$, the $x\in\mathbb Z^n$ with
$$\prod_{p\in S}\prod_{i=1}^n\lvert L_{ip}(x)\rvert_p<\lVert x\rVert_\infty^{-\varepsilon}$$
lie in finitely many proper linear subspaces of $\mathbb Q^n$.

**Notes.**
- $x$ ranges over $\mathbb Z^n$; no primitivity is required.
- The equivalent projective form, Thm 2.3′, uses $H(x)=\prod_p\lVert x\rVert_p$, which equals $\lVert x\rVert_\infty$ for coprime coordinates.
- The theorem is ineffective: the subspaces exist but cannot be computed. The *number* of subspaces is bounded effectively by Evertse–Schlickewei; I did not read this, so it is [M].
- **For $n=2$ with rational forms this is Ridout's theorem with rational targets.** Bilu §2.1 remarks that it is "quite non-trivial even when the targets are rational". So the classical name for what we use is **Ridout (1957)**.

---

## 2. Task 1: LB_exp as the ZU_DECAY sections use it

**Lattice.** $\Lambda(a,K)=\{(x,y)\in\mathbb Z^2:x\equiv ay\pmod{2^K}\}$, with covolume $2^K$.

**Imbalance and partial quotients.** For a vector $v=(x,y)$ there are two measures in use.
- ZU's measure: $T(\eta,r)^2=2^K/\lvert\eta r\rvert$ (WH.8).
- The lattice / continued-fraction measure: $T_{\rm cf}(v)=2^K/\lvert xy\rvert=T^2$.
- Let $q_n$ be a convergent denominator of $a/2^K$ and $x_n=aq_n-p_n2^K$. Then, by $\lvert q_n\alpha-p_n\rvert\in\big(1/(q_{n+1}+q_n),\,1/q_{n+1}\big)$ and $q_{n+1}=A_{n+1}q_n+q_{n-1}$:
$$A_{n+1}\ \le\ \frac{2^K}{\lvert x_nq_n\rvert}\ <\ A_{n+1}+2 .$$
  This is PROVED (standard), and agrees with LIT_LATTICE3 §1.
- **So "partial quotient $\ge2^{c'l}$" is equivalent to "a lattice vector with $2^K/\lvert xy\rvert\ge2^{c'l}$", up to a factor of 3.**
- ZU's "excess coverage" equals $2\log_2T=\log_2(2^K/\lvert\eta r\rvert)$.

**The two uses of LB_exp.**

| place | lattices | $K$ | bad size |
|---|---|---|---|
| COLL.5 (averaged single-triangle DCB) | $\Lambda_{j,K}=\Lambda(3^{j},K)$, $j\le l$, $K\le N=l+m$ | $K=N-a_0$ (corner) | a non-exact vector with $\log_2(2^K/\lvert\eta r\rvert)\ge c'l$, i.e. a partial quotient $\ge2^{c'l}$. The convergent window is $y\in[2^{K/4},2^{3K/4}]$. Damage needs a linear excess $E\approx(1-2.66c)l$ (COLL.5), so any $c'<1-2.66c$ suffices |
| COLL-S.4 (A1) (Beatty fibres of the suffix map) | $\Lambda(3^{-j},2^{2m})$, $j\in\{k,\ o_p+k\}$, $j\le l$, $O(lm)$ lattices | $K=2m\approx2cl$ | partial quotient $\ge2^{c'l}$. The size of $c'$ that is tolerable is in §3a |

**Swap.** $\Lambda(3^{-j},K)$ is $\Lambda(3^{j},K)$ with coordinates swapped: $x\equiv3^{-j}y\iff y\equiv3^jx$. So a single theorem about $\Lambda(3^o,K)$ for all $o\ge0$ covers both. Its exact line is $y=3^jx$, i.e. the vector $(1,3^j)$.

---

## 3. Task 2: the Subspace consequence, re-derived

### Theorem S. PROVED (mod ST)
For every $\varepsilon>0$ there is an ineffective $K_0(\varepsilon)$ with the following property. For all $o\ge0$, all $K\ge1$, and all $(x,y)\in\Lambda(3^o,K)$ with
$$x\ne0,\qquad y\ne0,\qquad x\ne3^oy,$$
we have
$$\lvert xy\rvert\ \ge\ 2^{K-K_0(\varepsilon)}\,H^{-\varepsilon},\qquad H:=\max(3^o\lvert y\rvert,\lvert x\rvert).$$

**Correction 1 to LIT_LATTICE3 §2.2: the hypothesis $x\ne0$ is needed.** $(0,2^K)\in\Lambda(3^o,K)$ has $xy=0$. In the gcd step it reduces to $(0,\pm1)$ at a level $K-v\le0$, where "both odd" fails. In every application $x,y\ne0$: $\eta$ is odd, and $r\equiv3^{-j}\eta$ is odd. In continued-fraction terms the excluded vectors are the two endpoints of the expansion, so this is harmless.

**Proof.**

1. **gcd reduction.**
   - Let $g=\gcd(x,y)$, $v=v_2(g)$ and $(x',y')=(x,y)/g$.
   - Dividing by the odd part of $g$ is invertible mod $2^K$, and dividing by $2^v$ drops the modulus. So $(x',y')\in\Lambda(3^o,K-v)$.
   - It is non-exact, and $x',y'\ne0$.
   - If $K-v\le0$: $\lvert xy\rvert=g^2\lvert x'y'\rvert\ge2^{2v}\ge2^{K}\ge2^{K-K_0}H^{-\varepsilon}$, using $\lvert x'y'\rvert\ge1$ and $H\ge1$.
   - If $K':=K-v\ge1$ and the claim holds at level $K'$: $\lvert xy\rvert=g^2\lvert x'y'\rvert\ge2^{2v}2^{K-v-K_0}H'^{-\varepsilon}\ge2^{K-K_0}H^{-\varepsilon}$, since $H'=H/g\le H$.
   - So assume $\gcd(x,y)=1$ and $K\ge1$. Then $x\equiv3^oy\pmod2$ and coprimality force **$x$ and $y$ both odd**. ✔

2. **The 3-part.**
   - Write $3^oy-x=k2^K$ with $k\ne0$.
   - $\gcd(3^oy,x)=\gcd(3^o,x)=3^e$ with **$e=\min(o,v_3(x))$**. This is correction 2: LIT_LATTICE3 writes $e=v_3(x)\le o$, which can fail when $v_3(x)>o$.
   - Set $A=3^{o-e}y$ and $B=x/3^e$.
   - **Primitive:** if $e=v_3(x)$, then $3\nmid B$ and $\gcd(y,B)\mid\gcd(y,x)=1$. If $e=o<v_3(x)$, then $A=y$ and $\gcd(y,x/3^o)=1$. ✔
   - $A-B=k2^K/3^e\in\mathbb Z\setminus\{0\}$, and $H(A,B)\le H$. ✔

3. **Forms.** Take $S=\{\infty,2,3\}$. The forms are **fixed, independent of $o$, $K$, $e$.**
   - At $\infty$: $X_1$ and $X_2$. Product $=\lvert xy\rvert\,3^{o-2e}$.
   - At $2$: $X_1-X_2$ and $X_2$, which are independent. Product $=\lvert k2^K3^{-e}\rvert_2\cdot\lvert B\rvert_2\le2^{-K}$, since $B$ is odd.
   - At $3$: $X_1$ and $X_2$. Product $\le\lvert A\rvert_3\le3^{-(o-e)}$, using $\lvert B\rvert_3\le1$.
   - Total: $\le\lvert xy\rvert\,3^{-e}2^{-K}\le\lvert xy\rvert2^{-K}$. ✔
   - The 3-adic place is essential: without it the archimedean product carries $3^{o}$.

4. **Apply ST.**
   - If $\lvert xy\rvert<2^KH(A,B)^{-\varepsilon}$, then the product is $<H(A,B)^{-\varepsilon}$, so $(A,B)$ lies on one of finitely many lines $\ell_1,\dots,\ell_t$. These depend only on $\varepsilon$, because the forms are fixed.
   - Since $(A,B)$ is primitive, $(A,B)=\pm P_i$, which fixes $A-B=\pm D_i$.
   - If $D_i=0$ (the line $A=B$), then $x=3^oy$. This is excluded: **the exact line is the only exceptional line that survives for large $K$.**
   - The axis lines are impossible, since $A,B\ne0$.
   - Otherwise $2^K\mid3^e(A-B)$, so $v_2(D_i)\ge K$ and $K\le K_1:=\max_i\log_2\lvert D_i\rvert$.

5. **Conclude.**
   - For $K>K_1$ the claim holds with $K_0=0$.
   - For $K\le K_1$ it holds with $K_0=K_1$, since $\lvert xy\rvert\ge1$.
   - $K_0=K_1(\varepsilon)$ is **ineffective**: the $D_i$ are heights of lines that cannot be computed. ∎

**Uniformity.** The bound is uniform in $o$ and $K$, so no union bound over the $O(lm)$ lattices is needed. Applied to $\Lambda(3^{-j},2^{2m})$ through the coordinate swap, it reads
$$\lvert xy\rvert\ge2^{2m-K_0}\max(3^j\lvert x\rvert,\lvert y\rvert)^{-\varepsilon},$$
where $(1,3^j)$ is the exact vector.

### Is the $H^{-\varepsilon}$ factor harmless when $o\approx l$ and $K\approx2m$? PROVED
For the vectors that matter, $\lvert x\rvert,\lvert y\rvert\le2^K$ with $K\le l+m$, and $o\le l$. So
$$\log_2H\le l\log_23+K\le2.585\,l+m .$$
Hence:
- the maximum imbalance satisfies $\log_2(2^K/\lvert xy\rvert)\le K_0(\varepsilon)+\varepsilon(2.585l+m)$;
- given $c'>0$ and $m\le c_{\max}l$, choose $\varepsilon=c'/(2(2.585+c_{\max}))$;
- then the imbalance is $\le K_0+c'l/2<c'l$ for $l>2K_0(\varepsilon)/c'$.

**Caveat.** The loss is $O(\varepsilon l)$, **not $O(\varepsilon K)$ or $O(\varepsilon m)$**, because of the $3^{\varepsilon o}$ factor. This is harmless only because $m$ is linear in $l$.
- If a later step needed a partial-quotient bound $2^{c''m}$ with $m=o(l)$ (for example $m\asymp\log l$), the 3-part would dominate and this argument would fail.
- That regime is not the target.

---

## 4. Task 3: Subspace ⇒ LB_exp

### 4.1 LB_exp, both forms. PROVED (mod ST), ineffective
- By §2, every non-endpoint convergent $(x_n,q_n)$ of $(3^{\pm j}\bmod2^K)/2^K$, other than the exact one, has
$$A_{n+1}\le2^K/\lvert x_nq_n\rvert\le2^{K_0}H^{\varepsilon}<2^{c'l}\quad\text{for }l\ge l_0 .$$
- This covers **all** scales, not only $y\in[2^{K/4},2^{3K/4}]$.
- It covers all $j\le l$ and $K\le l+m$ at once.

### 4.2 (a) Is $c'$ small enough for the budgets? PROVED (arithmetic)
- **COLL.5 form.**
  - Damage needs excess $E\approx(1-2.66c)l$, which is linear and positive for $c<0.376$.
  - Subspace caps the non-exact excess at $\varepsilon'l$, for any $\varepsilon'>0$.
  - So the single-triangle lattice count of COLL.5 reduces to the exact family only, for $l\ge l_0$. ✔
- **(A1) form.**
  - The Beatty discrepancy of $C\mapsto\mathrm{top}(\alpha C\bmod2^{2m})$, over an interval of length $L$, is $\ll\sum_{q_i\le L}\min(A_{i+1},L/q_i)$ by the Ostrowski expansion.
  - With every non-exact $A_{i+1}<2^{c'l}$ and at most $O(m)$ convergents, the non-exact part is $\le O(m)\,2^{c'l}$. So (A) loses $2^{c'l}$ rather than poly($l$).
  - The budget (COLL-B.5) is:
    - $\varepsilon_{\rm coll}\le C m^4\mathrm{poly}(l)\cdot\beta_{**}^2\cdot(A)$, with (A) $\le\mathrm{poly}\cdot2^{c'l}\cdot2^{0.0957m}$;
    - the need is $2^{-0.1001m}Q_l^{-2}$.
  - So (B**) must hold at $\beta_{**}\le2^{-0.0979m-c'l/2}/\mathrm{poly}$.
  - **This is a requirement on (B**), not a failure.** With $m=cl$ and $c'\ll c$ it is the rate $0.0979+c'/(2c)$, an arbitrarily small increase.
  - Equivalently: the "(A) at poly loss is necessary" statement of COLL-S.3 relaxes to "(A) at $2^{o(m)}$ loss". The proof is the same arithmetic as COLL-S.3. Both the $2^{0.55m}$ objection and the Parseval-cap objection apply only at a loss of $2^{\Theta(m)}$ with a large constant. ✔
- **Caveat.** ~~(A) also needs (A2), the real-scale density of $C_s$, and the composed-Beatty fibre bound (COLL-S.5 #2). **Subspace closes (A1) only.**~~ *(AUDIT 11-24: A1 M5, stale tag.)* Superseded by A2_DENSITY: T1 shows only the single lattice $\Lambda(3^{-o},2^{2m})$ enters (no composed Beatty map), and T1–T4 + A2-loc P1 give (A) PROVED (mod ST) with excess $2^{0.2172m}A$.

### 4.3 (b) Ineffectivity. PROVED (as logic)
- $K_0(\varepsilon)$ enters only as $2^{K_0}$, a constant factor in front of a bound with an exponential margin. It is therefore absorbed for $l\ge K_0/\varepsilon$, and the only casualty is the threshold $l_0$, which becomes ineffective.
- **Nowhere in the CF_A budget** (CFA §8: $P(Y=Y')\le2^{-m}(1+O(Q_l^{-2}2^{-0.1m}))$) does a constant have to be explicit for an "all sufficiently large $l$" statement.
- **Where it would matter:**
  - any downstream step that needs CF_A for **every** $l\ge l_*$ with $l_*$ known. Examples: gluing to Thm 1's small-$l$ range, a numerical base case, or an induction in $l$ started at a computed level;
  - any claim of an explicit linear constant $c$.
  - Neither appears in the three files read, but the downstream consumer of CF_A was not checked.
- The effective alternatives lose much more:
  - Bugeaud–Laurent excludes only vectors with $\max(\lvert x\rvert,\lvert y\rvert)<2^{K/(158E^2)}$;
  - Baker's bound is vacuous at this scale (LIT_LATTICE3 §2.3).

### 4.4 (c) The exact lines. PROVED
The exact line is $x=3^oy$; under the swap it is $y=3^jx$, through $(1,3^j)$.
- **Excluded** from Theorem S by hypothesis. It is the only line ST cannot remove (step 4 above).
- **Handled** separately, in each use:
  - **DCB, single triangle:** $\eta=3^{j_0}r$ as integers covers at most $j_0\log_23\le\log_2\lvert\eta\rvert$ positions (Prop 3.2 / WH.8). So $\beta=1$ with no excess. PROVED (in ZU).
  - **(A1), Beatty fibres:** for $\alpha=3^{-k}$ with $3^k<2^{2m}$, the exact convergent has denominator $q_n=3^k$ and a huge partial quotient, $\approx2^{2m}/3^k\ge2^{0.415m}$. Its Ostrowski term is $\le L/q_n$, and $L=\lvert\{C_s\}\text{-interval}\rvert\le3^km/2$. So it contributes $\le m/2$. PROVED.
    - **Note: the naive "discrepancy ≤ Σ partial quotients" would fail here.** The cap uses $L/q_n$, not $A_{n+1}$.
  - **Multiplier $\alpha=3^{-(o_p+k)}$:** in the bulk, $3^{o_p+k}\approx2^{l}>2^{2m}$ for $m\le0.45l$. The exact vector has $\lvert xy\rvert=3^{o}>2^{K}$, so it is not short and needs no treatment.
  - **Multiples $t(1,3^j)$:** these lie on the same line and fall under the same caps.

**Net for task 3. LB_exp: PROVED (mod ST), ineffective, for all large $l$, with no restriction on $c$ beyond linearity.**

---

## 5. Task 4 (re-aimed at (B**) per COLL-B): does Subspace give (B**) at rate $2^{-0.098m}$?

$$\textbf{(B**)}\quad\sup_{\zeta\not\equiv0\,(2^m)}\big\lvert\mathbb E_{p\mid o_p}e(\zeta\,\delta y_p/2^{2m})\big\rvert\le2^{-0.0979m}Q_l^{-1}/\mathrm{poly}(l),\qquad\delta y_p=1+(z_p\gg L')\bmod2^{2m},\ L'=l-m .$$

*(AUDIT 11-24: A1 M1/M5, A2 item 2.)* The rate 0.0979 assumes (A) at its floor. With the (A) actually proved (A2-loc P1, mod ST) and the rigorous budget of CFA Lemma V, the requirement is $2^{-0.1815m}A^{-1/2}Q_l^{-1}/\mathrm{poly}(l)$, **uniformly over $o_p$ in a large-deviation window of width $\sim\sqrt{ml}$** (A3 §4 B.5).

### 5.1 Reduction to the ZU frame. SKETCH, by transcription of Lemma 2.2 and Prop 2.4
- Write $\zeta=2^{2m-c}\zeta'$ with $\zeta'$ odd and conductor $2^c$, $c\in(m,2m]$.
- The character then reads bits $[L',L'+c)$ of $z_p$, i.e. it is $\psi$ of the prefix head on $\mathbb Z/2^{N_c}$, $N_c=L'+c\le l+m$, with $L'$ random positions.
- Lemma 2.2 / Prop 2.4 (with $l\to L'$ for the Dirichlet kernel and $m\to c$) leave:
  - shells $\lvert\eta\rvert\le2^{c+t_0}$;
  - a remainder $\ll(Q\,\mathbb P(o_p))^{-1/2}2^{-0.332t_0}$, which is $\le2^{-0.098m}$ for $t_0\ge0.3m+O(\log l)$. This needs $t_0\le L'$, fine for $m\le l/2$.
  - *(AUDIT 11-24: A1 M2, CORRECTABLE.)* $t_0$ is tied to the rate: $t_0=\text{rate}\cdot m/0.332$. At the current rate 0.1815, $t_0\approx0.547m$, and $t_0\le L'$ needs $m\le0.646\,l$ (arithmetic).
- So the frequencies that matter have $\log_2\lvert\eta\rvert\le$ ~~$2.3m$~~ $Hm$ with $H=2+\text{rate}/0.332$ (**2.547 at rate 0.1815**; 2.295 ≈ 2.3 at 0.0979) *(AUDIT 11-24: A1 M2)*, **pointwise in ζ** (shell $-1$ is ~~a single $\eta$~~ **two representatives, $\xi'$ and $\xi'-2^m$** *(AUDIT 11-24: A4 §5, wording; ZU_DECAY_CHECK §2.2)*, so this is a sup problem).

### 5.2 What Subspace gives: single-triangle coverage at every conductor. PROVED (mod ST, and mod the ZU single-triangle reduction WH.8)
- A black triangle with corner $(a_0,j_0)$ gives $(\eta,r)\in\Lambda(3^{j_0},K)$, with $K=N_c-a_0\le l+m$ and $j_0\le o_p\le l$.
- Then:
  - non-exact (Theorem S): coverage $\le\log_2\lvert\eta\rvert+2\log_2T+\log_2\varepsilon_{\rm col}\le\log_2\lvert\eta\rvert+K_0+\varepsilon(2.585l+m)$;
  - exact: coverage $\le\log_2\lvert\eta\rvert$ (Prop 3.2).
- This holds **uniformly over all conductors $c\in(m,2m]$ and all ζ**, because Theorem S is pointwise and uniform in $(o,K)$.
- **The sup-over-ξ obstruction of WH.8 (shell −1) is therefore gone for single triangles.** That is a real gain over the averaged route.

**The $O(\varepsilon l)$ loss is harmless for the 0.098 rate. PROVED (arithmetic, given the rest).**
- Suppose DCB held as coverage $\le\beta\log_2\lvert\eta\rvert+C_0R+\varepsilon l+O(\log l)$.
- Then the white visits number $\ge L'-\beta(2.3m)-\varepsilon l-O(\log l)\ge l-(1+2.3\beta)m-\varepsilon l$.
- WH.7 then gives a decay of $2^{-\delta(l-(1+2.3\beta)m-\varepsilon l)}$.
- Asking for this to be $\le2^{-0.098m}$ gives the range
$$m\le\frac{\delta(1-\varepsilon)}{0.098+\delta(1+2.3\beta)}\,l .$$
- **Comment.** With WH's $\delta$, which is astronomically small ($\varepsilon_{\rm col}\le e^{-29}$, $\gamma=\pi^2\varepsilon_{\rm col}^2/2$), the linear constant is tiny but positive. The $\varepsilon l$ term only multiplies it by $(1-\varepsilon)$.
- **So the rate survives the Subspace loss.** The rate is not what binds.

### 5.3 What Subspace does not give: the chain case
DCB counts **all** triangles that a path crosses. Write $c_i$ for the coverage of triangle $i$ (with $K_i$ decreasing and $j_i$ increasing along the path), $h=\log_2\lvert\eta\rvert$, and $\rho_i=\log_2\lvert r_i\rvert$.

**(i) Pairwise 2-D Subspace provably does not suffice. PROVED (as a statement about these constraints).**
- The 2-D facts available are:
  - $c_i\le h+\varepsilon l$, for each $i$;
  - $\rho_i+\rho_{i'}\ge K_{i'}-\varepsilon l$, from $(r_i,r_{i'})\in\Lambda(3^{j_{i'}-j_i},K_{i'})$ when non-exact;
  - the geometry, $c_i\le K_i-K_{i'}$.
- The assignment $\rho_i=K_i-h$, $\rho_{i'}=K_{i'}-h$ with $K_i\ge2h$ satisfies all of them, yet gives $c_i+c_{i'}=2h$.
- So two disjoint triangles, each covering $\log\lvert\eta\rvert$, are **not excluded by any combination of 2-D bounds**.
- Excluding them needs the 3-variable coincidence: $\eta$ must be the first coordinate of balanced vectors in two different lattices at once.

**(ii) Bounded number of triangles: $(R+1)$-dimensional Subspace. SKETCH.**
- Variables $(\eta,3^{j_1}r_1,\dots,3^{j_R}r_R)$, with fixed forms:
  - at $\infty$: the coordinates;
  - at 2: $X_0$ and $X_0-X_i$;
  - at 3: the coordinates.
- Then $\sum_ic_i>h+\varepsilon\log H$ puts the point in finitely many fixed hyperplanes $a_0\eta+\sum_ib_i3^{j_i}r_i=0$.
- Each hyperplane then needs a recursive (Evertse-style) analysis of degenerate subsums.
  - Exact relations ($\eta=3^{j}r$, and $r_i=3^{j_{i'}-j_i}r_{i'}$, which merges triangles) are geometrically capped.
  - Other relations force $v_2$ of a fixed nonzero integer to be at least $K_i$, so $K$ is bounded.
- **Not written out.** In particular, restricting a product of $R+1$ forms to a hyperplane does not automatically give the inequality needed in lower dimension. A lower bound for the dropped form is required, as in the S-unit equation proofs.
- If it works, it handles the "big" triangles: those of size $\ge\theta l$ number $\le1/\theta$ on one path, so the dimension is bounded.

**(iii) Small triangles: handled probabilistically. SKETCH (inherits WH.5's $\kappa_h$).**
- Triangles of size $\le S$, for a fixed constant $S$, cover $\le S\cdot R_{\rm small}$.
- WH.6 gives $\ge\varepsilon'R/2$ white hits at exits.
- So hits $\gtrsim\varepsilon'\cdot\text{cov}_{\rm small}/S$, which is linear.

**(iv) Medium triangles: GAP.**
- These have sizes in $[S,\theta l]$ (for example $\asymp\sqrt l$), and there can be $R\to\infty$ of them.
- The exits give only $R=o(l)$ hits.
- The joint arithmetic bound would need Subspace in unbounded dimension $R+1$. The number of exceptional subspaces, and the ineffective $K_0$, depend on the dimension, so the bound is not uniform.
- **This is DCB-chain (WH.8 "several triangles", COLL.5 "joint lattice count"), and Subspace does not reach it.**
- No tool I know gives a dimension-uniform version: quantitative Subspace counts subspaces, with a count growing super-exponentially in $n$ [M].

**Also outside Subspace's reach for (B**).**
- The WH.5 $h$-transform constant $\kappa_h$ (SKETCH in ZU).
- The $o_p$-tail and normalisation constants (COLL-B.6 #2).

### 5.4 Answer to task 4
- **Single-triangle coverage control: yes**, at every conductor in $(2^m,2^{2m}]$, pointwise in ζ, with an $O(\varepsilon l)$ loss that the $2^{-0.098m}$ rate absorbs for $m=cl$, $\varepsilon\ll c$.
- **Multi-triangle (chain) control: no.**
  - It is not given by 2-D Subspace, provably (5.3 i).
  - Bounded-$R$ Subspace is SKETCH (5.3 ii).
  - Unbounded $R$ (medium triangles) is a **GAP** (5.3 iv).
- **Hence (B**) does not follow.**

---

## 6. Conclusion

**LB_exp PROVED (ineffective; mod the p-adic Subspace Theorem = Ridout for $n=2$); (B**) needs DCB-chain. GAP at "joint coverage bound for unboundedly many medium black triangles" (WH.8 several-triangle / COLL.5 joint lattice count).**

What this moves:
- (A1) is closed. ~~(A) still needs (A2) and the composed-Beatty fibre step.~~ *(AUDIT 11-24: A1 M5 — stale; (A) is PROVED (mod ST) with excess $2^{0.2172m}A$, A2_DENSITY T1–T4 + A2-loc P1.)*
- The single-triangle half of DCB is closed in **sup** form (shell $-1$ included).
- The remaining arithmetic for COLL is exactly the chain bound~~, plus (A2)~~. *(AUDIT 11-24: A1 M5, L10 — (A2) is no longer needed; the open input is DCB_κ, `DCB_KAPPA_2026_11_24.md`, whose structured part is the chain bound.)*

**Next build that forces a decision.** Write the $R=2$ case of 5.3(ii) in full: the 3-D Subspace argument plus the hyperplane recursion.
- If it closes, the bounded-$R$ case follows by the same induction. The decision then reduces to whether medium triangles can be made rare enough probabilistically, i.e. a tail for the number of medium triangles met, or genuinely need dimension-uniform arithmetic.
- If it fails at the recursion step, the chain bound needs a non-Subspace tool.

---

## 7. Red team: my three weakest points

1. **The ST statement is [V-sec].**
   - I read it in Bilu's survey (Thm 2.3, paraphrased through the HTML fetch), not in Schlickewei 1977 or Schmidt LNM 1467.
   - The normalisation ($p$-adic absolute values with $\lvert p\rvert_p=p^{-1}$, sup norm at $\infty$, $x\in\mathbb Z^n$) matches what Theorem S uses.
   - I did not see a primary source that states the $n=2$ rational-target case as "Ridout". Bilu's §2.1 remark supports it.
2. **(A1) ⇒ fibre bound via Ostrowski.**
   - The discrepancy bound $\sum_{q_i\le L}\min(A_{i+1},L/q_i)$ is standard for $\{n\alpha\}$ [M]. The exact-convergent cap rests on it.
   - The *composed* map of COLL-S.4 (two Beatty maps) is not covered here. Subspace bounds the partial quotients of each multiplier, but the composition's fibres are COLL-S's unproved step. *(AUDIT 11-24: A1 M5 — resolved: A2_DENSITY T1 shows the composition never enters.)*
3. **5.3(i) is a "these constraints do not suffice" claim, and 5.3(iv) a GAP label.**
   - I did not construct an actual $\eta$ with two disjoint full-length triangles. The real 3-variable arithmetic may forbid it, and the bounded-$R$ SKETCH predicts that it does.
   - The medium-triangle gap could also close probabilistically if one proves an exponential tail for the number of medium triangles a path meets. That is again arithmetic about η, so I doubt it, but I did not rule it out.
   - Also, (B**)'s final rate depends on WH's tiny $\delta$, so any range obtained this way has a very small linear constant. That is not a gap, but it means the data range (0.405 l) is not what this route would prove.

**Sources.**
- Bilu, *The many faces of the Subspace Theorem*, arXiv 0907.2098 (HTML), Thm 2.3, Thm 2.3′, §2.1 (Ridout): https://arxiv.org/html/0907.2098v1
- Evertse–Schlickewei, *The Absolute Subspace Theorem* (not read; for the quantitative count): https://pub.math.leidenuniv.nl/%7Eevertsejh/98-absolute.pdf
- Evertse, slides (not read): https://math.leidenuniv.nl/~evertsejh/11-tossa.pdf
- *On the Quantitative Subspace Theorem*, arXiv 1008.2268 (not read): https://arxiv.org/pdf/1008.2268

---

## 8. The R = 2 chain case in full (added 2026-11-24, later; the author's go on the build)

**Scope.** Pen and paper only; no compute.

**Setting.** The frame is (B**) after §5.1:
- conductor $2^c$, $c\in(m,2m]$;
- $N_c=L'+c$;
- $\eta$ odd, with $h:=\log_2\lvert\eta\rvert\le c+t_0\le2.3m$;
- a ballot path in the box $a\in[0,L')$.

**Triangles.** A black triangle $i$ has corner $(a_i,j_i)$, with:
- $K_i:=N_c-a_i$;
- $r_i:=\eta3^{-j_i}\bmod2^{K_i}$ (centred, odd);
- $\rho_i:=\log_2\lvert r_i\rvert$;
- $u_i:=3^{j_i}r_i\in\mathbb Z$.

So $u_i\equiv\eta\pmod{2^{K_i}}$. The path meets triangle 1 before triangle 2, ~~so $a_1<a_2$, i.e. $K_1>K_2$.~~ *(AUDIT 11-24: A4 §5, CORRECTABLE — the ordering is not justified: the walk enters triangles through the floor as well as the left wall (§9.2), so a triangle met later can have $a_2<a_1$, i.e. $K_1<K_2$. Nothing below may assume $K_1>K_2$ or $j_1<j_2$; the fix is in (E3).)* Also, per A1 M2, $h\le Hm$ with $H=2.547$ at the current rate, not $2.3m$.

**Facts used (all PROVED in ZU or above).**
- **(F1)** The path coverage $c_i$ of triangle $i$ is at most its $a$-extent: $c_i\le K_i-\rho_i+\log_2\varepsilon_{\rm col}\le K_i-\rho_i$ (WH.8).
- ~~**(F2)** The path positions in triangle 1 lie in $[a_1,a_2)$, so $c_1\le K_1-K_2$.~~ *(AUDIT 11-24: A4 §5, CORRECTABLE — (F2) is unjustified: with $a_1<a_2$, $j_1<j_2$ the path can sit in Δ₁ at $a\ge a_2$ (WH_CONSTANTS red team 1), and with floor entry $a_2<a_1$ is possible. (F2) is no longer used; (E3) uses the span bound instead.)*
- **(F3)** **Roof cap.** The ballot path has $j(a)\ge a/\log_23$, so it leaves triangle $i$ by the time $a=j_i\log_23$. Hence $c_i\le j_i\log_23-a_i$ (Prop 3.2 geometry).
- **(F4)** $K_i>c>m$, since $a_i<L'$. **So any conclusion "$K_i\le C(\varepsilon)$" is impossible once $m>C(\varepsilon)$.**
- **(F5)** Theorem S (§3), at any level.
- **(F6)** $\log_2H\le\log_2\max(\lvert\eta\rvert,3^{j_i}\lvert r_i\rvert)\le2.585l+m$.

### 8.1 Joint linear-form system. PROVED (mod ST)

**Variables.** $X=(X_0,X_1,X_2)=(\eta,u_1,u_2)/g$, where $g=\gcd(\eta,u_1,u_2)$ is odd. Let $g'$ be the prime-to-3 part of $g$.

**Forms**, all **fixed** and independent of every parameter. Each set is linearly independent.

| place | forms | value at $X$ |
|---|---|---|
| $\infty$ | $X_0,X_1,X_2$ | $\lvert\eta r_1r_2\rvert3^{j_1+j_2}/g^3$ |
| $2$ | $X_0,\ X_1-X_0,\ X_2-X_0$ | $\le1\cdot2^{-K_1}\cdot2^{-K_2}$ ($\eta$ odd; $g$ odd) |
| $3$ | $X_0,X_1,X_2$ | $\le3^{-j_1-j_2}\cdot3^{3v_3(g)}$ |

- The product is $\le\lvert\eta r_1r_2\rvert\,2^{-K_1-K_2}/g'^3\le\lvert\eta r_1r_2\rvert\,2^{-K_1-K_2}$.
- By (F1), $c_1+c_2\le K_1+K_2-\rho_1-\rho_2$.
- So if $c_1+c_2>h+\varepsilon\log_2H$, then the product is $<H^{-\varepsilon}\le H(X)^{-\varepsilon}$.
- ST then puts $X$ in one of finitely many planes $P_\alpha:\ \alpha_0X_0+\alpha_1X_1+\alpha_2X_2=0$, with $\alpha\in\mathbb Z^3$ primitive and depending only on $\varepsilon$. Let $C(\varepsilon):=\max_\alpha\log_2(1+\sum\lvert\alpha_i\rvert)$.

**Generic case (off every plane):** $c_1+c_2\le h+\varepsilon\log_2H$. ✔

### 8.2 Exceptional planes: the recursion. PROVED (mod ST)

On $P_\alpha$ we have $\alpha_0\eta+\alpha_1u_1+\alpha_2u_2=0$ (after multiplying by $g$).

**Step 1: reduce mod $2^{K_2}$** *(AUDIT 11-24: A4 §5 — read $2^{\min(K_1,K_2)}$; the step does not need $K_1>K_2$)*.
- Since $u_1\equiv u_2\equiv\eta$, we get $(\alpha_0+\alpha_1+\alpha_2)\eta\equiv0$, with $\eta$ odd.
- If $\Sigma\alpha\ne0$, then $\min K_i\le C(\varepsilon)$. **This is impossible by (F4).**
- So $\Sigma\alpha=0$, and the relation becomes
$$\alpha_1(u_1-\eta)+\alpha_2(u_2-\eta)=0. \tag{$\ast$}$$

**Step 2: the cases of $(\ast)$.**
- **(E1) $\alpha_2=0$.** Then $u_1=\eta$: **triangle 1 is exact**, $\eta=3^{j_1}r_1$ in $\mathbb Z$.
  - Triangle 2 gives $3^{j_2}r_2\equiv3^{j_1}r_1\pmod{2^{K_2}}$, i.e. $(r_1,r_2)\in\Lambda(3^{d},K_2)$ with $d=j_2-j_1>0$, in the orientation $r_1\equiv3^dr_2$. *(AUDIT 11-24: A4 §5 — VERIFIED with either sign of $d$; Theorem S applies in either orientation, so $j_1<j_2$ is not needed.)*
  - **Non-exact pair.** Theorem S gives $\rho_1+\rho_2\ge K_2-K_0-\varepsilon\log H$. So $c_2\le K_2-\rho_2\le\rho_1+\varepsilon\log H+K_0$. By (F3), $c_1\le j_1\log_23=h-\rho_1$. **Sum $\le h+\varepsilon\log H+K_0$.** ✔
  - **Exact pair** ($r_1=3^dr_2$). Then $\eta=3^{j_2}r_2$ too: a nested ×3 arc. By (F3), $c_1+c_2\le j_2\log_23-a_1\le h-\rho_2\le h$. ✔
- **(E2) $\alpha_1=0$.** Then $u_2=\eta$: **triangle 2 is exact**.
  - Triangle 1 gives $(r_1,r_2)\in\Lambda(3^d,K_1)$. If non-exact, $\rho_1+\rho_2\ge K_1-K_0-\varepsilon\log H$.
  - So $c_1\le K_1-\rho_1\le\rho_2+\varepsilon\log H+K_0$, and $c_2\le j_2\log_23-a_2\le h-\rho_2$.
  - **Sum $\le h+\varepsilon\log H+K_0$.** The exact-pair case is as in (E1). ✔
- **(E3) $\alpha_1\alpha_2\ne0$: the lift.**
  - From $(\ast)$, $u_2-\eta=\lambda(u_1-\eta)$ with $\lambda=-\alpha_1/\alpha_2$.
  - So $v_2(u_2-\eta)\ge K_1-v_2(\alpha_2)\ge K_1':=K_1-C(\varepsilon)$.
  - **Triangle 2's congruence lifts to triangle 1's level:** $\eta\equiv3^{j_2}r_2\pmod{2^{K_1'}}$, i.e. $(\eta,r_2)\in\Lambda(3^{j_2},K_1')$.
  - If non-exact, Theorem S at level $K_1'$ gives $\rho_2\ge K_1'-h-\varepsilon\log H-K_0$.
  - ~~Then (F1) and (F2) give~~
  ~~$$c_1+c_2\le(K_1-K_2)+(K_2-\rho_2)\le h+\varepsilon\log H+K_0+C(\varepsilon). \ ✔$$~~
  - ~~If exact ($\eta=u_2$), this is (E2).~~
  - The "merge" relation $u_1=u_2$ is the case $\alpha_0=0$, $\lambda=1$, and is included here.

  **(E3) corrected: the span fix.** *(AUDIT 11-24: A4 §5, R2 CORRECTABLE → VERIFIED (mod ST) after this fix. The struck lines used (F2) and $K_1>K_2$, which are unjustified.)* Put $K_{\max}=\max(K_1,K_2)$ and $C=C(\varepsilon)$.
  1. From $(\ast)$ with $\alpha_1\alpha_2\ne0$: $v_2(u_i-\eta)\ge K_{\max}-C$ for **both** $i$ (each $u_i-\eta$ is a bounded rational multiple of the other, and $v_2(u_i-\eta)\ge K_i$).
  2. If either $u_i=\eta$, then by $(\ast)$ both are exact, and the total is $\le j_{\max}\log_23\le h$ (span argument of (E1), exact pair).
  3. Otherwise Theorem S at level $K_{\max}-C$ gives $\rho_i\ge K_{\max}-C-h-K_0-\varepsilon\log H$ for both $i$.
  4. **Span bound.** Path positions in $\Delta_i$ satisfy $a_i\le a<N_c-\rho_i$ (by (F1)). So all path positions in $\Delta_1\cup\Delta_2$ lie in $[\min a_i,\ N_c-\min\rho_i)$, and since the triangles are disjoint,
  $$c_1+c_2\le K_{\max}-\min_i\rho_i\le h+\varepsilon\log H+K_0+C(\varepsilon). \ ✔$$
  No ordering assumption is used.

**Theorem R2. PROVED (mod ST)** *(AUDIT 11-24: A4 §5 — CORRECTABLE as first written ((F2)/ordering unjustified); VERIFIED (mod ST) after the (E3) span fix above. It then holds for every colour threshold ε_col < 1/2, via (F1) and WH_CONSTANTS T1, and it does not use separation.)*. For every $\varepsilon>0$ there is an ineffective $C_2(\varepsilon)$ such that, for $m>C_2(\varepsilon)$, every odd η, every conductor $c\in(m,2m]$, and any two black triangles met ~~in order~~ *(in either order)* by a ballot path,
$$c_1+c_2\le\log_2\lvert\eta\rvert+2\varepsilon\log_2H+C_2(\varepsilon)\le\log_2\lvert\eta\rvert+2\varepsilon(2.585l+m)+C_2(\varepsilon).$$
The factor 2 counts the two Subspace applications in (E3).

### 8.3 Task 2: can an η with two full-length triangles be built? PROVED: no, for $l\ge l_0$

- The candidate from §5.3(i) needs $\rho_i=K_i-h$, so that $c_1=c_2=h$.
- Then $\lvert\eta r_1r_2\rvert=2^{K_1+K_2-h}<2^{K_1+K_2}H^{-\varepsilon}$, since $h\ge m\gg\varepsilon\log H$ when $\varepsilon\ll c$.
- By 8.1 it lies on an exceptional plane, and by 8.2 each plane caps the sum at $h+O(\varepsilon l)$.
- **So it does not exist once $l\ge l_0(\varepsilon)$.**
- **Explicit failed attempt.** $\eta=3^{j_1}-2^{K_1}$ gives triangle 1 with $r_1=1$ and coverage $\approx h$ (Rhin). A second triangle would need $r_2\equiv3^{-(j_2-j_1)}\pmod{2^{K_2}}$ to be small. That is the vector $(1,r_2)$ of $\Lambda(3^{d},K_2)$, which is non-exact, so Theorem S forces $c_2\le K_0+\varepsilon\log H$. This is consistent with the theorem.
- **§5.3(i) stands only as stated**: 2-D constraints alone cannot exclude the configuration. The 3-D argument does exclude it. Red-team point 3 of §7 is resolved.

### 8.4 Bounded R: the induction. PROVED (mod ST) in structure; constants SKETCH

**Claim.** For triangles $1..R$ met in order ($K_1>\dots>K_R$):
$$\sum_ic_i\le h+R\,\varepsilon\log H+C_R(\varepsilon) .$$

**Induction on $R$.** The base case $R=1$ is §5.2.
1. **Joint system.** Variables $(\eta,u_1,\dots,u_R)/g$. Forms: the coordinates at $\infty$ and at 3; $X_0$ and $X_i-X_0$ at 2. The product is $\le\lvert\eta\prod r_i\rvert2^{-\sum K_i}$.
   - Off the exceptional hyperplanes: $\sum c_i\le h+\varepsilon\log H$.
   - The hyperplanes depend only on $(R,\varepsilon)$.
2. **On a hyperplane $\sum\alpha_iX_i=0$.**
   - Reducing mod $2^{K_R}$ forces $\sum\alpha=0$ (by F4). So $\sum_{i\ge1}\alpha_i(u_i-\eta)=0$.
   - Let $i^*$ be the largest index with $\alpha_{i^*}\ne0$, and $i'$ the largest index $<i^*$ with $\alpha_{i'}\ne0$.
   - **If $i'$ does not exist:** $u_{i^*}=\eta$, so triangle $i^*$ is exact.
     - Drop $X_{i^*}$, and use $\lvert\eta\rvert_3=3^{-j_{i^*}}\lvert r_{i^*}\rvert_3$ in the 3-adic factor. The base is then effectively $r_{i^*}$, of height $\rho_{i^*}$.
     - Apply the $(R-1)$ case to the other triangles with $h$ replaced by $\rho_{i^*}$, and add (F3), $c_{i^*}\le h-\rho_{i^*}$.
   - **Otherwise: lift.**
     - $v_2(u_{i^*}-\eta)\ge K_{i'}-C$.
     - Merge triangles $i',\dots,i^*$ into one object with level $K'=K_{i'}-C$ and residue $r_{i^*}$.
     - Its coverage is $\le(K_{i'}-K_{i^*})+(K_{i^*}-\rho_{i^*})+C=K'-\rho_{i^*}+2C$, which is the single-triangle form.
     - The system now has at most $R-1$ objects, still strictly ordered in $K$. Apply the $(R-1)$ case.
   - *(AUDIT 11-24: A4 §5, CORRECTABLE — same ordering dependence as R2's (E3): "$K_1>\dots>K_R$", "$(K_{i'}-K_{i^*})$" and "strictly ordered in $K$" are not justified, since triangles can be entered through the floor. Apply the same span fix as in (E3): bound the merged object's coverage by the span of its triangles' path positions, $[\min a_i,\,N_c-\min\rho_i)$, instead of by $(K_{i'}-K_{i^*})$. The write-out for $R\ge3$ is not done; status stays **SKETCH**.)*
3. **Losses.** Each level loses $\varepsilon\log H+C(R,\varepsilon)$, giving the stated bound.

**Status.** The structure is complete. The constants $C_R$ are ineffective and not tracked, and the exact-case base change for $R\ge3$ is compressed. **SKETCH for the bookkeeping, PROVED for $R=2$.**

**Where uniformity is lost.**
- $C_R(\varepsilon)$ and the hyperplane sets depend on the dimension $R+1$, and ST gives no control of that dependence. The quantitative version bounds the number of subspaces, super-exponentially in $R$ [M], but never their heights.
- The loss $R\varepsilon\log H$ is fine only if $R\varepsilon\ll c$.
- **So the method closes exactly for $R\le R_0$ fixed.**
- Triangles of size $\ge\sigma l$ number at most $1/\sigma$ on a path, so they are covered.
- **Medium triangles, of size in $[S,\sigma l]$ with $S$ fixed, can number $\asymp h/S\to\infty$. This is the GAP.**

### 8.5 Task 3: can grouping or pigeonhole avoid unbounded dimension? Not with these tools. PROVED (as statements about the methods)

1. **Super-triangles (size-weighted merging).**
   - Merging consecutive triangles $i..i''$ into one object keeps only the last triangle's arithmetic, $u_{i''}\equiv\eta$.
   - The inner ones are counted geometrically, by their $a$-range $K_i-K_{i''}$.
   - That bound is the trivial one (coverage ≤ length of the stretch), so merging gains nothing.
   - The lift in §8.4 merges **for free** only because a hyperplane relation is present. Generic medium chains have no relation, which is exactly the case where the joint information is needed.
2. **Sub-collections.**
   - The bounded-$R$ bound applies to every $R_0$-subset: any $R_0$ triangles cover $\le h+o(l)$.
   - With medium sizes $\le\sigma l$, $R_0$ of them cover only $R_0\sigma l$, which is below $h$ unless $R_0\ge h/(\sigma l)$. So subsets bound only the large triangles.
   - Many small-medium triangles are never constrained by any fixed-size subset.
3. **Pigeonhole over scales (Alpöge-style).**
   - Cut the path into $B$ windows of length $l/B$.
   - Inside a window the info bound is still $h$, not $l/B$, because η is global. So a window gives a gain only if $h<l/B$.
   - Even then the number of medium triangles in the window is $\asymp(l/B)/S$, still unbounded.
   - So scale-pigeonholing does not reduce the dimension.
4. **Exit hits (WH.6).**
   - These give $\varepsilon'R/2$ hits, linear only if the sizes are $O(1)$.
   - Triangles of size $S\le s\le\sigma l$ with total coverage $\kappa l$ give $\gtrsim\varepsilon'\kappa/\sigma$ hits, a constant. That is not enough.

**What could close it (untested).**
- (a) A **dimension-uniform** subspace-type statement for this specific form system, with fixed shape $X_0$, $X_i-X_0$. It is a "chain" S-unit problem, so a dedicated argument may beat general ST. For example: an induction that applies only 2-D/3-D Subspace to consecutive windows, plus an information inequality across windows. Not found.
- (b) A probabilistic tail bound on the number of medium triangles a meander meets for a fixed η. Such triangles are separated by $\ge\frac1{10}\log\frac1{\varepsilon_{\rm col}}$ and trap the zero-drift walk only from near their floor (WH.9). This is untested and plausibly arithmetic-free.
- (c) Abandon sup for (B**) at shell $-1$ and average. COLL-B shows the threshold must be a genuine character, but the averaging over ζ in shells $t\ge0$ is still available.

**Decision this forces.** Route (B**)-via-DCB needs (a) or (b). Of the two, (b) is the cheaper and does not need new arithmetic.

### 8.6 Task 4: the linear constant of the route. SKETCH (arithmetic on the WH constants)

Grant DCB (β = 1, with an $o(l)$ loss). Then by §5.2 the range is
$$m\le\frac{\delta}{0.0979+3.3\,\delta}\,l .$$
*(AUDIT 11-24: A1 M1/M2 — budget 0.0979 and $H=2.3$ are the floor-case values; the current ones are 0.1815 and $H=2.547$. At ε = O(1) "DCB with $o(l)$ loss" is replaced by DCB_κ (WH_CONSTANTS §5; `DCB_KAPPA_2026_11_24.md`). The recomputed conditional constant is in WH_CONSTANTS §6.2.)*

**The size of δ, from WH's constants.**
- $\varepsilon_{\rm col}\le e^{-29}$ (separation $\ge\sqrt8$, WH.5).
- $\gamma=\pi^2\varepsilon_{\rm col}^2/2\approx4.93\,e^{-58}\approx3.2\times10^{-25}$ per hit (WH.4).
- Hits are $\ge(c_2/2)\cdot(\text{white pair visits})$, with $c_2=0.4657\kappa_h$, and white pair visits are $\approx\frac12$(white positions).
- So the decay rate in bits per white position is $\delta\approx\gamma c_2/(4\ln2)\approx5.4\times10^{-26}\kappa_h$.
- **Hence $c\approx\delta/0.098\approx5.5\times10^{-25}\kappa_h$.**

**Comparison.** Linear, but about 24 orders of magnitude below the data heuristic $0.405l$ (COLL-B.5). Most of the loss comes from $\varepsilon_{\rm col}\le e^{-29}$. Making the separation constant of WH.3 sharp would improve this polynomially in $\varepsilon_{\rm col}$, but not to $O(1)$. The other caps are larger and do not bind: $m\le0.451l$ (COLL.2) and $m\le c'\epsilon^2l$ (the $o_p$ tail).

### 8.7 Red team of §8: my three weakest points

1. **(F3), the roof cap, used in the exact cases.**
   - "$j(a)\ge a/\log_23$" is the ballot condition $v_a\ge0$ in ZU's walk coordinates, $v=j\log_23-a$.
   - I use it for the **prefix** path in (B**). Under COLL.1's conditioning the prefix carries the ballot $H(p)$, so it should hold, but I did not recheck that (B**)'s $\mathbb E_{p\mid o_p}$ keeps the ballot.
   - If not, the exact cases need Prop 3.2's identity instead, which is still a geometric cap, at $\log_2\lvert\eta\rvert$ up to $O(\log l)$.
2. **Reducing a triangle to a congruence.** I treat each black triangle as the single congruence $u_i\equiv\eta\pmod{2^{K_i}}$ with $\lvert r_i\rvert=\varepsilon_{\rm col}e^{-s_i}2^{K_i}$, as in WH.8. Two things in that bridge are by transcription, not rechecked:
   - box truncation at $a=0$ and $j=o$ (corners on the boundary); *(AUDIT 11-24: A4 §1 attempts 1–2 — checked: a truncated cone is still a cone, and the truncated join lies in the box. Closed.)*
   - the "path coverage ≤ a-extent" bound (F1).
   A corner cut by the box could have a smaller effective $K$. I believe (F4) still holds, since $K\ge N_c-L'=c>m$ for every $a<L'$, but I did not recheck it.
3. **§8.4's exact-case base change and §8.5's negative verdicts.**
   - For $R\ge3$, replacing the base by $r_{i^*}$ while other triangles have $j_i>j_{i^*}$ changes the orientation of their lattices. I asserted the same shape without writing it.
   - §8.5 shows only that the grouping ideas I tried fail. It is not an impossibility proof, and route (b), a probabilistic tail for medium triangles, was not attempted.

---

## 9. Medium triangles: route (b), a probabilistic tail (added 2026-11-24, later; the author's go)

**Scope.** Pen and paper only; no compute. I do **not** touch WH's constants (δ, the $e^{-29}$ colour threshold); a parallel work stream (WH_CONSTANTS) handles that.

### 9.0 Outcome
- **Route (b) fails as a probability-only route.**
  - There is a geometric configuration of black triangles (§9.2). It is consistent with everything that has been proved about the black set and with all bounded-$R$ arithmetic. It defeats every tail bound on the walk.
  - **So the medium gap is purely arithmetic**: whether any η realises such a configuration. That is DCB-chain with unboundedly many triangles.
- **Partial facts.**
  - What the budget actually needs (§9.1).
  - What a polynomial tail would buy if it held (§9.3): only $m\lesssim l/\log l$.
  - Why averaging over ζ does not substitute (§9.4).

### 9.1 What the budget needs. PROVED (arithmetic)
- Take $m=cl$. (B**) at $2^{-0.098m}$ needs prefix decay $e^{-\lambda l}$ with $\lambda=0.068c$, where $0.068\approx0.098\ln2$. **Any fixed $\lambda>0$ suffices, after shrinking $c$.**
- Equivalently: off an event of probability $\le e^{-\lambda l}$, the number of white hits must be $\ge\kappa l$, for some fixed $\kappa>0$.
- The hits come from two sources:
  - white visits (WH.7);
  - triangle exits, at least $\varepsilon'R/2$ of them (WH.6, PROVED given WH.5).
- **The bad event is therefore: total black coverage $\ge(1-\kappa)L'$ while $R\le\kappa_1l$.**
- Shrinking $c$ makes $h\le2.3cl$ small, and then every triangle has size $\le h+\varepsilon l=:\sigma l$ with σ small (§5.2).
- The large triangles, of size $\ge\tau l$, have total coverage $\le h+o(l)$ (bounded-$R$ Subspace, §8.4).
- Triangles of size $\le S_0$ cover $\le S_0R\le S_0\kappa_1l$.
- **So the bad event needs medium triangles, of size in $[S_0,\tau l]$, to cover $\ge(1-2\kappa)L'$.**

### 9.2 Zero drift hurts: the staircase witness. PROVED (as a statement about the method)

**Geometry of entry and exit**, in walk coordinates $(a,v)$ with $v=j\log_23-a$ (WH.3).
- A triangle is $\{a\ge a_*,\ v\ge v_\Delta,\ v+a\le J\}$, where $J=j_*\log_23$.
- Along the pair walk $v+a=j\log_23$ never decreases. So the walk **never enters through the roof**. It enters through the left wall, $a=a_*$, at any height in $[v_\Delta,v_\Delta+s/\log2]$, or through the floor.
- It exits through the roof or the floor (WH.5).
- **The catchment of a size-$s$ triangle is its whole left wall, of length $s/\log2$.**
- In Tao's geometry the walk has transverse drift (slope 4 against 3.17). It leaves each triangle through the horizontal side, and a new large triangle catches it only if its corner sits within the exit spread. That is the source of his $1/s'$ (Lemma 7.10).
- **Our zero-drift walk has no such corner bottleneck.**

**White band above a roof. PROVED.**
- Just above the roof, $\theta(a,j_*+1)=(\theta(a,j_*)+t)/3$ with $t\in\{1,2\}$. The case $t=0$ would contradict maximality.
- So $\theta\approx\pm\frac13$, and inductively rows $j_*+1,\dots,j_*+\lfloor\log_3(1/\varepsilon_{\rm col})\rfloor$ are white over the triangle's $a$-range.
- After a roof exit the walk therefore spends $\ge d_1:=\log_3(1/\varepsilon_{\rm col})\cdot\log_23\approx42$ positions white. That is a constant, independent of $s$.

**The staircase.**
- Take triangles $\Delta_k$ of size $s=l^{0.6}$. Put corner $k+1$ at $a_{k+1}=a_k+s/\log2+d_1+O(1)$ and $j_{k+1}$ just above the white band of $\Delta_k$.
- Choose the floors $v_{\Delta_k}\le0$, so each left wall spans heights $[0,s/\log2]$.
- Under the tilted ballot measure the walk has $v_a\le C\sqrt l\ll s$ for all $a$, with probability $1-o(1)$.
- **Consequence:**
  - the walk enters every $\Delta_k$ through its wall;
  - it stays until the roof, i.e. for $s/\log2-v\ge s/\log2-C\sqrt l$ positions;
  - its coverage fraction is $\ge1-O((\sqrt l+d_1)/s)=1-O(l^{-0.1})$;
  - the number of crossings is $R\approx l^{0.4}$.
- **Consistency with what is proved:**
  - disjointness, separation $\ge\frac1{10}\log\frac1{\varepsilon_{\rm col}}$ and the white band hold by construction;
  - every single triangle has size $s=l^{0.6}\le h$;
  - any $R_0$ of them cover $R_0l^{0.6}\le h$ for fixed $R_0$, so §8.4 is satisfied.
- **So no argument that uses only the WH.3 geometry, the walk law, and bounded-$R$ arithmetic can bound medium coverage.** Under this configuration the hits number $O(l^{0.4})$, and the decay is at best $e^{-O(l^{0.4})}$.
- **Whether any η realises a staircase is exactly DCB-chain.** The information count says no once the total coverage exceeds $h$, i.e. for $l^{0.4}\cdot l^{0.6}>2.3cl$, which always holds. But that count is the unproved joint statement.

**Answers to the brief's checks.**
- **Zero drift hurts.** It removes Tao's corner bottleneck.
- **Medium-triangle density for typical η.** Small by the counting heuristic, and consistent with data (coverage about $0.6\log_2\lvert\eta\rvert$, WH.9). But (B**) needs η pointwise (§9.4).

### 9.3 What a polynomial tail would buy. PROVED (conditional computation)
**Grant**, beyond what can be proved (§9.2), that the next triangle met has size $\ge s'$ with probability $\le C/s'$, independently of the past, for sizes in $[S_0,\tau l]$.
- Then the mean size is $\approx C\ln(\tau l/S_0)$.
- So $R\approx L'/(2C\ln l)$ crossings typically cover $L'/2$. That is the **typical** behaviour, not a deviation.
- The hits number $\approx\varepsilon'R\asymp l/\log l$, and the decay is $e^{-\Theta(l/\log l)}$.
- **The (B**) range is then $m\lesssim l/\log l$, not linear.**
- **A linear range needs an exponential tail, $P(\text{size}\ge s')\le e^{-c s'}$.** By §9.2 that cannot hold for the walk in general. It would have to come from arithmetic on η.
- **So a polynomial tail does not suffice, even combined with the white hits.**

### 9.4 Pointwise in ζ, or averaged? PROVED (reduction) + SKETCH
- In COLL-B.3 the prefix enters through $\Psi(a,0)$ and $\Psi(a,-h)$, the latter weighted by $1/\lvert h\rvert$.
- **Harmonic weights over $b$.** These put a fraction about $(\log B)/m$ of the mass on $\lvert b\rvert\le B$. So an exceptional set of $b$ of size $2^{m-x}$ still carries weight $(m-x)/m$, which is not small.
- **Averaging over ξ instead.** Hölder in ξ gives $\sum_\xi\lvert\Psi\rvert^2\lvert S\rvert^2\le\lVert\Psi\rVert_{2p}^2\lVert S\rVert_{2q}^2$.
  - At $q=\infty$ it needs suffix sup decay $2^{-0.55m}$, which is beyond the cap (COLL-S.3).
  - At $p=q=2$ it needs prefix and suffix **additive energies**, which are top-bit statements as open as COLL (CFA 8.5).
- **So averaging over ζ converts the arithmetic but does not remove it.** Pointwise (B**) stays the target. Shell $-1$ is ~~a single η~~ **two representatives ($\xi'$, $\xi'-2^m$)** *(AUDIT 11-24: A4 §5 wording)*, where "typical η" arguments do not apply.

### 9.5 Net, and the decision it forces
- **The medium-triangle gap is arithmetic. Route (b) cannot close it.**
- The remaining statement is exactly: *no odd η with $\lvert\eta\rvert\le2^{2.3m}$ has a chain of black triangles along a ballot path with total coverage $>\log_2\lvert\eta\rvert+o(l)$.* That is DCB-chain, for any number of triangles.
- **Candidates**, all untested:
  - (a) a dimension-uniform Subspace-type statement for the chain system $X_0$, $X_i-X_0$ (§8.5a);
  - (d) a **local** information inequality. Between consecutive corners the phase evolves as $x\mapsto2^{\Delta a}(x+t)/3^{\Delta j}$, with $t<3^{\Delta j}$ a block of η's ternary data. A size-$s'$ triangle needs $\lVert t\,2^{\Delta a}/3^{\Delta j}\rVert\le e^{-s'}$. If the blocks $t$ for consecutive gaps could be shown to "consume" disjoint bits of η, the chain bound would follow. This is a 2-adic/3-adic digit-independence statement, the 2↔3 core of the problem.
- **Decision this forces.** The (B**) leg of COLL has no arithmetic-free completion. A linear CF_A range by this route needs (a) or (d). Without them, the best this route can give is conditional on the medium case, or a range like $m\lesssim l/\log l$ under an unproved polynomial tail.

### 9.6 Red team of §9: my three weakest points
1. **Is the staircase consistent with *all* local rules of the black set?**
   - I imposed disjointness, the WH.3 separation and the white band above each roof.
   - The black set is a level set of the ×2/×3 phase, and there may be further local constraints that I did not derive: for example, what is forced just to the right of a triangle's $a$-range, or below its floor.
   - If some local rule forces a white stretch of length growing with $s$ after each triangle, the witness weakens. But its realisability by a real η is the arithmetic question anyway, so the verdict "probability alone cannot do it" would need such a rule to be **proved** in order to fail.
2. **The walk-height claim.** $v_a\le C\sqrt l$ for all $a$, with probability $1-o(1)$, is standard for a meander under the tilted, ballot-conditioned law (bulk $o$). It is not written out, and near the start $v$ is small, which only helps the staircase.
   - I also treat entry "through the wall at any height" as certain once $v$ lies in the wall's range. The pair walk jumps by $\le2$ in $a$, so it cannot skip a wall of length $\gg1$.
3. **§9.3's tail model and §9.4's averaging verdict are model computations.**
   - The $1/s'$ tail "independent of the past" is a stand-in. Tao's actual Lemma 7.10 bound $A^2(1+p)/s'$ has a different conditioning.
   - The Hölder analysis covers only $p=q=2$ and $q=\infty$. Intermediate exponents need intermediate energy bounds, which I believe are equally open, but I did not check every $(p,q)$.

---

## 10. Route (d): a local information inequality (added 2026-11-24, later; the author's go)

**Scope.** Pen and paper only; no compute.

**Inputs.**
- A2_DENSITY (T5): (A) is PROVED, and (B**) is now needed at rate $2^{-0.256m}A^{-1/2}Q_l^{-1}/\mathrm{poly}$, within the Parseval cap for $m\le0.638l$. *(AUDIT 11-24: A1 M5, A2 item 2 — stale: A2-loc lowered the rate to 0.2065 (cap $0.6865\,l$), and CFA Lemma V to **0.1815**.)* I did **not** re-read A2_DENSITY; the rate is as relayed by the coordinator.
- The frame of §8: conductor $2^c$, $N_c=L'+c$, η odd, $h=\log_2\lvert\eta\rvert\le c+t_0$.

### 10.0 Outcome
**GAP**, at the step "positionally disjoint digit blocks ⇒ the constraints use up distinct digits of η".
- Two of the three ingredients of (d) are PROVED:
  - black forces digit information (10.1);
  - the blocks are disjoint (10.2).
- The third is false as an elementary statement (10.3): the blocks sit above η's significant digits, so their independence is an arithmetic question.
- The staircase witness respects every PROVED part. So (d) cannot be completed without new arithmetic (10.4).

### 10.1 Black forces digit information. PROVED
- Fix a triangle with corner $(a_i,j_i)$, level $K_i=N_c-a_i$, and residue $r_i=w\bmod2^{K_i}$ (centred), where $w:=\eta3^{-j_i}\in\mathbb Z_2$.
- Black at the corner to depth $s_i$ means $\lvert r_i\rvert\le\varepsilon_{\rm col}e^{-s_i}2^{K_i}$.
- That is: **bits $[\rho_i,K_i)$ of $w$ are all 0 (when $r_i\ge0$) or all 1 (when $r_i<0$)**, with $K_i-\rho_i\ge s_i/\log2+\log_2(1/\varepsilon_{\rm col})-1$.

**In η's own digits.**
- $u:=3^{-j_i}$ is a 2-adic unit. So, given $\eta\bmod2^{\rho_i}$, the map from bits $[\rho_i,K_i)$ of η to bits $[\rho_i,K_i)$ of $\eta u$ is a bijection of $\mathbb Z/2^{K_i-\rho_i}$. The low part contributes only a carry.
- **Hence the triangle pins η's bits on $[\rho_i,K_i)$ as a function $F_i$ of η's bits below $\rho_i$, up to 2 choices.** This is genuine digit information, not merely closeness. ✔
- The 3-adic view (Lemma 2.5) is the mirror image: a run of 0s or 2s in the ternary digits of $-\eta2^{-K_i}\in\mathbb Z_3$ at positions $[j_i-d_i,j_i)$. It gives nothing beyond the 2-adic view.

### 10.2 Path-based blocks are disjoint. PROVED
- Let triangle $i$ be occupied by the path on $a\in[e_i,x_i)$, the entry and exit times. Then $a_i\le e_i$, and $x_i\le a_i+s_i/\log2$.
- Put $B_i:=[N_c-x_i,\,N_c-e_i)$. This is a sub-block of $[\rho_i,K_i)$ up to $O(1)$, so 10.1 pins it: bits of $\eta3^{-j_i}$ on $B_i$ are constant.
- Distinct triangles occupy disjoint stretches of the path, so **the $B_i$ are pairwise disjoint**, with $\lvert B_i\rvert=c_i$.
- **Using the full $a$-extents would not work:** a triangle met later can have its wall inside an earlier triangle's $a$-range, at higher $j$. The path-based blocks avoid this.
- **The white bands** (≈ 42 positions above each roof, §9.2) separate consecutive blocks by $\ge d_1$. True but irrelevant: separation is not the issue.
- **Side-wall entry** (§9.2) does not break disjointness. Disjointness comes from the path's $a$-stretches, whatever side the walk enters by.

### 10.3 Where (d) breaks: the blocks do not consume η's digits. PROVED (structural) ⇒ GAP
- **Positions.** Every $B_i\subset[N_c-L',N_c)=[c,N_c)$, because $a<L'$. But η has significant bits only on $[0,h)$, with $h\le c+t_0$. Above $h$ its bits are constant (sign bits). *(AUDIT 11-24: A4 §5 — so the blocks overlap η's free bits only in $[c,h)$, at most $t_0$ bits; "every block lies above η's digits" is slightly overstated. Conclusion unchanged.)*
- **So $\sum_i\lvert B_i\rvert$ (up to $L'$) is not bounded by "the number of digits of η" through positions.**
  - Blocks above $h$ pin bits that are already fixed.
  - What a block really imposes is the equation $F_i(\eta\bmod2^{\rho_i})=\text{sign pattern}$: about $c_i$ bit-equations on the **same** $h$ free bits, through the multiplicative maps $x\mapsto x\cdot3^{-j_i}$.
- **The information count "total ≤ h + O(R)" is therefore true iff these $R$ systems of equations are independent**, i.e. no η satisfies more than $h+O(R)$ of them jointly.
  - In lattice language this is exactly the joint system of §8.1 in dimension $R+1$.
  - In digit language it is: **the 2-adic expansion of $\eta/3^{J}$, for small η, cannot carry constant runs of total length $>h+o(l)$ in the windows that a single ballot path selects.**
- **The exact family shows independence can fail pointwise.** For $\eta=3^{j}r$, every block of triangle $j$ is pinned "for free", since $w=r$ is small. It is rescued only by the geometric roof cap (§8.2 E1/E2). For unboundedly many triangles there is no analogue of that cap or of §8's hyperplane recursion: this is the medium GAP of §8.4 in a new language.

### 10.4 The staircase is consistent with digit-disjointness. PROVED (as a statement about the method)
- The §9.2 staircase occupies disjoint path stretches by construction, so its blocks $B_i$ are disjoint (10.2).
- It respects the white bands, and every bounded-$R$ constraint.
- So **no argument that uses only 10.1 + 10.2 + §8 can exclude it.**
- (d) fails at 10.3: positional disjointness does not imply informational disjointness when the blocks lie above η's significant length.

**How hard the missing statement is. SKETCH (my assessment, not a theorem).**
- Take $\eta=1$, which is admissible: ζ of conductor $2^c$ with odd part 1. The chain bound then says that the constant runs of the 2-adic numbers $3^{-j}$, read at the windows $[\rho_i,K_i)$ selected along one ballot path, have total length $o(l)$.
- Single runs are handled by Subspace (§3, ineffective). A joint $o(l)$ bound for unboundedly many runs is a digit-independence statement for powers of 3 in base 2.
  - The strongest digit results I know of for $3^n$ in base 2 are Stewart's "more than $\log n/(2\log\log n)$ nonzero digits", and Bugeaud's 2026 non-Sturmian theorem, which uses Subspace (LIT_LATTICE3 §2.3). Both are far weaker.
  - The 3-adic dual is short Korobov sums of $2^n\bmod3^j$ at length $\asymp\log(\text{modulus})$. LIT_LATTICE3 §4 records that no bound exists there, and that no ξ-uniform bound can exist.
- **I do not see a path to the chain bound with current tools.** This is a report on this probe (route (d)), not a verdict on the track.
- Untested:
  - (a) a dimension-uniform Subspace statement for the special chain system;
  - (e) exploiting the ballot path's restriction, that only $O(l^2)$ windows are selectable, through an effective "few exceptional windows" count (quantitative Subspace gives counts of subspaces, never heights);
  - (f) changing the target so that (B**) is needed only for η outside an exceptional set of size $2^{o(m)}$, which would need the COLL-B coupling with partial averaging.

### 10.5 Conditional constant (if DCB-chain were granted). SKETCH
- With β = 1, the $o(l)$ loss, and the new rate 0.256: $2^{-\delta(l-3.3m)}\le2^{-0.256m}$ gives
$$m\le\frac{\delta}{0.256+3.3\delta}\,l\approx3.9\,\delta\,l\approx2.1\times10^{-25}\kappa_h\,l .$$
  This uses WH's current $\delta\approx5.4\times10^{-26}\kappa_h$ (§8.6), which a parallel work stream may improve.
  - *(AUDIT 11-24: A1 M5/M1/M2 — stale inputs: the rate is now 0.1815 (not 0.256), $H=2.547$ (not 2.3), and δ is the O(1) value of WH_CONSTANTS. The current conditional constant, under DCB_κ (`DCB_KAPPA_2026_11_24.md`), is $c\approx0.10$–$0.13$: WH_CONSTANTS §6.2.)*
- The CF_A depth would then be $(1+c)\log_2N$ with $c\approx2\times10^{-25}\kappa_h$.
- **Not claimed**, since DCB-chain is the GAP.
- **COLL is not reached by this route.**

### 10.6 Red team of §10: my three weakest points
1. **10.3's claim that every block lies above $c$** rests on $K_i=N_c-a_i>c$ and blocks $\subset[N_c-x_i,N_c-e_i)$.
   - The lowest block can extend below $c$ only through $\rho_i$, which (10.2) does not use.
   - Two other assumptions are unchecked: η has no structure that makes high blocks "free" (beyond the exact family), and $h\le c+t_0$ is the right size from §5.1 (the shell reduction transcribed from Prop 2.4).
   - If $t_0$ had to be $\asymp L'$, the blocks would overlap η's digits and the picture would change. But that would also make $h$ large and the budget fail.
2. **"Independence ⇔ DCB-chain" is asserted at the level of equivalent formulations**: lattice system, digit runs, Korobov dual. I did not prove that a solution of the digit form gives back the lattice form with all constants. The translations are WH.8 plus 10.1, both of which are exact up to $O(1)$ per triangle.
3. **The hardness assessment in 10.4 is SKETCH.**
   - I did not prove that the chain bound implies any named open problem. The comparison with Stewart, Bugeaud and short Korobov sums is by analogy of form.
   - A dedicated argument exploiting the ballot path's restricted window selection (route (e)) was not attempted and could succeed where general digit statements are out of reach.

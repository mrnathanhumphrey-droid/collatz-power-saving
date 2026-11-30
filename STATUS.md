# Status

*Updated 2026-11-30. Section 0 is revised (effective side); §6 is revised. Sections 1–5 and 7 (the $H_S$ route) are unchanged.*

This file is the canonical status ledger, rewritten for outside readers. It carries the same facts as `docs/notes/AUDIT_2026_11_24/LEDGER.md` and the follow-up notes of 2026-11-25 (LARGE_EPS, ROUTE_F, DCB_KAPPA §Frozen statement).
- "Audit A1–A4" are four independent read-only audit reports, in `docs/notes/AUDIT_2026_11_24/`.
- Every edit they caused is listed in `CHANGELOG.md` there.

**Status tags.**

| tag | meaning |
|---|---|
| PROVED-LEAN | machine-checked in Lean 4 + Mathlib; axioms are only `propext`, `Classical.choice`, `Quot.sound` |
| PROVED-PAPER | complete written proof, checked by at least one audit. "(mod ST)" means it is complete given the $p$-adic Subspace Theorem (Schlickewei; cited via Bilu, *The many faces of the Subspace Theorem*, Thm 2.3), which makes thresholds ineffective |
| SKETCH | argument outlined; the missing rigour is named |
| OPEN | hypothesis, not proved |
| CITED | published theorem, used and not re-proved |

---

## 0. Update 2026-11-29: the second route (Takagi port) and the effective side

The rest of this file is the ledger of the $H_S$ route. Since 2026-11-26 a separate route has been worked out in notes that are **not yet in this repository**. All its checks so far are internal: adversarial reviews by AI agents ("red teams") and hand checks of the arithmetic. Nothing below has been checked by an independent human expert.

**Proved on paper, ineffective $N_0$** (cited input: a two-dimensional Ridout / $p$-adic Subspace-type theorem, as in Takagi 2026, "A power saving in the count of generalized Z-numbers", Zenodo):
- **Theorem T (port of Takagi's Theorem 1)** reduces the count to an exponential-sum bound; it gives, for every fixed $\eta>0$, $\#\{n\in[N,2N):\sigma(n)>(1+\eta)\log_2N\}\le C_\eta\,N^{1-r-\delta(\eta)}$ with $0<\delta(\eta)\le r\eta$ (the proof ties $\eta$ to the number $n$ of blocks, $\eta=1/(n-1)$ in the limit $B\to1^+$), and the full record gain for $\#\{n\le N:\sigma(n)=\infty\}$ (baseline: Lagarias 1985, Thm F).
- **Current record:** $\delta^*=1.14614\cdot10^{-3}$, $\alpha=1-r-\delta^*=0.9488094$ (vs $1-r=0.9499555$). For the $\sigma>(1+\eta)\log_2N$ count this gain holds for every $\eta\ge1/26$; smaller $\eta$ gets a smaller gain $\delta(\eta)\le r\eta$, not the same $\alpha$. It comes from a block-Hölder step ("$n$ good blocks suffice", replacing a 65-block requirement that was an artefact of an AM–GM step), red-teamed and hand-checked on 2026-11-29.
  - Earlier records, all superseded: $\alpha=0.9496519$, $0.9494287$, $0.9492834$ (2026-11-27).
- **Numerical certificates** behind $\delta^*$: certified per-window decay constants ($\rho$) computed in 128-bit interval arithmetic, and a grid certificate that reproduces at mesh 200 and 400. These are machine-certified measurements, not Lean proofs.
- This is a $T_c$-**type** saving. The target in §1 asks for the full independent-parity exponent $1-r(1+c)$; that is **not** claimed.

**Proved on paper, effective** (explicit $N_0$):
- **Theorem E:** $\#\{n\le N:\sigma(n)=\infty\}\le N^{1-r-\delta_E}$ with $\delta_E\approx10^{-470.4}$, $N_E\approx\exp(10^{940})$, with no Subspace/Ridout input. It is complete modulo a cited two-logarithm linear-forms bound (Bugeaud–Laurent 1996, Thm 3, checked against the original) and its constants. Red team: holds with two patches.
- Also proved: the composition across scales is single-scale (a good level cannot pay for a bad one), and a counting no-go (per-line caps alone are consistent with every block being bad). Together they show that a useful explicit $\delta$ needs new Diophantine input.

**Open (the effective side).** A useful explicit $\delta$ (for instance $\approx1.4\cdot10^{-4}$) is gated by two statements about the joint 2-adic / 3-adic closeness of $\{2,3\}$-numbers along a path:
- **ME-S1** (closeness). The minimal form is proved effective by Bugeaud 2002 at grid size $M=350$ (red-teamed). The general ("straddling") form reduces to an **event-exclusion lemma** on each "band row": no primitive $(z,r)$, $3\nmid z$, $|z|<Z$, $|r|\le2^d$, with $2^kz\equiv r\pmod{3^a}$ (and the 2-adic mirror), uniformly in $k$. Status of that lemma (updated 2026-11-30; internal red teams and exact-integer checks; no human check):
  - PROVED-PAPER, uniform in $k$: the **size half** (a reduced combination of two consecutive diagonal Padé vectors always meets the size/precision requirement; Minkowski constant $2/(3\cdot3^{1/4})\approx0.5066$); every event is parallel to the band-edge convergent vector of a ratio $\theta$ of Padé values; **size tests** (an event forces $A+2>9h^2\mu^2/(1+\varepsilon)$ for the band-edge partial quotient $A$ of $\theta$, an explicit lattice content $h$ and a positive integer deficit $\mu$), giving an exact finite test per row; $\varepsilon<2^{-50}$ on all rows checked.
  - PROVED-PAPER, conditional: an effective $abc$ conjecture (exponent $21/20$) gives an explicit $k_0$.
  - PROVED-PAPER (CITED Bugeaud 2002, base $-8$): exclusion on the strip $\mathrm{val}\approx0.370$–$0.382$ at grid parameter $M\in[253,300]$; nowhere above $\mathrm{val}\approx0.387$.
  - OPEN: the uniform statement on rows where $A$ is large. Sufficient: a polynomial-in-$k$ bound on that partial quotient, plus one missed prime in $[N-n,N+n]$.
- **ME-S2** (enough good blocks per path, in a budget form). Open; nothing proved toward it.

**Measured, not proved:** no event on any tested row. On 1,062 band rows ($k\le76{,}800$) the size tests alone exclude all but 3, and each of those is excluded by one small prime power dividing $\mu$. On 3,614 rows the band-edge partial quotients follow the size-biased Gauss–Kuzmin law with no growth in $k$, and the polynomial bound above holds with a worst margin of 10.9 bits. Earlier: explicit Padé-vector certificates on individual rows, finite-row lattice checks, and a pre-registered pattern study (stages 0, 1a, 1b; descriptive only).

---

## 1. Target statement $T_c$

There exist an explicit $c>0$ and an ineffective $N_0$ such that for all real $N\ge N_0$:
$$\#\{n\in\mathbb Z\cap[N,2N):\sigma(n)>(1+c)\log_2N\}<3\cdot2^r\,N^{1-r(1+c)},\qquad r=1-H_2(\log_32)=0.050045=D(p^*\|\tfrac12).$$
- $\sigma$ is the first $t\ge1$ with $T^t(n)<n$, for the shortcut map $T$.
- $3\cdot2^r=3.1059$. Earlier drafts wrote "$<3.1$"; that is slightly too small.
- The exponent is the independent-parity benchmark. The target asks the real tail to **match** the model; it does not ask it to beat the model.

## 2. Lean layer (`CollatzVerify.Stopping`)

| file | content | status |
|---|---|---|
| Defs | $T$, $e_i$, $o_t$, $C_t$, $x_t$, $W_l$, Survives, $A_{l,k}$, Gap | definitions |
| GapCheck | certificate loop, soundness, Gap$_{18,1538}$ (kernel), monotonicity | PROVED-LEAN, audited |
| Survival | Lemma 1.1 (affine form), 1.2, 1.4 (exactness under Gap), survivor_alive | PROVED-LEAN, audited |
| Terras | Lemma 2.1, Prop 2.2 (parity-vector bijection), Cor 2.3(1) | PROVED-LEAN, audited |
| Chernoff | Prop 1.5(i): count ≤ $\sum_{A_l}\min_{l<t\le k}x_t^\lambda$ | PROVED-LEAN, audited |
| Constants | $\lambda^*$, $\rho$, $p^*$, $H_2$, $r$; $r=-\log_2\rho$, $0<r<\tfrac12$ | PROVED-LEAN, built, **not yet mutant-audited** |
| BakerFree | Gap$_{20,2592}$ (kernel), Lemma 1.3, $A'_l$, $A'_l=A_l$ for $19\le l\le2592$, Prop 1.5(ii) | PROVED-LEAN, built, **not yet mutant-audited** |
| Hypotheses | CF$_{A'}(L,k)$, CF$_{A'}[c]$ as `def … : Prop` | OPEN (hypotheses; definitions only, no axioms) |
| Spine | `cor_9_3b_bakerfree`: CF$_{A'}[c]$ ⇒ $T_c$ for every $C>3\cdot2^r$, $0<c\le1$ | PROVED-LEAN, built, **not yet mutant-audited** |

**Audit of the first five files** (`STOPPING_AUDIT.md` in the source project): SOUND WITH NOTES.
- 21 mutants plus one variant: every survivor is an equivalent or stronger true statement. There are no weak-spec survivors.
- Vacuity witnesses for every main theorem.
- Gap$_{18,1538}$ is sharp: Gap$_{17,1538}$ and Gap$_{18,1539}$ are both false.

## 3. Pen-and-paper chain

| link | status | where |
|---|---|---|
| Survival criterion / CF lemma: Gap for $l\ge18,k\le1538$ and $l\ge20,k\le2592$ ($2592$ exact) | PROVED-LEAN (also VERIFIED by audit A2) | REDUCTION §1, Lean |
| Model analysis ($\lambda^*,\rho,r$, $M_{\rm iid}\le2^{l-rk}$), Thm 5.1 | PROVED-PAPER | REDUCTION §4–5 |
| CF$_A[c]$ ⇒ $T_c$ (two depths per window, $C_0=3\cdot2^r$) | PROVED-PAPER (uses Ellison 1971 above $(1+c)L>2592$) | REDUCTION Cor 9.3b |
| CF$_{A'}[c]$ ⇒ $T_c$ (any $C>3\cdot2^r$, no citation) | PROVED-LEAN | Spine.lean |
| CF$_A[c]$ ⇒ CF$_{A'}[c]$ for large $L$ (via $A'_L=A_L$) | PROVED-PAPER, **CITED**: Ellison 1971, statement read in a secondary source | REDUCTION §9.3(iv); DCB_KAPPA "Ellison check" |
| CF$_A$ at $k=l+1$ (margin ≥ 0.329 bits); CFA Thm 1 ($k\le l+9.99\log_2l-47$) | PROVED-PAPER, but **no count gain over Terras** (that needs $m\gtrsim30\log_2l$) | CFA_HEAD §1 |
| 2-adic form, full-period identity; Plancherel + Cauchy–Schwarz: CF$_A$ ⇐ COLL | PROVED-PAPER | CFA_HEAD §2, §8.1 |
| Lemma V: $\mathrm{Var}(h_m)\le1.219\rho^m$ (sets the budget at rate $r$; all (B**) rates drop by 0.025) | PROVED-PAPER | CFA_HEAD §8.1 |
| "Proved ceiling $m\le0.822l$" for the ℓ² route | **WRONG as a proof**; it is only the range of COLL under a random-level model | CFA_HEAD §8.2 |
| COLL block identity, borrow coupling $O(m^4)$, T1/T3, tail congruence | PROVED-PAPER | ZU_DECAY §COLL-B; A2_DENSITY |
| Half-line form of (B) | a valid **alternative** route (rate 0.598, no (A) input) for $m\le0.4306\,l$; earlier "impossible" claim withdrawn | ZU_DECAY COLL-B.3 |
| $o_p$ window: (B**) must hold over a large-deviation window of width $\sim\sqrt{mL'}$ | PROVED-PAPER: window constant $C_w=0.44$ | DCB_KAPPA §Frozen (D) |
| (A): suffix near-injectivity, 3-adic tail sieve, excess $2^{0.2172m}$ | PROVED-PAPER (mod ST) | A2_DENSITY T1–T5, §A2-loc |
| Theorem S (lower bound for short vectors of $\Lambda(3^o,2^K)$) | PROVED-PAPER (mod ST) | SUBSPACE_LBEXP §3 |
| Triangle lemma T1 (every ε < 1/2) | PROVED-PAPER. No separation for ε > 1/6 | WH_CONSTANTS §2.1 |
| Lemma B: white 4-neighbour layer for ε < 1/4 | PROVED-PAPER. The ε > 1/6 contact is diagonal only | LARGE_EPS §1.1 |
| White exits T2 (ε < 1/13) | PROVED-PAPER | WH_CONSTANTS §2.2 |
| Lemma E: conditional white exits for ε < 1/5 | PROVED-PAPER; $[1/5,1/4)$ SKETCH | LARGE_EPS §1.3 |
| Change of measure removing $\kappa_h$ | PROVED-PAPER except the near-zero occupation moment (U): SKETCH | WH_CONSTANTS §4.1 |
| Theorem R2 (two triangles) | PROVED-PAPER (mod ST) after the span fix; holds for all ε < 1/2 | SUBSPACE §8.1–8.2, audit A4 §5 |
| Bounded number $R$ of triangles | structure PROVED (mod ST); bookkeeping SKETCH | SUBSPACE §8.4 |
| Staircase witness, carpet witness | about the **method**: both are consistent with every proved constraint. Staircase PROVED (method) at all ε < 1/2; carpet geometry PROVED, walk average SKETCH | LARGE_EPS §1.5–1.6, SUBSPACE §9 |
| **Prop M**: small-triangle exponential moment, supermartingale + Ville, no arithmetic | **PROVED-PAPER** | LARGE_EPS §2.2–2.3, corrected in DCB_KAPPA §Frozen |
| **$H_S$**: coverage by triangles of size $>S$ | **OPEN** | DCB_KAPPA §Frozen (statement) |
| DCB$_\kappa$ (older, stronger hypothesis; implies $H_S$) | OPEN | DCB_KAPPA §2 |
| (B**) at rate $b$ ⇐ $H_S$ + Prop M (or DCB$_\kappa$) | SKETCH: shell-reduction transcription and constants | SUBSPACE §5.1; WH_CONSTANTS §6 |

**Failure-rate requirement.** The failure probability in $H_S$ must have rate $I>b\,c\ln2/(1-c)$ nats per position. At $c=0.104$ that is $I>0.0146$. "Exponentially small" alone is not enough (LARGE_EPS §2.5).

**Arithmetic content of the gap.** The staircase is about $l^{0.4}$ simultaneous near-coincidences $\eta\equiv3^{j_k}r_k\pmod{2^{K_k}}$ in one ×2×3 orbit, on a slope-$p^*$ ladder (LARGE_EPS §3).

## 4. Rate ledger for (B**)

| input for (A) | (B**) rate $b$ |
|---|---|
| (A) at the floor (needs the A2-loc cross-class inequality, OPEN) | 0.0729 |
| **A2-loc P1 (PROVED mod ST): current** | **0.1815** |
| T4 (PROVED mod ST) | 0.2310 |

The frequency height is $H=2+b/0.332$, so $H=2.547$ at $b=0.1815$.

## 5. The constant $c$ (all CONDITIONAL; formula SKETCH)

$c=\delta/\big(b+\delta(1+H\beta/(1-\kappa))\big)$.
- $\beta=1$ is the pointwise value.
- $\beta=0.6$ is a data fit, not derived.

| hypothesis | $\beta=1$ | $\beta=0.6$ |
|---|---|---|
| DCB$_\kappa$, ε = 0.21 | 0.104 | 0.127 |
| DCB$_\kappa$, re-optimised in ε | 0.1055 (ε ≈ 0.235) | 0.134 (ε ≈ 0.26) |
| $H_{1.39}$ + Prop M (weaker) | 0.032–0.043 (depends on the unknown $\kappa_{\rm med}$) | 0.034 |

- **Route ceiling.** $c<1/(1+H\beta)\approx0.28$ at $\beta=1$. $c\approx0.4$ needs new ideas: a smaller $H$, and cancellation beyond threshold whiteness.
- **Route (f) by-product.** DCB$_\kappa$ is needed only up to height $\approx1.78m$ (ROUTE_F §4.2, SKETCH, bulk $o_p$ only). This is not adopted in the frozen statement.

## 6. Statement we can stand behind today

**Proved in Lean:**
- $T_c$ follows from CF$_{A'}$ at the two depths $L+\lfloor cL\rfloor$ and $L+\lfloor c(L-1)\rfloor-1$, for all large $L$;
- this implication needs no Diophantine citation.

**Proved on paper:**
- CF$_A$ at linear depth reduces, modulo the $p$-adic Subspace Theorem (ineffective $N_0$), to (B**) at rate $2^{-0.1815m}$, uniformly over the $o_p$ large-deviation window;
- (B**) rests on the single open hypothesis $H_S$;
- its small-triangle complement, Prop M, is proved.

**Seams and conditional constants:**
- Moving from CF$_A$ to CF$_{A'}$ for $L>2592$ uses Ellison 1971 (cited).
- Granting the stronger DCB$_\kappa$: $c\approx0.10$–$0.13$, exponent ≈ 0.945.
- Granting only $H_{1.39}$: $c\approx0.03$–$0.04$.

**Along the $H_S$ route, proved unconditionally today:** nothing that beats Terras's $N^{1-r}$.

**Outside the $H_S$ route (see §0; updated 2026-11-29):** a power saving past $N^{1-r}$ is proved on paper with an ineffective $N_0$ ($\alpha=0.9488094$, given a cited Ridout/Subspace-type input), and a tiny effective one ($\delta_E\approx10^{-470.4}$, given a cited Baker-type bound). Both have only internal checks so far.

## 7. Other inputs the route still carries

- (U), the near-zero occupation moment (WH_CONSTANTS §4.1). SKETCH.
- The (B**) shell reduction (SUBSPACE §5.1): a transcription of ZU_DECAY Prop 2.4. SKETCH; Prop 2.4 itself is VERIFIED.
- The $p$-adic Subspace Theorem (CITED; ineffective).
- Ellison 1971, $|2^x-3^y|>2^xe^{-x/10}$ for $x\ge28$ (CITED). The statement was read in Waldschmidt, arXiv 0908.4031 §2.2.2; the primary scan has not been read.

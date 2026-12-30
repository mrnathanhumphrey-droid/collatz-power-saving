# Status

*Updated 2026-12-30: §E revised (threshold now log₂N ≥ 48,000,000; Lean batch 3, completed later the same day with the residue laws, their recurrences and the threshold side conditions). Updated 2026-12-29: new §E (effective result, Lean batch 1). Earlier: updated 2026-11-30. Section 0 is revised (effective side); §6 is revised. Sections 1–5 and 7 (the H_S route) are unchanged.*

This file is the canonical status ledger, rewritten for outside readers. It carries the same facts as `docs/notes/AUDIT_2026_11_24/LEDGER.md` and the follow-up notes of 2026-11-25 (LARGE_EPS, ROUTE_F, DCB_KAPPA §Frozen statement).
- "Audit A1–A4" are four independent read-only audit reports, in `docs/notes/AUDIT_2026_11_24/`.
- Every edit they caused is listed in `CHANGELOG.md` there.

**Status tags.**

| tag | meaning |
|---|---|
| PROVED-LEAN | machine-checked in Lean 4 + Mathlib; axioms are only `propext`, `Classical.choice`, `Quot.sound` |
| PROVED-PAPER | complete written proof, checked by at least one audit. "(mod ST)" means it is complete given the p-adic Subspace Theorem (Schlickewei; cited via Bilu, *The many faces of the Subspace Theorem*, Thm 2.3), which makes thresholds ineffective |
| SKETCH | argument outlined; the missing rigour is named |
| OPEN | hypothesis, not proved |
| CITED | published theorem, used and not re-proved |

---

## E. Update 2026-12-29 (revised 2026-12-30): the effective result, and Lean batches 1–3

**The effective result** is on the front page ([README.md](README.md)): N^0.9488094 for η ≥ 1/26 from log₂N ≥ 48,000,000, with C = 1. The audited proof holds from 46,398,900; 48,000,000 is stated for margin. The first version (2026-12-29) used 114,400,000; the README's threshold history lists the three audited reductions. Its verification record is in [`effective/`](effective/).

**PROVED-LEAN (batch 1, `CollatzVerify/Effective2/`).** No `sorry`, no `native_decide`, and only the three standard axioms; see `Effective2/AxiomCheck.lean`, 27 theorems.

| File | Statement formalised | Paper source |
|---|---|---|
| `LTE.lean` | v₂(9^m − 1) = 3 + v₂(m); v₃((−2)^m − 1) = 1 + v₃(m); ord(2 mod 3ⁿ) = 2·3ⁿ⁻¹; 2^{3ⁿ⁻¹} = −1 mod 3ⁿ | used in R106 Lemma 4 and R109 §3.2 |
| `MixedProgression.lean` | mixed binary–ternary progression injectivity, with exact capacity 3^{(b−t)₊}·2^d | R109 Lemma 3 |
| `ClusterStep.lean` | smallest cluster step 2^{(M−B)₊}·3^{(s−C)₊} (iff-divisibility form), its valuations, and a counterexample showing primitivity is needed | R109 (25)–(26) |
| `TernaryProjection.lean` | A_I injective, A_I ≤ 2u·3^b (sharper: 3A ≤ 2b·3^b), fibres mod 3^b ≤ 2u+1; the waiting-time identity in ℤ and mod 3^b; gap injectivity | R109 Lemma 2 parts 1–3; R104 (15) |
| `Survivor.lean` | survivors satisfy s_j ≥ p(j−1) and are retained words, built on `Stopping.lemma_1_1` | R104 (10) |

**Restatements and items not formalised:**
- the survivor side condition is 2j ≤ 3n, which is cruder than the paper's but has huge room here;
- not formalised: R109 Lemma 3's product-sum sentence, and Lemma 2 parts 4–5 (geometric domination, (21)–(22)).

The integer certificates (J₂(27), J₃(25)) are outside Lean. They are checked by the reproduction code in `effective/`.

**PROVED-LEAN (batch 2, `CollatzVerify/Effective3/`).** The same rules apply; see `Effective3/AxiomCheck.lean`, 30 theorems.

| File | Statement formalised | Paper source |
|---|---|---|
| `Log3Bounds.lean` | 16785921/10590737 < log₂3 < 301994/190537 (width 5·10⁻¹³), via kernel-checked 2^a < 3^b; bounds for log 2 and p = 1/log₂3 | constants |
| `EntropyBounds.lean` | bounds for h = H₂(p) (width 2·10⁻¹¹), z, κ and r; H₂(.63241) < .948803641 | constants, the discard exponent |
| `MomentRecurrence.lean` | the fourth-moment recurrence in full generality: J(n) = D(n) − D(n−1); D(n) ≤ D(n−1) + J(w)·D(n−w) under the generation hypothesis; the rate lemma | R104 Lemma 1, R109 (18) |
| `RatePassages.lean` | (2^{ρ₂}−1)·2^{26ρ₂} > 1.61510205289·10⁻⁶ and (3^{.00055}−1)·3^{24·.00055} > .00061324830, proved outright; hence D₂(n) ≤ 3·2^{ρ₂n} and D₃(n) ≤ 4·3^{.00055n}, given the certificate values | R104 (8), R109 §3.7 |

**Not formalised in batch 2:**
- building the concrete binary and ternary laws, and checking that they meet the recurrence's hypotheses (now done in batch 3);
- the certificate values themselves, which are hypotheses here (and remain so);
- the ledger margins, which wait for the final N₀ (now done in batch 3).

Hölder is replaced by four-term AM–GM, which gives the same bound.

**PROVED-LEAN (batch 3, `CollatzVerify/Effective4/`).** The same rules apply; see `Effective4/AxiomCheck.lean`, 226 theorems in 8 files. The first four files (51 theorems) are the ledger.

| File | Statement formalised | Paper source |
|---|---|---|
| `Exponents.lean` | .9484603 < α_IV < .9484604 and .948803221 < α_new < .948803222 from their formulas in h and log₂3; the gaps to .9488094: > 5.759·10⁻⁶ (discards), > 3.49·10⁻⁴ (layout IV), > 6.178·10⁻⁶ (lines I–III) | R109 §15 (73); the layout-IV exponent with ρ₃ = .00055 |
| `LogT.lean` | log₂(48,000,002) < 740/29, via kernel-checked 48,000,002²⁹ < 2⁷⁴⁰; log₂(T+2) ≤ 740/29 + (T − 48,000,000)/33,270,000 for T ≥ 48,000,000 | covers every T, not a grid |
| `Ledger.lean` | M_disc, M_IV, M_III ≥ 2 for every real T ≥ 48,000,000 (≈ 193.9, 16,477, 9.11 at 48,000,000; M_III includes the +1 bit for alternatives I/II); hence 2^(−M_disc) + 2^(−M_IV) + 2^(−M_III) ≤ 3/4 < 1, and the counting form 64(T+2)³2^(α_D T) + 2²⁰(T+2)¹⁰2^(α_IV T) + 2·2^(−64.431)(T+2)^13.75·2^(α_new T) < 2^(.9488094 T) | the ledger |
| `PrefactorIII.lean` | the lines I–III prefactor P_III(T), defined as the recount's 13 strata widths (with the layout integers' floors and ceilings) times its per-stratum constants; P_III(T) ≤ 2^(−64.519)(T+2)^13.75 ≤ 2^(−64.431)(T+2)^13.75 for every T ≥ 48,000,000; hence the counting form above with 2·P_III(T) in place of the clean form | R109 (74), as recounted |
| `BinaryLaw.lean` | the binary law ν₂,ₙ on ℤ/2ⁿ: the push-forward of the parity-word weight along X = −3^{−s}A(ω); the recurrence's compatibility, generation and prefix hypotheses; D₂(n) nondecreasing; given J₂(27) < 1.61510205289·10⁻⁶ and D₂(26) ≤ 3, D₂(n) ≤ 3·2^{ρ₂n} for every n | R104 §5.1 |
| `TernaryLaw.lean` | the ternary law ν₃,ₙ on ℤ/3ⁿ: the push-forward of the geometric gaps G ≥ 1 along X = Σ_j 3^j 2^{−(G₁+…+G_{j+1})}, proved equal to the infinite geometric sum; the three hypotheses; given J₃(25) < .000602015 and D₃(24) < 4, D₃(n) ≤ 4·3^{.00055n} for every n | R104 §5.2 |
| `LawRecurrences.lean` | recurrence (4) for ν₂ (both parity classes, all residues) and the closed form ν₂,ₙ(x) = p^{o}(1−p)^{n−o}, with o the number of odd steps of the shortcut map in n iterations; recurrence (5) for ν₃; the Fourier recursion f_n(i) = (1−p)f_n(i−1) + p·e(2^{i−1}/3ⁿ)·f_{n−1}(i−1) that the ternary certificate code runs | R104 (4), (5) |
| `ThresholdConds.lean` | all 53 side conditions of the threshold check (`effective/code/n0ext__n0ext_conds.py`; the 30 core conditions, re-derived by us, and 23 more), each for every natural T ≥ 48,000,000, with the layout integers' exact floors | the N₀ reductions |

**Inputs batch 3 takes as hypotheses:** the four certificate values, whose numerical evaluation is reproduced bit for bit by independent code (`effective/VERIFICATION.md`); the counting reduction to the three lines; the formulas for α_IV and α_new (their derivations are audited, not formalised); that the 13-factor list is the right count for alternative III; and N_I + N_II ≤ N_III. One proof raises Lean's `exponentiation.threshold` option to 300 so `norm_num` can evaluate 2²⁷²; the same comparison is also kernel-checked over ℕ.

**Erratum (2026-12-29).** A sentence in `effective/audits/REAUDIT_R106_R108` §5 said the layout-IV prefactor recount stays at 2¹⁴ with the new ternary constant. With the .70-bit floor in m it needs 2¹⁵. The proof uses 2²⁰, so nothing changes. The correction is marked in place.

---

## 0. Update 2026-11-29: the second route (Takagi port) and the effective side

The rest of this file is the ledger of the H_S route. Since 2026-11-26 a separate route has been worked out in notes that are **not yet in this repository**. All its checks so far are internal: adversarial reviews by AI agents ("red teams") and hand checks of the arithmetic. Nothing below has been checked by an independent human expert.

**Proved on paper, ineffective N₀** (cited input: a two-dimensional Ridout / p-adic Subspace-type theorem, as in Takagi 2026, "A power saving in the count of generalized Z-numbers", Zenodo):
- **Theorem T (port of Takagi's Theorem 1)** reduces the count to an exponential-sum bound; it gives, for every fixed η > 0, #{ n ∈ [N, 2N) : σ(n) > (1+η)·log₂N } ≤ C_η·N^(1 − r − δ(η)) with 0 < δ(η) ≤ rη (the proof ties η to the number n of blocks, η = 1/(n−1) in the limit B → 1⁺), and the full record gain for #{ n ≤ N : σ(n) = ∞ } (baseline: Lagarias 1985, Thm F).
- **Current record:** δ* = 1.14614·10^(−3), α = 1 − r − δ* = 0.9488094 (vs 1 − r = 0.9499555). For the σ > (1+η)·log₂N count this gain holds for every η ≥ 1/26; smaller η gets a smaller gain δ(η) ≤ rη, not the same α. It comes from a block-Hölder step ("n good blocks suffice", replacing a 65-block requirement that was an artefact of an AM–GM step), red-teamed and hand-checked on 2026-11-29.
  - Earlier records, all superseded: α = 0.9496519, 0.9494287, 0.9492834 (2026-11-27).
- **Numerical certificates** behind δ*: certified per-window decay constants (ρ) computed in 128-bit interval arithmetic, and a grid certificate that reproduces at mesh 200 and 400. These are machine-certified measurements, not Lean proofs.
- This is a T_c-**type** saving. The target in §1 asks for the full independent-parity exponent 1 − r(1+c); that is **not** claimed.

**Proved on paper, effective** (explicit N₀):
- **Theorem E:** #{ n ≤ N : σ(n) = ∞ } ≤ N^(1 − r − δ_E) with δ_E ≈ 10^(−470.4), N_E ≈ exp(10^940), with no Subspace/Ridout input. It is complete modulo a cited two-logarithm linear-forms bound (Bugeaud–Laurent 1996, Thm 3, checked against the original) and its constants. Red team: holds with two patches.
- Also proved: the composition across scales is single-scale (a good level cannot pay for a bad one), and a counting no-go (per-line caps alone are consistent with every block being bad). Together they show that a useful explicit δ needs new Diophantine input.

**Open (the effective side).** A useful explicit δ (for instance ≈ 1.4·10^(−4)) is gated by two statements about the joint 2-adic / 3-adic closeness of {2,3}-numbers along a path:
- **ME-S1** (closeness). The minimal form is proved effective by Bugeaud 2002 at grid size M = 350 (red-teamed). The general ("straddling") form reduces to an **event-exclusion lemma** on each "band row": no primitive (z, r), 3 ∤ z, |z| < Z, |r| ≤ 2^d, with 2^k·z ≡ r (mod 3^a) (and the 2-adic mirror), uniformly in k. Status of that lemma (updated 2026-11-30; internal red teams and exact-integer checks; no human check):
  - PROVED-PAPER, uniform in k: the **size half** (a reduced combination of two consecutive diagonal Padé vectors always meets the size/precision requirement; Minkowski constant 2/(3·3^(1/4)) ≈ 0.5066); every event is parallel to the band-edge convergent vector of a ratio θ of Padé values; **size tests** (an event forces A + 2 > 9h²μ²/(1+ε) for the band-edge partial quotient A of θ, an explicit lattice content h and a positive integer deficit μ), giving an exact finite test per row; ε < 2^(−50) on all rows checked.
  - PROVED-PAPER, conditional: an effective abc conjecture (exponent 21/20) gives an explicit k₀.
  - PROVED-PAPER (CITED Bugeaud 2002, base −8): exclusion on the strip val ≈ 0.370–0.382 at grid parameter M ∈ [253, 300]; nowhere above val ≈ 0.387.
  - OPEN: the uniform statement on rows where A is large. Sufficient: a polynomial-in-k bound on that partial quotient, plus one missed prime in [N−n, N+n].
  - PROVED-LEAN: the Padé-independent part of the above (Lemma T, Hermite/Minkowski size bound, Theorem C identity, JB, U1, exact single-candidate test, two-vector exclusion, lattice-content lemmas): 50 theorems in `CollatzVerify/Effective/`, standard axioms only; mutant/vacuity audit SOUND WITH NOTES (EFFECTIVE_AUDIT.md).
  - Note: an explicit N₀ on this route also needs ME-S2 (next item); event exclusion alone is not enough.
- **ME-S2** (enough good blocks per path, in a budget form). Open; nothing proved toward it.

**Measured, not proved:** no event on any tested row. On 1,062 band rows (k ≤ 76,800) the size tests alone exclude all but 3, and each of those is excluded by one small prime power dividing μ. On 3,614 rows the band-edge partial quotients follow the size-biased Gauss–Kuzmin law with no growth in k, and the polynomial bound above holds with a worst margin of 10.9 bits. Earlier: explicit Padé-vector certificates on individual rows, finite-row lattice checks, and a pre-registered pattern study (stages 0, 1a, 1b; descriptive only).

---

## 1. Target statement T_c

There exist an explicit c > 0 and an ineffective N₀ such that for all real N ≥ N₀:

> #{ n ∈ ℤ ∩ [N, 2N) : σ(n) > (1+c)·log₂N } < 3·2^r · N^(1 − r(1+c)),  where r = 1 − H₂(log₃2) = 0.050045 = D(p* ‖ ½).

- σ is the first t ≥ 1 with T^t(n) < n, for the shortcut map T.
- 3·2^r = 3.1059. Earlier drafts wrote "< 3.1"; that is slightly too small.
- The exponent is the independent-parity benchmark. The target asks the real tail to **match** the model; it does not ask it to beat the model.

## 2. Lean layer (`CollatzVerify.Stopping`)

| file | content | status |
|---|---|---|
| Defs | T, e_i, o_t, C_t, x_t, W_l, Survives, A_{l,k}, Gap | definitions |
| GapCheck | certificate loop, soundness, Gap_{18,1538} (kernel), monotonicity | PROVED-LEAN, audited |
| Survival | Lemma 1.1 (affine form), 1.2, 1.4 (exactness under Gap), survivor_alive | PROVED-LEAN, audited |
| Terras | Lemma 2.1, Prop 2.2 (parity-vector bijection), Cor 2.3(1) | PROVED-LEAN, audited |
| Chernoff | Prop 1.5(i): count ≤ ∑_{A_l} min_{l<t≤k} x_t^λ | PROVED-LEAN, audited |
| Constants | λ*, ρ, p*, H₂, r; r = −log₂ρ, 0 < r < ½ | PROVED-LEAN, built, **not yet mutant-audited** |
| BakerFree | Gap_{20,2592} (kernel), Lemma 1.3, A′_l, A′_l = A_l for 19 ≤ l ≤ 2592, Prop 1.5(ii) | PROVED-LEAN, built, **not yet mutant-audited** |
| Hypotheses | CF_A′(L,k), CF_A′[c] as `def … : Prop` | OPEN (hypotheses; definitions only, no axioms) |
| Spine | `cor_9_3b_bakerfree`: CF_A′[c] ⇒ T_c for every C > 3·2^r, 0 < c ≤ 1 | PROVED-LEAN, built, **not yet mutant-audited** |

**Audit of the first five files** (`STOPPING_AUDIT.md` in the source project): SOUND WITH NOTES.
- 21 mutants plus one variant: every survivor is an equivalent or stronger true statement. There are no weak-spec survivors.
- Vacuity witnesses for every main theorem.
- Gap_{18,1538} is sharp: Gap_{17,1538} and Gap_{18,1539} are both false.

## 3. Pen-and-paper chain

| link | status | where |
|---|---|---|
| Survival criterion / CF lemma: Gap for l ≥ 18, k ≤ 1538 and l ≥ 20, k ≤ 2592 (2592 exact) | PROVED-LEAN (also VERIFIED by audit A2) | REDUCTION §1, Lean |
| Model analysis (λ*, ρ, r, M_iid ≤ 2^(l−rk)), Thm 5.1 | PROVED-PAPER | REDUCTION §4–5 |
| CF_A[c] ⇒ T_c (two depths per window, C₀ = 3·2^r) | PROVED-PAPER (uses Ellison 1971 above (1+c)L > 2592) | REDUCTION Cor 9.3b |
| CF_A′[c] ⇒ T_c (any C > 3·2^r, no citation) | PROVED-LEAN | Spine.lean |
| CF_A[c] ⇒ CF_A′[c] for large L (via A′_L = A_L) | PROVED-PAPER, **CITED**: Ellison 1971, statement read in a secondary source | REDUCTION §9.3(iv); DCB_KAPPA "Ellison check" |
| CF_A at k = l+1 (margin ≥ 0.329 bits); CFA Thm 1 (k ≤ l + 9.99·log₂l − 47) | PROVED-PAPER, but **no count gain over Terras** (that needs m ≳ 30·log₂l) | CFA_HEAD §1 |
| 2-adic form, full-period identity; Plancherel + Cauchy–Schwarz: CF_A ⇐ COLL | PROVED-PAPER | CFA_HEAD §2, §8.1 |
| Lemma V: Var(h_m) ≤ 1.219·ρ^m (sets the budget at rate r; all (B**) rates drop by 0.025) | PROVED-PAPER | CFA_HEAD §8.1 |
| "Proved ceiling m ≤ 0.822l" for the ℓ² route | **WRONG as a proof**; it is only the range of COLL under a random-level model | CFA_HEAD §8.2 |
| COLL block identity, borrow coupling O(m⁴), T1/T3, tail congruence | PROVED-PAPER | ZU_DECAY §COLL-B; A2_DENSITY |
| Half-line form of (B) | a valid **alternative** route (rate 0.598, no (A) input) for m ≤ 0.4306·l; earlier "impossible" claim withdrawn | ZU_DECAY COLL-B.3 |
| o_p window: (B**) must hold over a large-deviation window of width ∼√(mL′) | PROVED-PAPER: window constant C_w = 0.44 | DCB_KAPPA §Frozen (D) |
| (A): suffix near-injectivity, 3-adic tail sieve, excess 2^(0.2172m) | PROVED-PAPER (mod ST) | A2_DENSITY T1–T5, §A2-loc |
| Theorem S (lower bound for short vectors of Λ(3^o, 2^K)) | PROVED-PAPER (mod ST) | SUBSPACE_LBEXP §3 |
| Triangle lemma T1 (every ε < 1/2) | PROVED-PAPER. No separation for ε > 1/6 | WH_CONSTANTS §2.1 |
| Lemma B: white 4-neighbour layer for ε < 1/4 | PROVED-PAPER. The ε > 1/6 contact is diagonal only | LARGE_EPS §1.1 |
| White exits T2 (ε < 1/13) | PROVED-PAPER | WH_CONSTANTS §2.2 |
| Lemma E: conditional white exits for ε < 1/5 | PROVED-PAPER; [1/5, 1/4) SKETCH | LARGE_EPS §1.3 |
| Change of measure removing κ_h | PROVED-PAPER except the near-zero occupation moment (U): SKETCH | WH_CONSTANTS §4.1 |
| Theorem R2 (two triangles) | PROVED-PAPER (mod ST) after the span fix; holds for all ε < 1/2 | SUBSPACE §8.1–8.2, audit A4 §5 |
| Bounded number R of triangles | structure PROVED (mod ST); bookkeeping SKETCH | SUBSPACE §8.4 |
| Staircase witness, carpet witness | about the **method**: both are consistent with every proved constraint. Staircase PROVED (method) at all ε < 1/2; carpet geometry PROVED, walk average SKETCH | LARGE_EPS §1.5–1.6, SUBSPACE §9 |
| **Prop M**: small-triangle exponential moment, supermartingale + Ville, no arithmetic | **PROVED-PAPER** | LARGE_EPS §2.2–2.3, corrected in DCB_KAPPA §Frozen |
| **H_S**: coverage by triangles of size > S | **OPEN** | DCB_KAPPA §Frozen (statement) |
| DCB_κ (older, stronger hypothesis; implies H_S) | OPEN | DCB_KAPPA §2 |
| (B**) at rate b ⇐ H_S + Prop M (or DCB_κ) | SKETCH: shell-reduction transcription and constants | SUBSPACE §5.1; WH_CONSTANTS §6 |

**Failure-rate requirement.** The failure probability in H_S must have rate I > b·c·ln2/(1−c) nats per position. At c = 0.104 that is I > 0.0146. "Exponentially small" alone is not enough (LARGE_EPS §2.5).

**Arithmetic content of the gap.** The staircase is about l^0.4 simultaneous near-coincidences η ≡ 3^(j_k)·r_k (mod 2^(K_k)) in one ×2×3 orbit, on a slope-p* ladder (LARGE_EPS §3).

## 4. Rate ledger for (B**)

| input for (A) | (B**) rate b |
|---|---|
| (A) at the floor (needs the A2-loc cross-class inequality, OPEN) | 0.0729 |
| **A2-loc P1 (PROVED mod ST): current** | **0.1815** |
| T4 (PROVED mod ST) | 0.2310 |

The frequency height is H = 2 + b/0.332, so H = 2.547 at b = 0.1815.

## 5. The constant c (all CONDITIONAL; formula SKETCH)

c = δ / ( b + δ(1 + Hβ/(1−κ)) ).
- β = 1 is the pointwise value.
- β = 0.6 is a data fit, not derived.

| hypothesis | β = 1 | β = 0.6 |
|---|---|---|
| DCB_κ, ε = 0.21 | 0.104 | 0.127 |
| DCB_κ, re-optimised in ε | 0.1055 (ε ≈ 0.235) | 0.134 (ε ≈ 0.26) |
| H_1.39 + Prop M (weaker) | 0.032–0.043 (depends on the unknown κ_med) | 0.034 |

- **Route ceiling.** c < 1/(1 + Hβ) ≈ 0.28 at β = 1. c ≈ 0.4 needs new ideas: a smaller H, and cancellation beyond threshold whiteness.
- **Route (f) by-product.** DCB_κ is needed only up to height ≈ 1.78m (ROUTE_F §4.2, SKETCH, bulk o_p only). This is not adopted in the frozen statement.

## 6. Statement we can stand behind today

**Proved in Lean:**
- T_c follows from CF_A′ at the two depths L + ⌊cL⌋ and L + ⌊c(L−1)⌋ − 1, for all large L;
- this implication needs no Diophantine citation.

**Proved on paper:**
- CF_A at linear depth reduces, modulo the p-adic Subspace Theorem (ineffective N₀), to (B**) at rate 2^(−0.1815m), uniformly over the o_p large-deviation window;
- (B**) rests on the single open hypothesis H_S;
- its small-triangle complement, Prop M, is proved.

**Seams and conditional constants:**
- Moving from CF_A to CF_A′ for L > 2592 uses Ellison 1971 (cited).
- Granting the stronger DCB_κ: c ≈ 0.10–0.13, exponent ≈ 0.945.
- Granting only H_1.39: c ≈ 0.03–0.04.

**Along the H_S route, proved unconditionally today:** nothing that beats Terras's N^(1−r).

**Outside the H_S route (see §0; updated 2026-11-29):** a power saving past N^(1−r) is proved on paper with an ineffective N₀ (α = 0.9488094, given a cited Ridout/Subspace-type input), and a tiny effective one (δ_E ≈ 10^(−470.4), given a cited Baker-type bound). Both have only internal checks so far.

## 7. Other inputs the route still carries

- (U), the near-zero occupation moment (WH_CONSTANTS §4.1). SKETCH.
- The (B**) shell reduction (SUBSPACE §5.1): a transcription of ZU_DECAY Prop 2.4. SKETCH; Prop 2.4 itself is VERIFIED.
- The p-adic Subspace Theorem (CITED; ineffective).
- Ellison 1971, |2^x − 3^y| > 2^x·e^(−x/10) for x ≥ 28 (CITED). The statement was read in Waldschmidt, arXiv 0908.4031 §2.2.2; the primary scan has not been read.

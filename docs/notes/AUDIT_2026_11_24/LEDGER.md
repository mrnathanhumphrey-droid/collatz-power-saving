# Audit ledger — deterministic exponent past the Terras head (2026-11-24)

Sources: A1_scope.md, A2_reduction.md, A3_coll.md, A4_arith_wh.md (independent auditors, hand-checked, no compute).

## Target statement (T_c)
∃ explicit c > 0 and ineffective N₀ (Subspace) such that for all N ≥ N₀:
#{n ∈ [N,2N) : σ(n) > (1+c)·log₂N} ≤ 3·2^r·N^{1 − r(1+c)} (≈ 3.106; corrected from "3.1" by the fix pass, Cor 9.3b),  r = 1 − H₂(log₃2) = 0.050045 = D(p*‖½).
σ = first t ≥ 1 with T^t(n) < n, T = shortcut map. Exponent = independent-parity benchmark (asks real tail to MATCH model).

## Status
| link | status | source |
|---|---|---|
| Survival criterion / CF lemma: Gap for l≥18,k≤1538; l≥20,k≤2592 (2592 exact) | VERIFIED | A2 |
| Model analysis (λ*, ρ, r, M_iid ≤ 2^{l−rk}), Thm 5.1 | VERIFIED | A2 |
| CF_A at depth k ⇒ count 2^{l−rk}; [N,2N) via two depths, C₀<3.1 | VERIFIED (corollary not yet written in any file) | A1 |
| CF_A at k=l+1 (margin ≥ 0.329 bits); CFA Thm 1 (k ≤ l+9.99log₂l−47) | VERIFIED — but adds no count gain over Terras (needs m ≳ 30 log₂l) | A2 |
| 2-adic form, full-period identity, Plancherel+CS (§8.1) | VERIFIED | A2 |
| CFA §8.2 "proved" upper limit m ≤ 0.822l | WRONG as a proof (drops −1; needs unproved Var lower bound) — it is only COLL's range | A2 |
| Var(h_m) ≤ 1.219·ρ^m (new, 2 lines) | VERIFIED → rigorous budget at rate r, all (B**) rates −0.025 | A2 |
| CFA §3.1 monotonicity direction | CORRECTABLE: assume EQ at all m′ ≤ m | A2 |
| COLL block identity, borrow coupling O(m⁴), T1/T3, tail congruence, all exponents | VERIFIED | A3 |
| "rate 0.55 / half-line 0.598 impossible" | WRONG — half-line route is a valid alternative (no (A) input) for larger m | A3 |
| o_p window: (B**) must hold over LD window width ~√(ml) | CORRECTABLE / hidden strengthening of the hypothesis | A3 |
| (A) suffix near-injectivity, A2-loc tail sieve (excess 2^{0.2172m}) | VERIFIED mod Subspace | A3 |
| Theorem S / LB_exp | VERIFIED mod Subspace (Bilu Thm 2.3) | A4 |
| New triangle lemma T1 (all ε < 1/2) | VERIFIED (no separation for ε > 1/6) — + Lemma B: 4-neighbour white layer for ε < 1/4, PROVED; the ε > 1/6 contact is diagonal (LARGE_EPS 11-25) | A4, LE |
| White exits T2 (ε < 1/13) | VERIFIED — + Lemma E: conditional white exits for ε < 1/5 with c_ex table, PROVED ([1/5,1/4) SKETCH) (LARGE_EPS 11-25) | A4, LE |
| Change of measure removing κ_h | VERIFIED mod (U) near-zero occupation moment | A4 |
| Theorem R2 | CORRECTABLE: (F2)/ordering unjustified; span fix given; then holds for all ε < 1/2 | A4 |
| Staircase witness (§9), route (d) reduction (§10) | VERIFIED as statements about the method. Staircase survives at ALL ε < 1/2; carpet witness (drift-free, plane-filling): geometry PROVED, walk-average SKETCH (LARGE_EPS 11-25) | A4, LE |
| DCB_κ (medium-triangle chain bound + black-fraction LD), uniform over o_p window | OPEN — re-cut (LARGE_EPS 11-25) as **Prop M (PROVED: small-triangle exponential moment, no arithmetic) + H_S (OPEN: coverage from triangles of size > S; strictly weaker than DCB_κ)**. Failure probability must have rate I ≥ b·c·ln2/(1−c) (≈ 0.0146 nats/position at c = 0.104), not merely "exponentially small". Staircase arithmetic = ~l^{0.4} simultaneous near-coincidences in one ×2×3 orbit. | A1, A4, LE |

## Rate ledger for (B**) (rigorous budget, after A2's Var bound)
| input for (A) | rate |
|---|---|
| (A) at floor (needs A2-loc cross-class inequality, open) | 0.0729 |
| A2-loc P1 (proved mod Subspace) — CURRENT | **0.1815** |
| T4 (proved mod Subspace) | 0.2310 |
Frequency height H = 2 + rate/0.332 → H = 2.547 at 0.1815.

## Constant c (all CONDITIONAL on DCB_κ)
c = δ/(budget + δ(1 + Hβ/(1−κ))), δ ≈ 0.0429 at ε = 0.21, κ = 2ε (back-solved from A4's reproduced ledger).
- budget 0.1815, H 2.547: c ≈ 0.104 (β=1), ≈ 0.127 (β=0.6). Exponent ≈ 1 − r(1+c) ≈ 0.945.
- (LARGE_EPS 11-25) Re-optimised under DCB_κ: c ≈ 0.1055 (β=1, ε≈0.235), 0.134 (β=0.6, ε≈0.26).
- (LARGE_EPS 11-25) Under the WEAKER hypothesis H_{1.39} + Prop M: c ≈ 0.032–0.043 (β=1, depends on κ_med), 0.034 (β=0.6). Route (f) by-product: DCB_κ needed only to height ≈ 1.78m (ROUTE_F 11-25).
- Route upper bound 1/(1+Hβ) ≈ 0.28. c ≈ 0.4 needs new ideas (smaller H, cancellation beyond threshold whiteness).

## Statement we can stand behind today
Proved: T_c follows from CF_A at depth (1+c)l (two depths per window). CF_A at linear depth reduces, mod Subspace (ineffective N₀), to (B**) at rate 2^{−0.1815m}, uniformly over the o_p LD window, which rests on the single open hypothesis DCB_κ. Granting DCB_κ, c ≈ 0.10–0.13, exponent ≈ 0.945, matching the iid benchmark. Proved unconditionally today: nothing beating Terras's N^{1−r}.

*(Pointer added 11-24 by the fix pass: DCB_κ is stated precisely in `../DCB_KAPPA_2026_11_24.md`. All edits from this audit are listed in `CHANGELOG.md`.)*

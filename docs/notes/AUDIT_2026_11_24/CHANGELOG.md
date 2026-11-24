# CHANGELOG: fix pass on the 11-24 audit (2026-11-24)

Scope: apply every CORRECTABLE fix and WRONG-claim correction from A1–A4 in place. No compute was run, and no new mathematics was added beyond what the audits specify. One exception: the arithmetic needed to restate audit numbers at the current budget, marked "(arithmetic)". Each edit is marked inline with "(AUDIT 11-24: <auditor> <item>)". Old text is struck through (~~…~~) or kept with an annotation, never deleted. Claims the audits VERIFIED are unchanged. No tag was raised beyond what the audits support.

Files: RED = REDUCTION_LD, CFA = CFA_HEAD, ZU = ZU_DECAY, A2D = A2_DENSITY, SUB = SUBSPACE_LBEXP, WHC = WH_CONSTANTS (all `*_2026_11_24.md` in `docs/notes/`).

---

## Verification finding while writing Cor 9.3b (please read)
- **$C_0$ is $3\cdot2^r=3.1059$, not $<3.1$.**
  - $2^r=1.035297$, so $2^r+2^{1+r}=3.1059$.
  - A1 §2(c) and the ledger's target statement say $C_0<3.1$. The proof gives $C_0<3.106$, and the bound is tight in the limit $N\downarrow2^l$.
  - RED Cor 9.3b states $3\cdot2^r$. I did **not** edit A1 or the ledger's "3.1". If you want the target to read "3.11", that is a one-character change for the ledger.

---

## REDUCTION_LD
| § | before → after | audit item |
|---|---|---|
| header (after the "§1–§8" bullet) | (none) → note: all-$k$ CF_A is the Collatz-strength extreme; $T_c$ consumes CF_A[c] via the new Cor 9.3b | A1 §2(a), L0 |
| Prop 1.5, last bullet | "$A'_l=A_l$ for 19 ≤ l ≤ 1538" → struck; **19 ≤ l ≤ 2592**, with reason | A2 §1 / item 4 |
| §9.2 heading | "The main conjecture" → annotated: the Collatz-strength extreme, not the input to $T_c$ | A1 §2(a) fix |
| §9.3 table, row (ii) | range 19 ≤ l ≤ 1538 → **19 ≤ l ≤ 2592** | A2 item 4 |
| §9.3 proof of (ii) | "for 19 ≤ l ≤ 1538" → "and in fact for 19 ≤ l ≤ 2592" | A2 item 4 |
| §9.3 proof of (iv) | "for every $t\le l$" → "$28\le t\le l$" + note: $t<28$ is covered by Lemma 1.4(a) ($\mathrm{Gap}_{l-1,27}$, l ≥ 19); also "l > 1538" → "l > 2592 suffices" | A2 §3 row (iv); A2 item 4 |
| §9.3 "What is unconditional" | "coincide for 19 ≤ l ≤ 1538" → **2592** | A2 item 4 |
| §9.3, **new Corollary 9.3b** | (missing) → **CF_A[c] ⇒ $T_c$**: statement, input CF_A[c] (two depths per window), full proof (Gap at the depths used: Lemma 1.4(a), or Ellison for t ≥ 28 with a check for c ≤ 1; the $W_l$ and $W_{l+1}$ parts; sum; threshold), notes on the constant, why two depths, status | A1 §2(a)–(c), L0, L2; task 2 |
| §9.9 red team 2 | "$A'_l=A_l$ only for l ≤ 1538" → **19 ≤ l ≤ 2592** | A2 item 4 |

## CFA_HEAD
| § | before → after | audit item |
|---|---|---|
| §0, after the summary table | (none) → scope note: Thm 1 VERIFIED but gives no count gain over Terras (needs $m\gtrsim30\log_2l$); pointer to RED Cor 9.3b | A2 §5(b); ledger row |
| §3.1, first bullet | "EQ(l,m;1/Q_l) ⇒ CF_A(l,k) ∀k ≤ l+m ($h$ monotone)" → struck; **assume EQ(l,m′;1/Q_l) for every m′ ≤ m** (monotonicity runs the wrong way) | A2 §4 / item 3 |
| §3.2, linear-range bullet | 1.82 δl kept → note: with Lemma V the constant is **1.905 δl** | A2 §4 row §3.2 |
| §8.1 data bullet | "Var decays at rate at most r (SKETCH)" → struck; replaced by **Lemma V (new, PROVED): Var(h_m) ≤ E h_m² ≤ (3/2)^λ ρ^m ≤ 1.219 ρ^m**, with A2's proof; A3's weaker Var ≤ 1.486; budget consequence: rigorous rate r, not 2r; all (B**) rates −0.025 | A2 §5 / item 2; A3 §1 |
| §8.2 heading + body | "Ceiling of the ℓ² route. PROVED", "$m\le0.822l$" → **WRONG as a proof** (drops the −1 in $2^mS_2-1$; needs an unproved Var lower bound); struck; restated as **the range of COLL$_K$** (0.8613 l with Lemma V); the proved obstruction sits near 0.904 l − log₂ l | A2 §5 / item 1 |
| §8.3 | (none) → Popoviciu note; **with Lemma V, m ≤ 0.8613 l** given COLL$_K$; stale-tag note: the range is conditional on COLL$_K$, and the same-prefix term does not fit COLL$_K$ as written (ZU COLL.6 #1) | A2 §5 row 8.3; A1 M5 |
| §8.4 item 3 | (none) → with Lemma V: $t_0\ge1.581m$, **m ≤ 0.632 l** | A2 §5 row 8.4.3 |
| §8 "Answer in one line" | "linear range m ≤ 0.822 l" → note: the COLL$_K$ range, not a proved ceiling; 0.8613 l with Lemma V | A2 items 1–2 |
| §8.6 table, ℓ² row | 0.822 l → + "0.8613 l with Lemma V" | A2 item 2 |
| §8.7 red team 2, 3 | "uses Var = Θ(1)", "Var decay SKETCH; ceilings depend on it" → Var upper bound PROVED (Lemma V); 0.632 l rigorous; 0.822/0.861 are COLL$_K$ ranges | A2 items 1–2 |

## ZU_DECAY
| § | before → after | audit item |
|---|---|---|
| Notation (top) | (none) → notation-clash note (ρ, β, λ, ε each used two ways). Flagged in place, not renamed | A3 §0 |
| §0 table, WH status row | (none) → pointer: the chain's form is DCB_κ, see DCB_KAPPA file | A1 L10, A4 |
| Prop 2.4 | "shell −1 = the single centred representative" → **the representatives (two: ξ′, ξ′−2^m)**; CHECK's C ≤ 18 and t ≤ l | A4 §7 / §5 wording |
| WH.3 heading | "PROVED by transcription" → struck; **GAP, now unneeded** (T1/T2 replace it) | A4 §2 |
| WH.7 end | (none) → DCB(β,C₀) is the deterministic DCB$_R$ form; the chain uses DCB_κ (pointer); WH.5/WH.6 only hold for ε < 1/13 | A4 §3, §6; A1 L10 |
| WH.8 "Where the for-every-ξ bites" | "Shell −1 is a single η … one per ξ" → **two representatives per ξ** | A4 §5 wording |
| COLL.2 | (none) → with Lemma V the threshold is m ≤ 0.4627 l (arithmetic) | A3 §2; A2 item 2 |
| COLL.3 (β-COLL) | error term $O(Q_l^{-2}2^{-0.1m})$ → **$O(l\cdot Q_l^{-2}2^{-0.1m})$** (same-prefix diagonal, $\mathbb P(o_p)^{-2}=O(l)$); "every bulk $o_p$" → **LD window of width ~√(ml)** | A3 §2 COLL.3; A3 §4 B.5 / §7 |
| COLL.4 lever 4 | "bulk #{o} = O(√l log l), tails negligible" → struck; false at linear m (window ~√(ml)); conclusion kept via #{o} ≤ l (≤ log₂ l bits) | A3 §2 COLL.4 |
| COLL.6 #1 | (none) → Var caveat favourable: Var ≤ 1.486, indeed ≤ 1.219ρ^m; threshold 0.4627 l | A3 §1; A2 item 2 |
| COLL-S.3 budget | "trivial (A) needs 0.55, beyond the cap, impossible" → **WRONG**; struck; corrected: at the cap boundary for m ≈ 0.45 l, inside it below; "other split … also beyond the cap" struck the same way; "(A) at poly loss is necessary" annotated as withdrawn; note on the 0.148 slip | A3 §3 S.3 |
| COLL-S.4 | "$C_s\in[0,3^km/2]$" → struck; **$C_s<(k/3)3^k2^{v_p}$** (superseded by A2D T2) | A3 §3 S.4 |
| COLL-B.0 | "half-line form provably does not suffice" → **WRONG (absolute)**; struck; **valid alternative road into COLL**: rate 0.598, no (A) input, inside the cap for m ≤ 0.4306 l; (B**) rate ledger table added (0.0979/0.2560/0.2065 → 0.0729/0.2310/**0.1815**) | A3 §4 B.3; A2 §5(c) / item 2 |
| COLL-B.3 "Why the half-line form is not enough" | "beyond the Parseval cap" and "threshold must be absorbed" → struck; computation VERIFIED; beyond the cap only for m > 0.4306 l; recorded as a valid alternative road | A3 §4 / §7 |
| COLL-B.5 | rate 0.0979 → note: floor 0.0729; current $2^{-0.1815m}A^{-1/2}Q_l^{-1}/\mathrm{poly}$; $o_p$ tail: (B**) must hold uniformly over an LD window of width ~√(ml) (hidden strengthening, carried into DCB_κ; $c'$ GAP); data heuristic at rate 0.0729 gives 0.414 l | A3 §4 B.5; A2 §5(c); A1 M3 |
| COLL-B.6 #3 | (none) → Var Θ(1) caveat favourable; budget rigorous; rates −0.025 | A3 §1; A2 item 2 |

## A2_DENSITY
| § | before → after | audit item |
|---|---|---|
| §0 T4 row | pointwise max fibre $1+\tfrac23Ak2^{v_l}$ → **$1+\tfrac43Ak2^{v_l}$** | A3 §5 T4 |
| §0 T5 row | "for m ≤ 0.451 l" → struck (not used; true limits: cap 0.6385 l at 0.256, $o_p$ tail); rate → 0.2310 (Lemma V) / **0.1815** (A2-loc) | A3 §5 T5; A2 item 2 |
| §0 after "Update" | (none) → box: all rates used $e_B=2r$; with Lemma V every rate −0.025 (0.0729 / 0.2310 / **0.1815**); bd_arcs ranges not re-fit; LD window; DCB_κ pointer | A2 §5(c) / item 2; A3 §0, §4 B.5 |
| §4 pointwise form | 2/3 → **4/3** (count on [−C,C] is 1+4AC/2^m) | A3 §5 T4 |
| §5 bullets | rate 0.256 → + 0.2310 with Lemma V; new bullet: the 0.451 l restriction is not used; true limits (cap 0.6385 l / 0.6865 l / 0.7135 l at 0.1815 (arithmetic); $o_p$ tail; trivial range); $o_p$ LD window | A3 §5 T5; A2 item 2; A3 §4 B.5 |
| §5 "Status of COLL" | (none) → current rate 0.1815; DCB-chain is the structured part of DCB_κ (pointer) | A2 item 2; A1 L10 |
| §8 red team 3 | Var Θ(1) → proved upper bound (Lemma V); rates −0.025 | A3 §1; A2 item 2 |
| A2-loc.0 P1 row | "4.6A" → struck; **≈ 3.06A**; needs A ≤ 2^{0.787τ} (ineffective) | A3 §5 A2-loc.3 |
| A2-loc.0 requirement row | 0.2065 → + **0.1815 with Lemma V** (was 0.2310; target 0.0729); data ranges noted as old-budget | A2 item 2 |
| A2-loc.3 second part | $\mathbb E z^{\mathbb R}_\tau\le\tfrac13\cdot1.1588^\tau$ → struck; **$1.32\cdot1.1588^\tau$**; "dominated by the diagonal" needs A ≤ 2^{0.787τ} (asymptotic, ineffective) | A3 §5 A2-loc.3 |
| A2-loc.3 Result | (none) → size-term constant ≈ 3.06A, not 4.6A; exponents unchanged | A3 §5 A2-loc.3 |
| A2-loc.3 Rate / Parseval | 0.2065 → + **0.1815**; cap holds to 0.6865 l, not just 0.451 l | A2 item 2; A3 §5 |
| A2-loc.6 #1, #3 | "did not cross-check 4.6" → cross-checked (3.06A; 1.32); budget now rigorous; rate 0.1815 | A3 §5; A2 item 2 |

## SUBSPACE_LBEXP
| § | before → after | audit item |
|---|---|---|
| §0 after "(B) does not follow" | (none) → status box: rate 0.1815 with $A^{-1/2}$; $H=2.547$ via $t_0=\text{rate}\cdot m/0.332$; (A) PROVED mod ST with excess (stale "(A2)+composed Beatty" claims); DCB-chain = structured part of DCB_κ; R2 VERIFIED after the span fix | A1 L8–L11, M2, M5; A4 |
| §4.2 caveat | "(A) also needs (A2) … composed-Beatty … Subspace closes (A1) only" → struck; superseded by A2D T1–T4 + A2-loc P1 | A1 M5 |
| §5 (B**) display | (none) → current requirement $2^{-0.1815m}A^{-1/2}Q_l^{-1}/\mathrm{poly}$, uniform over the $o_p$ LD window | A1 M1/M5; A2 item 2; A3 §4 B.5 |
| §5.1 | (none) → $t_0$ tied to the rate: 0.547m at 0.1815, needs m ≤ 0.646 l (arithmetic); "$\log_2\lvert\eta\rvert\le2.3m$" → $Hm$, **H = 2.547**; "shell −1 is a single η" → **two representatives** | A1 M2; A4 §5 wording |
| §6 "What this moves" | "(A) still needs (A2) and composed-Beatty"; "chain bound, plus (A2)" → struck/annotated; (A) PROVED mod ST; open input is DCB_κ | A1 M5, L10 |
| §7 red team 2 | (none) → composed map resolved by A2D T1 | A1 M5 |
| §8 setting | "so $a_1<a_2$, i.e. $K_1>K_2$" → struck; ordering unjustified (floor entry); h ≤ 2.547m | A4 §5; A1 M2 |
| §8 facts (F2) | (F2) → struck; unjustified; not used | A4 §5 |
| §8.2 Step 1 | mod $2^{K_2}$ → read mod $2^{\min K_i}$; no ordering needed | A4 §5 |
| §8.2 (E1) | (none) → VERIFIED with either sign of d | A4 §5 |
| §8.2 (E3) | the (F1)+(F2) bound $c_1+c_2\le(K_1-K_2)+(K_2-\rho_2)$ → struck; **span fix** written (4 steps: $v_2(u_i-\eta)\ge K_{\max}-C$ for both i; the exact case; Theorem S for both; span $[\min a_i,N_c-\min\rho_i)$ gives $c_1+c_2\le K_{\max}-\min\rho_i\le h+\varepsilon\log H+K_0+C$) | A4 §5 (R2 CORRECTABLE) |
| §8.2 Theorem R2 | "PROVED (mod ST) … met in order" → annotated: CORRECTABLE as first written; **VERIFIED (mod ST) after the span fix; holds for every ε < 1/2; no separation used**; "in order" → "in either order" | A4 §5 |
| §8.4 lift | (none) → same ordering dependence; apply the same span fix; status stays SKETCH | A4 §5 (§8.4) |
| §8.6 | (none) → budget/H are floor-case; DCB → DCB_κ at ε = O(1); constant in WHC §6.2 | A1 M1/M2 |
| §8.7 red team 2 | box truncation "not rechecked" → closed by A4 attempts 1–2 | A4 §1 |
| §9.4 | "Shell −1 is a single η" → **two representatives** | A4 §5 wording |
| §10 inputs | rate 0.256 (cap 0.638 l) → stale; 0.2065 (cap 0.6865 l) → **0.1815** | A1 M5; A2 item 2 |
| §0 route (d) bullet, §10.3 Positions | "every block lies above η's digits" → slightly overstated; overlap in $[c,h)$, ≤ $t_0$ bits; reduction VERIFIED | A4 §5 §10 row |
| §10.5 | (none) → stale inputs (0.256, H = 2.3, tiny δ); current conditional c ≈ 0.10–0.13 under DCB_κ | A1 M5/M1/M2 |

## WH_CONSTANTS
| § | before → after | audit item |
|---|---|---|
| after Notation | (none) → box: all c-values used budget 0.0979 and H = 2.3; consistent values 0.1815, H = 2.547; **c ≈ 0.104 (β = 1) / 0.127 (β = 0.6) at ε = 0.21, c ≈ 0.10–0.13, exponent ≈ 0.945, conditional on DCB_κ**; DCB_κ pointer | A1 M1/M2; A2 item 2; A4 §4; ledger |
| §0 table, c row | "≈ 0.13–0.14 (β = 1), ≈ 0.18 (β = 0.6); ≈ 0.043 (DCB$_R$)" → struck; **≈ 0.104 / ≈ 0.127**; 0.13–0.14 WRONG as a consistent SKETCH value; DCB$_R$ ≈ 0.022 at 0.2065 | A1 §6 verdict, M1–M2; A4 §4 |
| §0 table, route-ceiling row | ≤ 0.303 → + "≤ 0.282 at H = 2.547" | A1 M2 |
| §0 Main finding 2 | 2.3m, 0.0979 → struck; **2.547m, 0.1815** | A1 M1–M2; A2 item 2 |
| §1 L8 | 0.0979 "intrinsic" → CORRECTABLE: floor-case; proved (A) gives 0.2065; with Lemma V **0.1815** | A1 M1; A2 item 2 |
| §1 L10 | H = 2.3 → $H=2+\text{budget}/0.332$: **2.547** at 0.1815 (2.622 at 0.2065; 2.771 at 0.256) | A1 M2; A4 §4 |
| §4.1 $W_{\min}$ bullet | (none) → $W_{\min}$ must hold on every path; add the exceptional-set probability $e^{-c_*L'}$ | A4 §3 |
| §5 "no uniform-in-R bound … PROVED by this example" | "PROVED" → struck; CORRECTABLE: generic density 2ε is asserted; A4's fix (average over odd η in the shell, equidistribution via Theorem S); tag left at CORRECTABLE | A4 §4 |
| §5 DCB$_\kappa$ table row | (none) → pointer to DCB_KAPPA file (LD-window uniformity, exceptional set) | A1 L10; A3 §4 B.5; A4 §3 |
| §5 after the ε table | (none) → **recomputed table at budget 0.1815, H = 2.547** for ε = 0.18 … 0.30 (β = 1: 0.098–0.105; β = 0.6: 0.116–0.134); old table kept | A1 M1–M2; A2 item 2; A4 §4 |
| §6.2 | "c ≈ 0.138 …" → box with the consistent values (0.104 / 0.127, exponent 0.945, route bound 0.28, remaining corrections, conditional on DCB_κ, DCB$_R$ 0.022); first bullet struck; others kept for history | A1 §6, M1–M3; A4 §4; ledger |
| §6.3 | "c 0.138 → 0.149" annotated as old-budget; "Shell −1 is a single η per ζ" → struck; **two representatives per ζ** | A1 M1–M2; A4 §5 wording |
| §7 general form | (none) → box at 0.1815, H = 2.547: cap 0.282 (β = 1) / 0.396 (β = 0.6); c = 0.4 needs $\delta(0.6-0.4X)\ge0.0726$; X = 1.2 → δ ≥ 0.605, impossible (old "0.33" superseded); X = 1.0 → 0.363; X = 0.5 → 0.182; X = 0 → 0.121 (arithmetic, same formula as A4) | A1 M1–M2; A4 §4 |
| §7 (D) | (none) → budget consistent with the proofs is 0.1815 | A1 M1; A2 item 2 |
| §8 item 1, decision | "c ≈ 0.14 vs 0.04" → + "at the consistent budget: 0.10–0.13 vs ≈ 0.02" | A1 M1–M2; A4 §4 |
| §9 red team 1 | box truncation → closed (A4 attempts 1–2); (F2) → resolved by the R2 span fix | A4 §1, §5; A1 M4 |
| §9 red team 3 | (none) → confirmed weak point; consistent constants; $o_p$ LD window | A1 M1–M2; A3 §4 B.5 |

## New files
- `DCB_KAPPA_2026_11_24.md` (task 3). It states DCB_κ precisely, in one place:
  - frame and constants;
  - the hypothesis, uniform over the $o_p$ LD window of width ~√(ml), outside an event of probability $e^{-c_*L'}$;
  - its two parts: the medium-triangle chain bound (single triangle PROVED mod ST; R2 VERIFIED after the span fix; bounded R SKETCH; unboundedly many medium triangles GAP), and the black-fraction LD (HYPOTHESIS);
  - where it is consumed, and what it gives;
  - what the route carries that is not part of DCB_κ.
  - Status OPEN. Pointers to it were added in ZU (§0, WH.7), SUB (§0, §6, §8.6, §10.5), A2D (§0, §5), WHC (header, §4.1, §5, §6.2) and RED (header, Cor 9.3b).
- `AUDIT_2026_11_24/CHANGELOG.md`: this file.

## Audit folder
- `LEDGER.md`: one pointer line appended at the end (DCB_KAPPA file + this CHANGELOG). The audit reports A1–A4 are unchanged.

---

## Not applied, and why
- **A3 §0 rounding 0.90435 → 0.90432.** The audit labels this a rounding, not CORRECTABLE, and the effect is negligible. Left as is.
- **A3 §0 notation clashes.** Flagged in ZU's notation block rather than renamed across files. Renaming in place would obscure the history and risk errors.
- **A1 §4 novelty wording.** "Inselmann D estimates are our reconstruction" and "explicit exponent, ineffective threshold" concern `LIT_INSELMANN_2026_11_24.md` and outward wording. Those are outside the six target files, so not edited.
- **A4 §6 downstream separation.** SUB §5.3(iii) small triangles via exits fail above ε = 1/13. This is recorded in the DCB_KAPPA file ("ε range") and in the ZU WH.7 note. SUB §5.3(iii) itself is not annotated.
- **Data-heuristic ranges** (0.35 l, 0.367 l, 0.405 l) were computed at the old budget. A2's auditor did not audit the fits, so they are annotated, not re-fit. The one exception is A2's own figure: 0.414 l at rate 0.0729.
- **A1 M3** ($o_p$-window constant $c'$). This is a GAP in a constant and has no fix. It is noted in COLL-B.5, WHC §6.2 and the DCB_KAPPA file.

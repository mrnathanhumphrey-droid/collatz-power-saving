# Audit of the N₀ reduction, tier B (2026-12-29)

**The claim audited.** The n0red pass (our own code, no outside AI system) reports that, with the reproduced ternary certificate D₃(n) ≤ 4·3^{.00055n} and the templates re-certified at lower D floors, the theorem holds for every T = ⌊lg N⌋ ≥ **87,957,781** (previously 114,400,000). The exponent .9488094 and constant 1 are unchanged.

**Verdict: HOLDS** for the conditions checked below, with two qualifications (end of file).

## 1. Why T₀ was 114,400,000
R109's rescaled template-U step (R110 §8) required D ≥ 1.1·10⁸ − 1000. That is R106 Theorem 6's literal hypothesis T′ ≥ 1.1·10⁸, applied at X = min(T, B₁) ≥ T − m + 1. On its own it forces T ≥ 114,398,947, and this was the effective threshold. The 23.8-bit layout-IV margin was the binding ledger line, not the binding condition.

## 2. What changes in tier B
- **Layout IV uses ρ₃ = .00055** (the constant becomes 4, and the mixed constant 12). Then α_IV = .948460340853, and the margin at T₀ rises from 23.87 to 39,644.7 bits.
  - This was the only use of the old ρ₃ = .0019321 in the chain: R107 Theorem 4, i.e. (8). This is the first pass's finding; I agree from the proof map.
- **The literal "T ≥ 1.1·10⁸" hypotheses are replaced by what they actually need:** each template's certified D floor.
  - The floor enters the certificate only through err/D and the (r₀+1)/D terms. This is my reading of R106 §8.6 and of Lemmas 4–5 in RA §1, and it matches the vr148 Z3/Z4 code: Dmin appears only there.
  - So a certificate at a lower Dmin covers every D above it.
- **Re-certified floors:** U at 7·10⁷, E and E+ at 5.5·10⁷. The certified surpluses are U .0001995982, E .00010679358, E+ .00011802871 (171/171 checks).

## 3. The binding condition, derived by hand
The binding condition is **R107 (54), the B endpoint at layout IV**.
- (54) needs .63241T/(B₂ − 1000) ≤ .63255T/B₂, that is, B₂ ≥ 632.55/.00014 = 4,518,214.3.
- From (38): B₂ ≥ T − x_R + ⌈E₂⌉, with x_R ≤ ⌈K_IV − .084T⌉ and E₂ > 1. So B₂ ≥ ⌊.084T⌋ − m_IV + 2. I use the weaker ⌊.084T⌋ − m_IV, as the first pass did.
- Hence T ≳ 4,518,215/.051368 ≈ 87.96·10⁶.
- **The exact least threshold:**
  - my scan (vr157) gives **87,957,774**;
  - the first pass gives **87,957,781**.

  The 7-unit difference is only the floor convention for B₂. **Adopt 87,957,781**, the larger and more conservative value.

## 4. Independent check (vr157, our own code, written for this audit)
- **Script:** `effective/code/vr157_tierB_check.py`, sha256 fcaf64042be6a59e824d28f5c56e97b7e204f33963cc27f816c46dbb51967d91.
- **Full run 9/9 PASS**, 0.9 s, 0.02 GB. Log sha256 b235c64f30769661fbd7c7d61a0fa1fd49ab01b8f29ac6bc4d33f4fb81642e92.
- **Conditions re-derived from the proof statements**, not from the first pass's code:
  - the ledger lines: discards, layout IV (new ρ₃), alternatives I–III, and the union sum;
  - (54) B and C, and (61);
  - the template floors, and the ratio and band conditions of R106 Theorems 6–7 and R107 Lemma 6, with their 1000/T terms;
  - (f), and R110 surpluses (c) and (d).
- **At 87,957,781**, all hold. Margins include:

  | Condition | Margin |
  |---|---|
  | Discards | 421.39 bits |
  | Layout IV | 30,418.56 bits |
  | Alternatives I–III | 41.18 bits |
  | (61) | 2.69·10⁻⁶ |
  | (f) | 20,566.9 bits |
  | (54) B | barely positive (binding) |

- **Above it:** an exact scan of 200,000 values of T (every 50th) finds no failure. The ledger margins are increasing in T beyond this point (positive derivatives).
- **One fix of my own:** my first version used ⌊.084T⌋ − m_IV − 1 for B₂, which is weaker than (38) gives. That made the threshold fail spuriously, and I corrected it.

## 5. Reproductions of the first pass's runs (rerun by me, same scripts, new logs)
- **Re-certification:** `effective/code/n0red__n0_t148.py` (sha256 b7d8d38b…cac49dec), run with `--dmin=U=7e7,E=5.5e7,E+=5.5e7`. Result 171/171 PASS, with the same certified surpluses. Log `audit_t148_full.log`, sha256 2ea83a7c…c3213263.
  - My first attempt passed the argument in the wrong format. That run used the default floors and is discarded.
- **Template-U sweep:** `effective/code/n0red__n0_sweep.py` (sha256 6c11c661…4ac7f85c) over every X in [77,800,000, 110,000,009], 32.2 million values. It found 0 rounding ambiguities, and its minima equal the first pass's: m 620, v 33,682.332526, lo 949,017, hi 1,423,270. Log `audit_sweep_new_full.log`, sha256 38bc6e29…7b25658f. Tier B's rescaled X ≥ T − m + 1 ≈ 84.6·10⁶ lies inside this range.
  - **A slip of mine:** one call meant only to read the sweep's arguments started the full sweep, which was cut off when the output pipe closed. I checked afterwards that no process was left running.

## 6. Qualifications
1. **Coverage.** vr157 covers the conditions I re-derived (about 20). The first pass's n0_ledger lists about 45 more linear conditions — links (c), (d), (g), (h) and (i), (26), (71), the .04 allowance, the R109 §2 surpluses, and others — with thresholds below 8·10⁶. I have not re-derived each of those by hand.
   - **Before claiming 87,957,781 publicly, re-derive that list:** go through R109 §§10–17 and R110 for every T- or 1000/T-dependent inequality. This fits with the fresh third reading of the covering argument planned for the full proof.
2. **Restatement.** The proof must state the template theorems with their certified D floors in place of the literal "T ≥ 1.1·10⁸". This is a restatement of hypotheses, not new mathematics.

Tier C (80,983,572) needs a new, unaudited step, (61′), and is **not** covered by this audit.

## 7. Coverage pass (2026-12-29) — qualification 1 CLOSED
I worked through R110 §13's link-by-link table (links (a)–(j)) and every T-dependent deciding inequality in R110 §§4–8, §11 and §§14–15. Each was read in its exact printed form from the round text.

- **Structural gates (no T-dependence):**
  - (a) F₁ + τ ≤ d₀ and (b) H₂′ ≤ d₀ follow from the gates.
  - (i) holds because b is defined by a ceiling, so Lb − d₀ ∈ [32, 32 + L) for every T.
  - (j) is the exact covering, and its count is the ledger already checked in §4.
- **The R110 §8 template-U side conditions** are covered by the full sweep over X ∈ [77.8·10⁶, 110·10⁶] (§5).
- **Linear conditions:** 21, each in R110's printed form, checked by **vr157b**. The script is `effective/code/vr157b_links_check.py`, sha256 0e4c5d0ae4e569f85d9858304b074a64580afbd57d01461dc4359fcfeeb25264; the full run passed 40/40, log sha256 60af068dc8aaae8bc86a8780e4ac16d30f11b72961c19662edf3d2674bd0cea4.
  - Each reproduces R110's printed value at T₀, for example 110,740; 14,563,867; 10,995,627; 809,618; 27,397.368; 928,428; 1,859,493.08; 3,539,742; 78,049; 571,994.41; 187,659; 815,872; 190,484; 24,684 and 68,253.
  - Each holds at T₀′ = 87,957,781. Some margins there:

    | Condition | Margin at T₀′ |
    |---|---|
    | (c) IV height | 85,143 |
    | (e) | 20,602.5 |
    | (f) | 20,566.9 |
    | §5.2 B | 57,159.9 |
    | (37a) | 677.2 |
    | (26) | 146,453 |

  - Each one's own least threshold is at most 15.6·10⁶ (the largest is §5.2 B, at 15,603,489).

**Result.** Every T-dependent condition of the covering argument and of the ledger holds for T ≥ 87,957,781. The binding condition remains R107 (54) B. **Tier B is closed:** lg N₀ = 87,957,781, with exponent .9488094 and C = 1.

**Before publishing,** the proof must make the §6 qualification-2 restatement (template theorems stated with their certified D floors).

## 8. Tier C (2026-12-29): the new step (61′) — HOLDS

**The step.** In R107 (60), take R107's C tangent (slope .0376401, intercept −.00839365, endpoint 1.0402/t) together with **R106's** B tangent (slope .0373954, intercept −.0022513, endpoint .6332/y). This replaces R107's B tangent (59), whose endpoint (54) B was the tier-B binding condition.

**Hand derivation.**
- **Validity.** Each line is a supporting line of a convex function (vr149 and vr150 W2: f ≥ the line on x ∈ [.01, 1.1]), and each endpoint is checked separately:
  - R107's C endpoint needs (1.0401T + 1)/(c₁ − 1000) ≤ 1.0402T/c₁. With c₁ ≥ .255T − 2 this holds from about 4·10⁷.
  - R106's B endpoint needs .63241T/(B₂ − 1000) ≤ .6332T/B₂, that is, B₂ ≥ 633.2/.00079 = 801,519. With B₂ ≥ ⌊.084T⌋ − m_IV this holds from about 1.56·10⁷.
  - The B band reaches .6332/.051368 = 12.33, inside vr149's allowance band (β ≤ 13; allowance 1,438/D).
- **The division.** With coefficients a = 1 − .0376401 = .9623599 on t and b = 1 − .0373954 = .9626046 on y, we have at + by ≤ max(a, b)·(t + y). The finite loss stays < 1000 bits (509 with explicit allowances, as in (60)). So:

  **(61′)** t + y ≥ (1 − .032632 − .01064495 − 1000/T)/.9626046 ≈ .9938771, against .99406 in (61).
- **Downstream.** Only (12) consumes (9), so this is all that changes. It becomes **(12′)**: H₁ + H₂′ ≥ (.0373954·s′ − .0107163)T − c₀, a coefficient of about .02645027 instead of .02645697.
  - Then (e′) = (coef − .0262)T − 2000 − (rounding of 2d₀) > 0, and (f′) is the same minus 34 + L. Both have about 18,258 bits of margin at tier C.

**Check (vr158, our own code).**
- **Script:** `effective/code/vr158_tierC_check.py`, sha256 ba6da77a3d00f870724a911e5c6d40283fbc18ddb4132cb0a273da5aa9175536.
- **Full run 7/7 PASS**, 21.9 s, 0.02 GB. Log sha256 8f7047243d6ec4b965b2455cf25fb130f4ad8e7e32161c2927a56b99048c1ce0.
- **What it checks:** every tier-B condition (the vr157 set and all of the vr157b R110 links), with E1 replaced by R106's B endpoint and (61) replaced by (61′)/(12′). It also checks the template floors at tier C, including that the rescaled template-U range X ≥ T − m + 1 lies inside the swept range X ≥ 77,800,000.
- **Least T:**

  | α_new used | Least T | Margin there |
  |---|---|---|
  | R109's outward .948803222 | **80,987,222** | alternatives I–III ledger 1.5·10⁻⁶ bits; union 1 − Σ 2^{−M} = 1.05·10⁻⁶ |
  | exact .948803221734369 | **80,983,572** | — |

  Both are identical to the first pass's values. Every T in [80,987,222, +100,000) passes, and the ledger margins increase beyond that.

**Verdict.** Tier C HOLDS: the theorem holds for T ≥ 80,987,222 (outward constants).
- The binding condition there is the ledger of alternatives I–III itself, with essentially zero margin, as it must be at the least T.
- **For a statement with visible slack, use a round threshold**, for example lg N₀ = 81,000,000. The alternatives I–III margin there is (81,000,000 − 80,987,222)·5.89·10⁻⁶ ≈ .075 bits. With 82,000,000 it is ≈ 6.0 bits.
- **Going lower** needs α_new to fall, or the 2⁸⁰(T+2)¹⁶ prefactor (R109 §16) to be recounted.

**Decision (2026-12-29): the public statement uses lg N₀ = 82,000,000**, which leaves about 6.0 bits of margin on the binding alternatives I–III ledger. The exact proved minimum, 80,987,222 (with R109's outward α_new), stays in this audit.

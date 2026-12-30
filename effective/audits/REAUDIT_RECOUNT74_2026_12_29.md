# Audit of the recount of R109 (74), the prefactor of alternatives I–III (2026-12-29)

**Claim.** The recount74 pass (our own code, no outside AI system) found that R109's 2⁸⁰(T+2)¹⁶ is generous, with no undercount. The recounted bound is P(T) ≤ 2^{−64}(T+2)^{13.75} for T ≥ 7·10⁷. The exact value is lg P = 296.68, 296.95 and 303.55 at 80,911,989, 82,000,000 and 114,400,000, against R109's 500.32, 500.63 and 508.31.

**Verdict: HOLDS** on my hand reading and an independent rerun. The resulting T₀ is bound by coverage, not by counting.

## Hand checks
- **Terminal positions a and d are not free parameters.** A stratum fixes the counts and minima, so it fixes s_j, i and W. Those fix the short-vector box (24), hence the box's line and its primitive direction (R109 §6, (25)), hence u_B, a = v₂(u_B) and d = (q₀ − a)₊. R109 §16 says the same: "the short-vector line is determined by its actual lattice box". R109's table charged 2 powers of T+2 for them; those are spare.
- **The sieve factors enter to the 3/4 power.** Hölder over the four factors takes the fourth root of each of the three middle-block sieve bounds E_I = 12(1+8πT) (R109 (30)), giving (12(1+8πT))^{3/4}. R109 §16 itself writes this expression.
- **Ranges, each from the survivor or retained conditions** (R109 (3), and a ≥ −1):
  - u ∈ [b, Lb + 1];
  - the minimum positions range over their blocks;
  - the count at a minimum k: a_k ∈ [−1, a_start], so the width is ≤ (a_start + 1)/L. That is .021T + O(1) at cut starts (s_j − pj ≤ .021T), (L−1)b/L + O(1) for L₀, and a_T ≤ (.63241L − 1)T = .002346T for B′ (the minimum over [x*, T] is at most a_T);
  - endpoint counts: .021T at l and x*, and (.63241 − p)T = .00148T at T;
  - s_K and the two terminal counts: ≤ .63241T + m − p(K−1) + 1.
- **Independent recomputation of lg #strata for III at T = 80.9M:**

  | Parameters | Bits |
  |---|---|
  | u | 18.6 |
  | s_l, s_x* | 20.7 + 20.7 |
  | s_T | 16.9 |
  | s_K | 20.3 |
  | Minimum positions | 23.3 + 26.0 + 22.6 |
  | Minimum counts | 18.0 + 20.7 + 16.9 |
  | Terminal counts | 2 × 20.3 |
  | **Total** | **≈ 265.3** |

  The first pass gives 264.02 bits; mine agrees to 1.3 bits, because my widths are rounded.
- **Per-stratum constants.** π² (3.30) + 2^{z/L} (.49) + 4^{1/4}·3^{1/2} (1.29) + (12(1+8πT))^{3/4} (25.88) = 30.96 bits. The floors add 1.70 bits (R109 (73)).
- **The (41) perturbation** is a separate additive term of size 2^{−1.09·10⁶}: negligible.
- **Unions** are counted directly, as N_I + N_II + N_III, in place of ×3 and ×2.
- **Robustness.** Suppose the a, d point were wrong (+2 powers, about 52 bits) or the 3/4 power were wrong (+6 bits). The I–III margin at T₀ would still be about +145 bits.

## Taken as banked, as the first pass states
- The per-stratum inequality (1).
- E_I = 12(1+8πT) (R109 Lemma 4; RF §4).
- The I/II constant 4(2+8πT) (RA §5).
- The .021T retained deviation at the cuts used (R109 (3)–(4)).

Variant B (an unaudited sharper sieve constant, worth 3.48 more bits) is **not** used.

## Rerun
- `effective/code/recount74__recount74.py` (sha256 f036e5af79f76d3bf2d4a9a31c7833df91653ead701b9fa815490b82b206647d), rerun by me in full: 14/14 PASS, 36.8 s, 1 core. Log `audit_recount74_full.log`, sha256 565e87f6…3965ee9e. It differs from the first pass's log only in the timing lines.
- **Results reproduced exactly:**

  | Quantity | Value |
  |---|---|
  | lg #strata (III / I / II) at the three heights | as the first pass reported |
  | Least T₀ on the tier-C set with the recounted prefactor | **80,911,990**, bound by the template-U sweep coverage (X ≥ 77,800,000) |
  | Ledger-only least T | 46,225,100 |
  | Without the sweep-coverage line | 73,826,846 (E+ floor 5.5·10⁷) |
  | Least exponent, recounted, outward α_new | .94880684333 at 82,000,000; .94880587545 at 114,400,000 |
  | Margins at the stated exponent .9488094, at 82M | I–III +209.65 bits, discards +387.38 |

## Consequences
1. **At the planned public threshold lg N₀ = 82,000,000,** the I–III margin is now about +210 bits instead of about 6 bits.
2. **The exponent can be stated as .9488069 at lg N₀ = 82,000,000,** or .9488059 at 114,400,000, if wanted. That is the least exponent rounded up at the 7th digit. Its margins are thin at that digit and should be recomputed at the exact statement chosen.
3. **Further lowering of N₀ is a coverage question:** extending the template-U sweep, then re-certifying the E+ and other floors. The n0ext pass is working on it.

## Audit of the N₀ extension (n0ext pass), 2026-12-29 — HOLDS

**Claim.** With the recounted prefactor, plus coverage and floors extended, the theorem holds for T ≥ 46,225,100, with exponent .9488094 and C = 1. What binds there is the alternatives I–III ledger.

**Independent reruns** (by me, of the audited script copies in `effective/code/`, one at a time, 1 core):
- **Template-U sweep over X ∈ [44,000,000, 77,799,999]:** 33.8M values, 0 rounding ambiguities, PASS. Minima: m 334.33, v 19,013.132526, lo 536,719, hi 804,676, equal to the first pass's. Log `audit2_sweep_ext.log`. Coverage is now contiguous over [44·10⁶, 114.4·10⁶].
- **Re-certification at U 4·10⁷, E 3·10⁷, E+ 3·10⁷:** 171/171. Certified surpluses U .00019709722, E .00010339712, E+ .00011464008. Log `audit2_t148.log`.
- **B and C tangent allowances at a floor of 10⁴:** 33/33 and 52/52, with (58) = 506.07 and (60) = 511.07, both < 1000. Logs `audit2_t149.log`, `audit2_t150.log`.

**Our own threshold check, vr159** (`effective/code/vr159_n0ext_check.py`, sha256 cb21a2d1096365b8c74cf2974e44e976b5a30cd3bd4b6c5e711530b2ce86b73c; full run 9/9 PASS, 15.7 s; log sha256 46bb976eeedea198b7fe50a95f5489092981300a44e5e4adbd0842c61775e6ba):
- **Our own implementation of the recounted P_III,** from the audited factor list above, gives 296.6834, 296.9484 and 303.5537 at the three heights, the same as the recount.
- **The recount's clean form 2^{−64.431}(T+2)^{13.75} lies above our P_III** on T ∈ [4.6·10⁷, 1.24·10⁸], with least gap .096 bits.
- **The conditions:** the tier-C set of vr158, with the extended floors (U rescaled ≥ 4·10⁷; E, E+ and the Theorem 8 E ≥ 3·10⁷; B and C allowance floors ≥ 10⁴, with C counted in trits as the first pass noted) and sweep coverage X ≥ 44,000,000. It also includes the R110 links and the template ratio and band conditions.
- **Least T0 = 46,398,900.** This adds a deliberately cautious +1 bit for alternatives I and II, which the recount puts at about 2⁻³⁷ of III. Without that bit, the result is the first pass's 46,225,100. Below this, the I–III ledger and the union fail.
- **Above it,** a scan of 300,000 values of T passes, and the I–III margin is increasing (derivative 5.73·10⁻⁶).
- **Public candidates:** 47,000,000 holds with an I–III margin of 3.46 bits, and **48,000,000 holds with 9.22 bits**.

**Coverage of the condition list.** vr159 covers about 37 conditions. The first pass's list is larger: it adds template U's lower band .59, E's lower band .60, R107 Lemma 6's latest-cut β bounds, the (53)/(17) gates and the §8.2–8.3 continuous band forms. Those I didn't re-implement; each has its own threshold below 4.8·10⁶ according to its report, and none is near binding. All of them are linear, or ratios with 1000/T terms, as in the tier-B coverage pass.

**Verdict.** N₀ extension HOLDS. Assuming the audited recount, the theorem holds for **T ≥ 46,398,900** by our own check (46,225,100 without the cautious bit). For the public statement, 48,000,000 leaves 9.2 bits of margin.

**Next walls** (for the record; untested): R107's C-tangent endpoint at 40.8M (swapping in R106's C tangent would remove it), then E1′ / §5.2 B at 15.6M.


## Decisions (2026-12-30)

- **Public threshold: lg N₀ = 48,000,000** (I–III margin 9.22 bits). This supersedes the 82,000,000 chosen on 12-29 (REAUDIT_N0_TIERB, threshold decision). The proved minimum, T ≥ 46,398,900, stays here as the audited record.
- **Public exponent: .9488094 stays the headline.** The sharper exponents (.9488068 at 82M, .9488059 at 114.4M) go in as a remark, unaudited at the 7th digit.

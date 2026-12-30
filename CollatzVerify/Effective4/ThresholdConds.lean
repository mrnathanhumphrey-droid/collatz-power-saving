import CollatzVerify.Effective4.PrefactorIII

/-!
# The tier-C threshold side conditions hold for every T ≥ 48,000,000

Step 5 of batch 3. The tier-C side conditions of the N0 extension, from the threshold-check
script `effective/code/n0ext__n0ext_conds.py` (its exact forms; helpers lines 33–36 and 102). Each
row `add(name, ex, co)` means `ex(T) > 0` for its exact form `ex`; here each one is a theorem
`∀ T : ℕ, 48000000 ≤ T → 0 < expr` (or the same inequality with the constant moved across),
with no upper end on T.

The four ledger entries (`'L discards'`, `'L IV'`, `'L I-III recounted'`, `'L union'`) are
`Ledger.lean` / `PrefactorIII.lean` and are not repeated here. The 30 core conditions come first,
then the 23 further rows.

**Semantics.** T is a natural number. The script's `//` is ℕ division (`Nat.div`), so the layout
integers are `mIII` (m = 14⌊T/364⌋), `mIVc` (m_IV = 14⌊⌊32632T/10⁶⌋/14⌋), `d0III`, `lIII`, and
`B2c T = ⌊84T/1000⌋ − m_IV` is an integer (ℤ), exactly as in the script. Entries computed
only from integers (the floors and the B allowance) are stated in ℕ/ℤ and closed by `omega`.
Every other entry is the script's exact expression over ℝ, with p = `pStar` and L = `Real.logb 2 3`;
the reals `TT/26`, `1000/TT`, `F(2)/TT` are real divisions. `T - m` (an integer in the script) is
written `(T : ℝ) - (mIII T : ℝ)`, equal to the Python value since m ≤ T.

**Method.** Two-sided ⌊·⌋ bounds of the layout integers (`m_bds`, `mIV_bds`, `d0_bds`, `l_bds`,
`B2_bds`), the enclosures `pStar_mem` and `logb_two_three_mem`, the exact identity L·p = 1
(`L_mul_pStar`), explicit product hints, then `linarith`. Ratios are cleared with
`div_lt_iff₀` / `lt_div_iff₀` against a positive denominator; `1000/T` and `2/T` are bounded
from `T ≥ 48e6`.
-/

namespace CollatzVerify.Effective4

open Real CollatzVerify.Stopping CollatzVerify.Effective3

/-! ### The two layout integers not in `PrefactorIII` -/

/-- m_IV = 14⌊⌊32632T/10⁶⌋/14⌋ (the script's `mIV_of`). -/
def mIVc (T : ℕ) : ℕ := 14 * ((32632 * T / 1000000) / 14)

/-- B2 = ⌊84T/1000⌋ − m_IV, an integer (the script's `B2_of`, `(84*T // 1000) - mIV_of(T)`). -/
def B2c (T : ℕ) : ℤ := ((84 * T / 1000 : ℕ) : ℤ) - ((mIVc T : ℕ) : ℤ)

theorem mIV_bds (T : ℕ) :
    32632 * (T : ℝ) / 1000000 - 14 ≤ (mIVc T : ℝ) ∧ (mIVc T : ℝ) ≤ 32632 * (T : ℝ) / 1000000 := by
  have h1 : 1000000 * mIVc T ≤ 32632 * T := by unfold mIVc; omega
  have h2 : 32632 * T < 1000000 * (mIVc T + 14) := by unfold mIVc; omega
  have h1' : (1000000 : ℝ) * (mIVc T : ℝ) ≤ 32632 * (T : ℝ) := by exact_mod_cast h1
  have h2' : 32632 * (T : ℝ) < 1000000 * ((mIVc T : ℝ) + 14) := by exact_mod_cast h2
  constructor <;> linarith

theorem B2_cast (T : ℕ) :
    (B2c T : ℝ) = ((84 * T / 1000 : ℕ) : ℝ) - (mIVc T : ℝ) := by
  unfold B2c; rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

theorem B2_bds (T : ℕ) :
    0.051368 * (T : ℝ) - 1 ≤ (B2c T : ℝ) ∧ (B2c T : ℝ) ≤ 0.051368 * (T : ℝ) + 14 := by
  have h1 : 1000 * (84 * T / 1000) ≤ 84 * T := by omega
  have h2 : 84 * T < 1000 * (84 * T / 1000) + 1000 := by omega
  have h1' : (1000 : ℝ) * ((84 * T / 1000 : ℕ) : ℝ) ≤ 84 * (T : ℝ) := by exact_mod_cast h1
  have h2' : 84 * (T : ℝ) < 1000 * ((84 * T / 1000 : ℕ) : ℝ) + 1000 := by exact_mod_cast h2
  obtain ⟨hm1, hm2⟩ := mIV_bds T
  rw [B2_cast]
  constructor <;> linarith

/-! ### The core conditions, in order (ledger entries omitted) -/

/-- Script row `"E1' R106 B endpoint"`: `.6332·T·(B2 − 1000) − .63241·T·B2 > 0`. -/
theorem cond_E1' (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.6332 * (T : ℝ) * ((B2c T : ℝ) - 1000) - 0.63241 * (T : ℝ) * (B2c T : ℝ) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ T := by positivity
  obtain ⟨hb1, _⟩ := B2_bds T
  have h1 := mul_le_mul_of_nonneg_left hb1 hT0
  have h2 := mul_le_mul_of_nonneg_right ht hT0
  linarith

/-- Script row `'E2 (54) C'`: `1.0402·T·(c1 − 1000) − (1.0401·T + 1)·c1 > 0`, c1 = .255T − 2. -/
theorem cond_E2_54C (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 1.0402 * (T : ℝ) * ((0.255 * (T : ℝ) - 2) - 1000) -
      (1.0401 * (T : ℝ) + 1) * (0.255 * (T : ℝ) - 2) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hs : (0 : ℝ) ≤ (T : ℝ) - 48000000 := by linarith
  nlinarith [mul_nonneg hs hs]

/-- Script row `"(e')"`: `coef·T − 2000 − 2·d0 > 0`, coef = .0373954·s1 − .0107163,
s1 = (1 − .032632 − .01064495 − 1000/T)/.9626046. -/
theorem cond_e' (T : ℕ) (hT : 48000000 ≤ T) :
    0 < (0.0373954 * ((1 - 0.032632 - 0.01064495 - 1000 / (T : ℝ)) / 0.9626046) - 0.0107163) *
      (T : ℝ) - 2000 - 2 * (d0III T : ℝ) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hu : 1000 / (T : ℝ) * T = 1000 := div_mul_cancel₀ _ hT0.ne'
  set u := 1000 / (T : ℝ) with hu_def
  set s := (1 - 0.032632 - 0.01064495 - u) / 0.9626046 with hs_def
  have hs : s * 0.9626046 = 1 - 0.032632 - 0.01064495 - u := div_mul_cancel₀ _ (by norm_num)
  have hsT : s * 0.9626046 * T = (1 - 0.032632 - 0.01064495 - u) * T := by rw [hs]
  obtain ⟨_, hd2⟩ := d0_bds T
  linarith

/-- Script row `"(f')"`: `coef·T − 2000 − 2·d0 − 34 − L > 0`. -/
theorem cond_f' (T : ℕ) (hT : 48000000 ≤ T) :
    0 < (0.0373954 * ((1 - 0.032632 - 0.01064495 - 1000 / (T : ℝ)) / 0.9626046) - 0.0107163) *
      (T : ℝ) - 2000 - 2 * (d0III T : ℝ) - 34 - Real.logb 2 3 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hu : 1000 / (T : ℝ) * T = 1000 := div_mul_cancel₀ _ hT0.ne'
  set u := 1000 / (T : ℝ) with hu_def
  set s := (1 - 0.032632 - 0.01064495 - u) / 0.9626046 with hs_def
  have hs : s * 0.9626046 = 1 - 0.032632 - 0.01064495 - u := div_mul_cancel₀ _ (by norm_num)
  have hsT : s * 0.9626046 * T = (1 - 0.032632 - 0.01064495 - u) * T := by rw [hs]
  obtain ⟨_, hd2⟩ := d0_bds T
  obtain ⟨_, hL2⟩ := logb_two_three_mem
  linarith

/-- Script row `'floor U rescaled >= 4e7'`: `1000·⌊(T − m + 1)/1000⌋ − 4e7 > 0` (all integers). -/
theorem cond_floorU (T : ℕ) (hT : 48000000 ≤ T) :
    40000000 < 1000 * ((T - mIII T + 1) / 1000) := by
  unfold mIII; omega

/-- Script row `'U rescaled X inside sweep (>= 44,000,000)'`: `(T − m + 1) − 44000000 > 0`. -/
theorem cond_U_sweep (T : ℕ) (hT : 48000000 ≤ T) :
    44000000 < T - mIII T + 1 := by
  unfold mIII; omega

/-- Script row `'floor E >= 3e7'`: `1000·⌊⌊782T/1000⌋/1000⌋ − 3e7 > 0`. -/
theorem cond_floorE (T : ℕ) (hT : 48000000 ≤ T) :
    30000000 < 1000 * ((782 * T / 1000) / 1000) := by
  omega

/-- Script row `'floor E+ >= 3e7'`: `1000·⌊⌊745T/1000⌋/1000⌋ − 3e7 > 0`. -/
theorem cond_floorEplus (T : ℕ) (hT : 48000000 ≤ T) :
    30000000 < 1000 * ((745 * T / 1000) / 1000) := by
  omega

/-- Script row `'floor E in Thm 8 (X=T-m) >= 3e7'`: `1000·⌊(T − m)/1000⌋ − 3e7 > 0`. -/
theorem cond_floorE_thm8 (T : ℕ) (hT : 48000000 ≤ T) :
    30000000 < 1000 * ((T - mIII T) / 1000) := by
  unfold mIII; omega

/-- Script row `'B allowance floor B2-999 >= 1e4'`: `B2 − 999 − 1e4 > 0` (B2 an integer). -/
theorem cond_B_allow (T : ℕ) (hT : 48000000 ≤ T) :
    (0 : ℤ) < B2c T - 999 - 10000 := by
  unfold B2c mIVc; omega

/-- Script row `'C allowance floor c1/L-999 >= 1e4'`: `c1/L − 999 − 1e4 > 0`, c1 = .255T − 2. -/
theorem cond_C_allow (T : ℕ) (hT : 48000000 ≤ T) :
    0 < (0.255 * (T : ℝ) - 2) / Real.logb 2 3 - 999 - 10000 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨hL1, hL2⟩ := logb_two_three_mem
  have hL0 : 0 < Real.logb 2 3 := by linarith
  have h : (10999 : ℝ) < (0.255 * (T : ℝ) - 2) / Real.logb 2 3 := by
    rw [lt_div_iff₀ hL0]; linarith
  linarith

/-- Script row `'B band .6332/y <= 13'`: `13 − .6332·T/B2 > 0`. -/
theorem cond_B_band (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 13 - 0.6332 * (T : ℝ) / (B2c T : ℝ) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨hb1, _⟩ := B2_bds T
  have hB : (0 : ℝ) < (B2c T : ℝ) := by linarith
  have h : 0.6332 * (T : ℝ) / (B2c T : ℝ) < 13 := by
    rw [div_lt_iff₀ hB]; linarith
  linarith

/-- Script row `'(c) IV height'`: `1.0401·T − (T + .0065·T + m_IV) > 0`. -/
theorem cond_c_IV (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 1.0401 * (T : ℝ) - ((T : ℝ) + 0.0065 * (T : ℝ) + (mIVc T : ℝ)) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨_, h2⟩ := mIV_bds T
  linarith

/-- Script row `'(c) direction'`: `.218·T − m − .0065·T − d0 − m_IV − 3 > 0`. -/
theorem cond_c_dir (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.218 * (T : ℝ) - (mIII T : ℝ) - 0.0065 * (T : ℝ) - (d0III T : ℝ) - (mIVc T : ℝ) - 3 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨_, hm2⟩ := m_bds T
  obtain ⟨_, hd2⟩ := d0_bds T
  obtain ⟨_, hv2⟩ := mIV_bds T
  linarith

/-- Script row `'(d)'`: `.084·T − 2m − 2 > 0`. -/
theorem cond_d (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.084 * (T : ℝ) - 2 * (mIII T : ℝ) - 2 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨_, hm2⟩ := m_bds T
  linarith

/-- Script row `'(f) independent'`: `l − 3m − .0065·T − 2 > 0`. -/
theorem cond_f_indep (T : ℕ) (hT : 48000000 ≤ T) :
    0 < (lIII T : ℝ) - 3 * (mIII T : ℝ) - 0.0065 * (T : ℝ) - 2 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨_, hm2⟩ := m_bds T
  obtain ⟨hl1, _⟩ := l_bds T
  linarith

/-- Script row `'(g)'`: `.218·T − l − m − .021·L·T − 3 > 0`. -/
theorem cond_g (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.218 * (T : ℝ) - (lIII T : ℝ) - (mIII T : ℝ) - 0.021 * Real.logb 2 3 * (T : ℝ) - 3 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ T := by positivity
  obtain ⟨_, hm2⟩ := m_bds T
  obtain ⟨_, hl2⟩ := l_bds T
  obtain ⟨_, hL2⟩ := logb_two_three_mem
  have hLT := mul_le_mul_of_nonneg_right hL2.le hT0
  linarith

/-- Script row `'§5.2 C'`: `.031·T − 1585·1.0711/(.255 − 2/T) > 0`. -/
theorem cond_52C (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.031 * (T : ℝ) - 1585 * 1.0711 / (0.255 - 2 / (T : ℝ)) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hu : 2 / (T : ℝ) ≤ 0.005 := by rw [div_le_iff₀ hT0]; linarith
  have hD : (0.25 : ℝ) ≤ 0.255 - 2 / (T : ℝ) := by linarith
  have hq : 1585 * 1.0711 / (0.255 - 2 / (T : ℝ)) ≤ 1585 * 1.0711 / 0.25 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD
  have hc : (1585 * 1.0711 / 0.25 : ℝ) = 6790.774 := by norm_num
  linarith

/-- Script row `'§5.2 B'`: `.00079·T − 1000·.6332/(.051368 − 1/T) > 0`. -/
theorem cond_52B (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.00079 * (T : ℝ) - 1000 * 0.6332 / (0.051368 - 1 / (T : ℝ)) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hu : 1 / (T : ℝ) ≤ 0.001 := by rw [div_le_iff₀ hT0]; linarith
  have hD : (0.05 : ℝ) ≤ 0.051368 - 1 / (T : ℝ) := by linarith
  have hq : 1000 * 0.6332 / (0.051368 - 1 / (T : ℝ)) ≤ 1000 * 0.6332 / 0.05 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD
  have hc : (1000 * 0.6332 / 0.05 : ℝ) = 12664 := by norm_num
  linarith

/-- Script row `'(37a)'`: `(.03847 − 1/26)·(T − m) − 38.47 > 0`. -/
theorem cond_37a (T : ℕ) (hT : 48000000 ≤ T) :
    0 < (0.03847 - 1 / 26) * ((T : ℝ) - (mIII T : ℝ)) - 38.47 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨_, hm2⟩ := m_bds T
  linarith

/-- Script row `'§8.6 a'`: `(.083866·25/26 − .079)·T − 1 > 0`. -/
theorem cond_86a (T : ℕ) (hT : 48000000 ≤ T) :
    0 < (0.083866 * 25 / 26 - 0.079) * (T : ℝ) - 1 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  linarith

/-- Script row `'(26)'`: `.0065·T − (1 − p)·(.0131·T + 32 + L) > 0`. -/
theorem cond_26 (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.0065 * (T : ℝ) - (1 - pStar) * (0.0131 * (T : ℝ) + 32 + Real.logb 2 3) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ T := by positivity
  obtain ⟨hp1, _⟩ := pStar_mem
  obtain ⟨_, hL2⟩ := logb_two_three_mem
  have hLp := L_mul_pStar
  have hpT := mul_le_mul_of_nonneg_right hp1.le hT0
  linarith

/-- Script row `'§11 .04'`: `(.04 − .0065 − .021·L)·T − 2 > 0`. -/
theorem cond_11_04 (T : ℕ) (hT : 48000000 ≤ T) :
    0 < (0.04 - 0.0065 - 0.021 * Real.logb 2 3) * (T : ℝ) - 2 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ T := by positivity
  obtain ⟨_, hL2⟩ := logb_two_three_mem
  have hLT := mul_le_mul_of_nonneg_right hL2.le hT0
  linarith

/-- Script row `'(71)'`: `.072·T − (.042·L + .0131·(1 − p))·T − (1 − p)·(32 + L) − 3 > 0`. -/
theorem cond_71 (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.072 * (T : ℝ) - (0.042 * Real.logb 2 3 + 0.0131 * (1 - pStar)) * (T : ℝ) -
      (1 - pStar) * (32 + Real.logb 2 3) - 3 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ T := by positivity
  obtain ⟨hp1, _⟩ := pStar_mem
  obtain ⟨_, hL2⟩ := logb_two_three_mem
  have hLp := L_mul_pStar
  have hpT := mul_le_mul_of_nonneg_right hp1.le hT0
  have hLT := mul_le_mul_of_nonneg_right hL2.le hT0
  linarith

/-- Script row `'U m/D'`: `.03847 − (T/26)/D > 0`, D = T − 1000. -/
theorem cond_U_mD (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.03847 - ((T : ℝ) / 26) / ((T : ℝ) - 1000) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hD : (0 : ℝ) < (T : ℝ) - 1000 := by linarith
  have h : ((T : ℝ) / 26) / ((T : ℝ) - 1000) < 0.03847 := by
    rw [div_lt_iff₀ hD]; linarith
  linarith

/-- Script row `'U beta upper'`: `.6305 − (p·(.9659·T + 14) + .021·T)/D > 0`, D = T − 1000. -/
theorem cond_U_beta (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.6305 - (pStar * (0.9659 * (T : ℝ) + 14) + 0.021 * (T : ℝ)) / ((T : ℝ) - 1000) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hD : (0 : ℝ) < (T : ℝ) - 1000 := by linarith
  obtain ⟨_, hp2⟩ := pStar_mem
  have hv : (0 : ℝ) ≤ 0.9659 * (T : ℝ) + 14 := by positivity
  have hpv := mul_le_mul_of_nonneg_right hp2.le hv
  have h : (pStar * (0.9659 * (T : ℝ) + 14) + 0.021 * (T : ℝ)) / ((T : ℝ) - 1000) < 0.6305 := by
    rw [div_lt_iff₀ hD]; linarith
  linarith

/-- Script row `'E m/D'`: `.0494 − (T/26)/De > 0`, De = .782·T − 1000. -/
theorem cond_E_mD (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.0494 - ((T : ℝ) / 26) / (0.782 * (T : ℝ) - 1000) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hD : (0 : ℝ) < 0.782 * (T : ℝ) - 1000 := by linarith
  have h : ((T : ℝ) / 26) / (0.782 * (T : ℝ) - 1000) < 0.0494 := by
    rw [div_lt_iff₀ hD]; linarith
  linarith

/-- Script row `'E beta'`: `.81 − .63241·T/De > 0`, De = .782·T − 1000. -/
theorem cond_E_beta (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.81 - 0.63241 * (T : ℝ) / (0.782 * (T : ℝ) - 1000) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hD : (0 : ℝ) < 0.782 * (T : ℝ) - 1000 := by linarith
  have h : 0.63241 * (T : ℝ) / (0.782 * (T : ℝ) - 1000) < 0.81 := by
    rw [div_lt_iff₀ hD]; linarith
  linarith

/-- Script row `'E+ m/D'`: `.04705 − .0341·T/Dp > 0`, Dp = .745·T − 1000. -/
theorem cond_Eplus_mD (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.04705 - 0.0341 * (T : ℝ) / (0.745 * (T : ℝ) - 1000) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hD : (0 : ℝ) < 0.745 * (T : ℝ) - 1000 := by linarith
  have h : 0.0341 * (T : ℝ) / (0.745 * (T : ℝ) - 1000) < 0.04705 := by
    rw [div_lt_iff₀ hD]; linarith
  linarith

/-- Script row `'E+ beta'`: `.85 − .63241·T/Dp > 0`, Dp = .745·T − 1000. -/
theorem cond_Eplus_beta (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.85 - 0.63241 * (T : ℝ) / (0.745 * (T : ℝ) - 1000) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hD : (0 : ℝ) < 0.745 * (T : ℝ) - 1000 := by linarith
  have h : 0.63241 * (T : ℝ) / (0.745 * (T : ℝ) - 1000) < 0.85 := by
    rw [div_lt_iff₀ hD]; linarith
  linarith

/-! ### The longer n0ext list: rows not already above

From `n0ext__n0ext_conds.py` (`CON`, 53 rows; own thresholds all < 45.8M in
`n0ext__n0ext_conds_full.log`). 30 of its rows are the core conditions above (same exact forms);
the other 23 follow, each with its n0ext name in the docstring. Where n0ext writes X = T − m via
its continuous form `Xc(T) = 25T/26` inside the *exact* lambda (the two "Thm 8" rows), the Lean
statement uses 25T/26 too, as the script does. -/

/-- n0ext `"(61') s' > 0"`: `(1 − .032632 − (.00839365 + .0022513) − 1000/T) /
max(1 − .0376401, 1 − .0373954) > 0`. -/
theorem cond_s1_pos (T : ℕ) (hT : 48000000 ≤ T) :
    0 < (1 - 0.032632 - (0.00839365 + 0.0022513) - 1000 / (T : ℝ)) /
      max (1 - 0.0376401) (1 - 0.0373954) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hu : 1000 / (T : ℝ) ≤ 0.001 := by rw [div_le_iff₀ hT0]; linarith
  apply div_pos
  · linarith
  · exact lt_max_of_lt_left (by norm_num)

/-- n0ext `'floor U direct D=1000floor(T/1000) >= DminU'`: `1000·⌊T/1000⌋ − 4e7 > 0`. -/
theorem cond_floorU_direct (T : ℕ) (hT : 48000000 ≤ T) :
    40000000 < 1000 * (T / 1000) := by
  omega

/-- n0ext `'(c) conservative'`: `.218·T − 3m − .0065·T − 3 > 0`. -/
theorem cond_c_cons (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.218 * (T : ℝ) - 3 * (mIII T : ℝ) - 0.0065 * (T : ℝ) - 3 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨_, hm2⟩ := m_bds T
  linarith

/-- n0ext `'(e) tier-B form .00025697T-2000'`. -/
theorem cond_e_tierB (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.00025697 * (T : ℝ) - 2000 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  linarith

/-- n0ext `'(f) tier-B form'`: `.00025697·T − 2034 − L > 0`. -/
theorem cond_f_tierB (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.00025697 * (T : ℝ) - 2034 - Real.logb 2 3 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨_, hL2⟩ := logb_two_three_mem
  linarith

/-- n0ext `'(g) conservative'`: `.218·T − 3m − .021·L·T − 3 > 0`. -/
theorem cond_g_cons (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.218 * (T : ℝ) - 3 * (mIII T : ℝ) - 0.021 * Real.logb 2 3 * (T : ℝ) - 3 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ T := by positivity
  obtain ⟨_, hm2⟩ := m_bds T
  obtain ⟨_, hL2⟩ := logb_two_three_mem
  have hLT := mul_le_mul_of_nonneg_right hL2.le hT0
  linarith

/-- n0ext `'S8.2 .0843(X-1000)-.083866X at X=T-m'`: `.000434·(T − m) − 84.3 > 0`. -/
theorem cond_82 (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.000434 * ((T : ℝ) - (mIII T : ℝ)) - 84.3 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨_, hm2⟩ := m_bds T
  linarith

/-- n0ext `'S8.3 lower band [p(1+1/26-.084)-.59]X-14p'` at X = T − m. -/
theorem cond_83_lower (T : ℕ) (hT : 48000000 ≤ T) :
    0 < (pStar * (1 + 1 / 26 - 0.084) - 0.59) * ((T : ℝ) - (mIII T : ℝ)) - 14 * pStar := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨_, hm2⟩ := m_bds T
  obtain ⟨hp1, hp2⟩ := pStar_mem
  have hX : (0 : ℝ) ≤ (T : ℝ) - (mIII T : ℝ) := by linarith
  have hpX := mul_le_mul_of_nonneg_right hp1.le hX
  linarith

/-- n0ext `'S8.3 upper band .6305(X-1000)-p((1+1/26-.084)X+1)-.010X'` at X = T − m:
`(.6305 − p·(1 + 1/26 − .084) − .010)·X − 630.5 − p > 0`. -/
theorem cond_83_upper (T : ℕ) (hT : 48000000 ≤ T) :
    0 < (0.6305 - pStar * (1 + 1 / 26 - 0.084) - 0.010) * ((T : ℝ) - (mIII T : ℝ)) - 630.5 -
      pStar := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨_, hm2⟩ := m_bds T
  obtain ⟨_, hp2⟩ := pStar_mem
  have hX : (0 : ℝ) ≤ (T : ℝ) - (mIII T : ℝ) := by linarith
  have hpX := mul_le_mul_of_nonneg_right hp2.le hX
  linarith

/-- n0ext `'S8.5 X/26-16-d0 at X=T-m'`: `(T − m)/26 − 16 − d0 > 0`. -/
theorem cond_85 (T : ℕ) (hT : 48000000 ≤ T) :
    0 < ((T : ℝ) - (mIII T : ℝ)) / 26 - 16 - (d0III T : ℝ) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨_, hm2⟩ := m_bds T
  obtain ⟨_, hd2⟩ := d0_bds T
  linarith

/-- n0ext `'S8.5 (41) .005T-L-4'`. -/
theorem cond_85_41 (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.005 * (T : ℝ) - Real.logb 2 3 - 4 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨_, hL2⟩ := logb_two_three_mem
  linarith

/-- n0ext `'S8.6 b .0074171634687X-14-L'` at X = T − m. -/
theorem cond_86b (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.0074171634687 * ((T : ℝ) - (mIII T : ℝ)) - 14 - Real.logb 2 3 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨_, hm2⟩ := m_bds T
  obtain ⟨_, hL2⟩ := logb_two_three_mem
  linarith

/-- n0ext `'IV W_B > m_IV'`: `⌊84T/1000⌋ − 2·m_IV − 1 > 0` (integers). -/
theorem cond_IV_WB (T : ℕ) (hT : 48000000 ≤ T) :
    (0 : ℤ) < ((84 * T / 1000 : ℕ) : ℤ) - 2 * ((mIVc T : ℕ) : ℤ) - 1 := by
  unfold mIVc; omega

/-- n0ext `'E5 U (K-x-g)/D'`: `.0843 − .084·T/(T − 1000) > 0`. -/
theorem cond_U_Kxg (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.0843 - 0.084 * (T : ℝ) / ((T : ℝ) - 1000) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hD : (0 : ℝ) < (T : ℝ) - 1000 := by linarith
  have h : 0.084 * (T : ℝ) / ((T : ℝ) - 1000) < 0.0843 := by
    rw [div_lt_iff₀ hD]; linarith
  linarith

/-- n0ext `'E5 U beta lower (Thm 6, r>=.0341)'`: `p·(.9501 − 15/T) − .59 > 0`. -/
theorem cond_U_beta_lower (T : ℕ) (hT : 48000000 ≤ T) :
    0 < pStar * (0.9501 - 15 / (T : ℝ)) - 0.59 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hu : 15 / (T : ℝ) ≤ 0.0001 := by rw [div_le_iff₀ hT0]; linarith
  have hu0 : 0 ≤ 15 / (T : ℝ) := by positivity
  obtain ⟨hp1, _⟩ := pStar_mem
  have hv : (0 : ℝ) ≤ 0.9501 - 15 / (T : ℝ) := by linarith
  have hpv := mul_le_mul_of_nonneg_right hp1.le hv
  linarith

/-- n0ext `'R107 L6 latest cut beta lower (IV, x>=(1.032632-.084)T-14)'`:
`p·(.948632 − 15/T) − .59 > 0`. -/
theorem cond_L6_beta_lower (T : ℕ) (hT : 48000000 ≤ T) :
    0 < pStar * (0.948632 - 15 / (T : ℝ)) - 0.59 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hu : 15 / (T : ℝ) ≤ 0.0001 := by rw [div_le_iff₀ hT0]; linarith
  obtain ⟨hp1, _⟩ := pStar_mem
  have hv : (0 : ℝ) ≤ 0.948632 - 15 / (T : ℝ) := by linarith
  have hpv := mul_le_mul_of_nonneg_right hp1.le hv
  linarith

/-- n0ext `'R107 L6 latest cut beta upper'`: `.6305 − (p·(.9501·T + 1) + .021·T)/(T − 1000) > 0`. -/
theorem cond_L6_beta_upper (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.6305 - (pStar * (0.9501 * (T : ℝ) + 1) + 0.021 * (T : ℝ)) / ((T : ℝ) - 1000) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hD : (0 : ℝ) < (T : ℝ) - 1000 := by linarith
  obtain ⟨_, hp2⟩ := pStar_mem
  have hv : (0 : ℝ) ≤ 0.9501 * (T : ℝ) + 1 := by positivity
  have hpv := mul_le_mul_of_nonneg_right hp2.le hv
  have h : (pStar * (0.9501 * (T : ℝ) + 1) + 0.021 * (T : ℝ)) / ((T : ℝ) - 1000) < 0.6305 := by
    rw [div_lt_iff₀ hD]; linarith
  linarith

/-- n0ext `'E5 E/E+ beta lower .60 (s_T>=p(T-1), D<=T)'`: `p·(T − 1)/T − .60 > 0`. -/
theorem cond_EEp_beta_lower (T : ℕ) (hT : 48000000 ≤ T) :
    0 < pStar * ((T : ℝ) - 1) / (T : ℝ) - 0.60 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  obtain ⟨hp1, _⟩ := pStar_mem
  have hv : (0 : ℝ) ≤ (T : ℝ) - 1 := by linarith
  have hpv := mul_le_mul_of_nonneg_right hp1.le hv
  have h : (0.60 : ℝ) < pStar * ((T : ℝ) - 1) / (T : ℝ) := by
    rw [lt_div_iff₀ hT0]; linarith
  linarith

/-- n0ext `'Thm 8 E m/D at X=T-m'`: `.0494 − (T/26)/(Xc − 1000) > 0`, Xc = 25T/26 (the script's
exact form uses `Xc(T) = F(25)*T/26`). -/
theorem cond_thm8_E_mD (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.0494 - ((T : ℝ) / 26) / (25 * (T : ℝ) / 26 - 1000) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hD : (0 : ℝ) < 25 * (T : ℝ) / 26 - 1000 := by linarith
  have h : ((T : ℝ) / 26) / (25 * (T : ℝ) / 26 - 1000) < 0.0494 := by
    rw [div_lt_iff₀ hD]; linarith
  linarith

/-- n0ext `'Thm 8 E beta at X=T-m'`: `.81 − .63241·T/(Xc − 1000) > 0`, Xc = 25T/26. -/
theorem cond_thm8_E_beta (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.81 - 0.63241 * (T : ℝ) / (25 * (T : ℝ) / 26 - 1000) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hD : (0 : ℝ) < 25 * (T : ℝ) / 26 - 1000 := by linarith
  have h : 0.63241 * (T : ℝ) / (25 * (T : ℝ) / 26 - 1000) < 0.81 := by
    rw [div_lt_iff₀ hD]; linarith
  linarith

/-- n0ext `'R107 (53)/R110 (17) t: .255-2/T > .2549'`. -/
theorem cond_t_2549 (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.255 - 2 / (T : ℝ) - 0.2549 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hu : 2 / (T : ℝ) ≤ 0.00001 := by rw [div_le_iff₀ hT0]; linarith
  linarith

/-- n0ext `'R107 (53)/R110 (17) y: .051368-1/T > .04989'`. -/
theorem cond_y_04989 (T : ℕ) (hT : 48000000 ≤ T) :
    0 < 0.051368 - 1 / (T : ℝ) - 0.04989 := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hu : 1 / (T : ℝ) ≤ 0.00001 := by rw [div_le_iff₀ hT0]; linarith
  linarith

/-- n0ext `'used bands in allowance bands (C 1.0402/.2549<=4.21, B .6332/.04989<=13)'`:
`min(4.21 − 1.0402/.2549, 13 − .6332/.04989) > 0` (independent of T). -/
theorem cond_used_bands (T : ℕ) (_hT : 48000000 ≤ T) :
    (0 : ℝ) < min (4.21 - 1.0402 / 0.2549) (13 - 0.6332 / 0.04989) :=
  lt_min (by norm_num) (by norm_num)

end CollatzVerify.Effective4

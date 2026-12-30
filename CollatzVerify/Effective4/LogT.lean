import CollatzVerify.Effective3.Log3Bounds

/-!
# lg(T + 2) at and beyond T0 = 48,000,000

* `lg_T0_lt`: lg(48000002) < 740/29, from the ℕ comparison 48000002^29 < 2^740
  (true lg(48000002) ≈ 25.516535; excess ≈ .0007 per unit).
* `lg_le_slope`: for every real T ≥ T0,
  lg(T + 2) ≤ 740/29 + (T − T0)/((T0 + 2)·.6931471805599),
  from log x ≤ x − 1 at x = (T + 2)/(T0 + 2) and log 2 > .6931471805599 (`Effective3.log_two_gt`).
  This is how "for all T ≥ T0" is handled in the ledger: no grid, no derivative.
* `lg_le_slope'`: the same with the rational slope 1/33270000
  ((T0 + 2)·.6931471805599 ≈ 33270666.7).
-/

namespace CollatzVerify.Effective4

open Real CollatzVerify.Effective3

/-- The ℕ check behind `lg_T0_lt`: 48000002^29 < 2^740. -/
theorem T0_pow_lt : (48000002 : ℕ) ^ 29 < 2 ^ 740 := by
  decide +kernel

/-- **lg(T0 + 2) < 740/29**, T0 = 48,000,000. -/
theorem lg_T0_lt : Real.logb 2 48000002 < 740 / 29 := by
  have h : (48000002 : ℝ) ^ 29 < (2 : ℝ) ^ 740 := by exact_mod_cast T0_pow_lt
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  rw [Real.logb, div_lt_iff₀ log_two_pos']
  linarith

/-- **Slope bound**: for all real T ≥ T0 = 48,000,000,
lg(T + 2) ≤ 740/29 + (T − T0)/((T0 + 2)·.6931471805599). -/
theorem lg_le_slope {T : ℝ} (hT : 48000000 ≤ T) :
    Real.logb 2 (T + 2) ≤ 740 / 29 + (T - 48000000) / ((48000000 + 2) * 0.6931471805599) := by
  have hpos : 0 < T + 2 := by linarith
  have hx : 0 < (T + 2) / 48000002 := by positivity
  have hlog := Real.log_le_sub_one_of_pos hx
  have hsub : (T + 2) / 48000002 - 1 = (T - 48000000) / 48000002 := by field_simp; ring
  rw [hsub] at hlog
  have hsplit : Real.log (T + 2) = Real.log 48000002 + Real.log ((T + 2) / 48000002) := by
    rw [Real.log_div hpos.ne' (by norm_num)]; ring
  have h0 := lg_T0_lt
  rw [Real.logb] at h0 ⊢
  rw [hsplit, add_div]
  have hd : 0 ≤ (T - 48000000) / 48000002 := div_nonneg (by linarith) (by norm_num)
  have h1 : Real.log ((T + 2) / 48000002) / Real.log 2 ≤ ((T - 48000000) / 48000002) / Real.log 2 :=
    div_le_div_of_nonneg_right hlog log_two_pos'.le
  have h2 : ((T - 48000000) / 48000002) / Real.log 2 ≤
      ((T - 48000000) / 48000002) / 0.6931471805599 :=
    div_le_div_of_nonneg_left hd (by norm_num) log_two_gt.le
  have h3 : ((T - 48000000) / 48000002) / 0.6931471805599 =
      (T - 48000000) / ((48000000 + 2) * 0.6931471805599) := by
    rw [div_div]; norm_num
  linarith

/-- Slope bound with a rational slope: lg(T + 2) ≤ 740/29 + (T − T0)/33270000 for T ≥ T0. -/
theorem lg_le_slope' {T : ℝ} (hT : 48000000 ≤ T) :
    Real.logb 2 (T + 2) ≤ 740 / 29 + (T - 48000000) / 33270000 := by
  have h := lg_le_slope hT
  have h2 : (T - 48000000) / ((48000000 + 2) * 0.6931471805599) ≤ (T - 48000000) / 33270000 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
  linarith

end CollatzVerify.Effective4

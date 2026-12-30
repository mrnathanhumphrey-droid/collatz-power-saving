import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import CollatzVerify.Stopping.Constants

/-!
# Rational enclosures of L = log₂3, p* = log₃2 = 1/L, and log 2

* `log 2` to ±1e-13, from the series `log(1 − x) = −Σ xⁱ/i` at x = 1/2 with 50 terms
  (Mathlib's own `Real.log_two_near_10` is only ±1e-10, too coarse for the R104 rate
  inequality, whose relative margin is 4.7e-11).
* `L = logb 2 3` between two consecutive convergents of its continued fraction
  [1; 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, …]:
  16785921/10590737 < L < 301994/190537 (width 4.96e-13).
  Each side is the pure ℕ inequality `2^a < 3^b` resp. `3^b < 2^a`, checked by the kernel
  (`decide +kernel`, GMP); 2^16785921 is written as 2·4^8392960 to keep every kernel
  exponent below 2^24.
* `pStar = logb 3 2 = 1/L` between the reciprocals.
* Two generic lemmas bounding `logb 2 c` from a power `c^a·2^m/2^k` close to 1, used in
  `EntropyBounds`.
-/

namespace CollatzVerify.Effective3

open Real Finset

/-! ### The log series with an explicit bound on |x| -/

/-- log(1 − x) to within t^(n+1)/(1 − t) of the n-term series, for |x| ≤ t < 1. -/
theorem log_one_sub_mem {x t : ℝ} (n : ℕ) (hx1 : -t ≤ x) (hx2 : x ≤ t) (ht : t < 1) :
    -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) - t ^ (n + 1) / (1 - t) ≤ Real.log (1 - x) ∧
    Real.log (1 - x) ≤ -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) + t ^ (n + 1) / (1 - t) := by
  have hax : |x| ≤ t := abs_le.mpr ⟨hx1, hx2⟩
  have hx : |x| < 1 := lt_of_le_of_lt hax ht
  have h := Real.abs_log_sub_add_sum_range_le hx n
  have ht0 : 0 ≤ t := le_trans (abs_nonneg x) hax
  have hE : |x| ^ (n + 1) / (1 - |x|) ≤ t ^ (n + 1) / (1 - t) :=
    div_le_div₀ (pow_nonneg ht0 _) (pow_le_pow_left₀ (abs_nonneg x) hax _) (by linarith)
      (by linarith)
  have h2 := abs_le.mp (h.trans hE)
  constructor <;> linarith [h2.1, h2.2]

/-! ### log 2 to ±1e-13 -/

private theorem log_two_series :
    -(∑ i ∈ range 50, (1 / 2 : ℝ) ^ (i + 1) / (i + 1)) - (1 / 2 : ℝ) ^ (50 + 1) / (1 - 1 / 2)
        ≤ -Real.log 2 ∧
      -Real.log 2 ≤
        -(∑ i ∈ range 50, (1 / 2 : ℝ) ^ (i + 1) / (i + 1)) +
          (1 / 2 : ℝ) ^ (50 + 1) / (1 - 1 / 2) := by
  have h := log_one_sub_mem (x := (1 / 2 : ℝ)) (t := 1 / 2) 50 (by norm_num) le_rfl (by norm_num)
  have e : Real.log (1 - 1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rwa [e] at h

theorem log_two_gt : (0.6931471805599 : ℝ) < Real.log 2 := by
  have h := log_two_series.2
  have hn : (0.6931471805599 : ℝ) <
      (∑ i ∈ range 50, (1 / 2 : ℝ) ^ (i + 1) / (i + 1)) - (1 / 2 : ℝ) ^ (50 + 1) / (1 - 1 / 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

theorem log_two_lt : Real.log 2 < (0.6931471805600 : ℝ) := by
  have h := log_two_series.1
  have hn : (∑ i ∈ range 50, (1 / 2 : ℝ) ^ (i + 1) / (i + 1)) + (1 / 2 : ℝ) ^ (50 + 1) / (1 - 1 / 2)
      < (0.6931471805600 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

theorem log_two_pos' : 0 < Real.log 2 := by linarith [log_two_gt]

/-! ### L = log₂3 from ℕ comparisons of powers -/

/-- a/b < log₂3 ⇔ 2^a < 3^b (the direction used). -/
theorem lt_logb_two_three_of {a b : ℕ} (hb : 0 < b) (h : 2 ^ a < 3 ^ b) :
    (a : ℝ) / b < Real.logb 2 3 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hr : (2 : ℝ) ^ a < (3 : ℝ) ^ b := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow] at hl
  rw [div_lt_iff₀ hb', Real.logb, div_mul_eq_mul_div, lt_div_iff₀ log_two_pos']
  linarith

/-- log₂3 < a/b ⇔ 3^b < 2^a (the direction used). -/
theorem logb_two_three_lt_of {a b : ℕ} (hb : 0 < b) (h : 3 ^ b < 2 ^ a) :
    Real.logb 2 3 < (a : ℝ) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hr : (3 : ℝ) ^ b < (2 : ℝ) ^ a := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow] at hl
  rw [lt_div_iff₀ hb', Real.logb, div_mul_eq_mul_div, div_lt_iff₀ log_two_pos']
  linarith

/-- The kernel check behind the lower bound: 2^16785921 < 3^10590737
(16.8 million bits; written as 2·4^8392960). -/
theorem two_pow_lt_three_pow_c14 : 2 ^ (2 * 8392960 + 1) < 3 ^ 10590737 := by
  rw [pow_succ, pow_mul]
  decide +kernel

/-- The kernel check behind the upper bound: 3^190537 < 2^301994. -/
theorem three_pow_lt_two_pow_c13 : 3 ^ 190537 < 2 ^ 301994 := by
  decide +kernel

/-- **L > 16785921/10590737** (the 15th convergent; L − it ≈ 7.3e-15). -/
theorem logb_two_three_gt : (16785921 / 10590737 : ℝ) < Real.logb 2 3 := by
  have h := lt_logb_two_three_of (by norm_num) two_pow_lt_three_pow_c14
  have e : ((2 * 8392960 + 1 : ℕ) : ℝ) / ((10590737 : ℕ) : ℝ) = 16785921 / 10590737 := by
    norm_num
  rwa [e] at h

/-- **L < 301994/190537** (the 14th convergent; it − L ≈ 4.9e-13). -/
theorem logb_two_three_lt : Real.logb 2 3 < (301994 / 190537 : ℝ) := by
  have h := logb_two_three_lt_of (by norm_num) three_pow_lt_two_pow_c13
  have e : ((301994 : ℕ) : ℝ) / ((190537 : ℕ) : ℝ) = 301994 / 190537 := by norm_num
  rwa [e] at h

/-- **Enclosure of L = log₂3**, width 4.96e-13. -/
theorem logb_two_three_mem :
    (16785921 / 10590737 : ℝ) < Real.logb 2 3 ∧ Real.logb 2 3 < (301994 / 190537 : ℝ) :=
  ⟨logb_two_three_gt, logb_two_three_lt⟩

/-- A decimal corollary: 1.584962500721 < L < 1.584962500722. -/
theorem logb_two_three_mem_dec :
    (1.584962500721 : ℝ) < Real.logb 2 3 ∧ Real.logb 2 3 < (1.584962500722 : ℝ) := by
  obtain ⟨h1, h2⟩ := logb_two_three_mem
  constructor
  · exact lt_trans (by norm_num) h1
  · exact lt_trans h2 (by norm_num)

/-! ### p* = log₃2 = 1/L -/

theorem pStar_eq_inv : CollatzVerify.Stopping.pStar = (Real.logb 2 3)⁻¹ :=
  (Real.inv_logb 2 3).symm

/-- **Enclosure of p* = 1/L**, width 1.97e-13. -/
theorem pStar_mem :
    (190537 / 301994 : ℝ) < CollatzVerify.Stopping.pStar ∧
      CollatzVerify.Stopping.pStar < (10590737 / 16785921 : ℝ) := by
  have hL0 : 0 < Real.logb 2 3 := lt_trans (by norm_num) logb_two_three_gt
  have h1 := one_div_lt_one_div_of_lt hL0 logb_two_three_lt
  have h2 := one_div_lt_one_div_of_lt (by norm_num) logb_two_three_gt
  rw [pStar_eq_inv, ← one_div]
  constructor
  · calc (190537 / 301994 : ℝ) = 1 / (301994 / 190537) := by norm_num
      _ < _ := h1
  · calc _ < 1 / (16785921 / 10590737 : ℝ) := h2
      _ = 10590737 / 16785921 := by norm_num

/-! ### Generic log₂ bounds through a power close to 1 -/

/-- log(c^a·2^m/2^k) = (a·log₂c + m − k)·log 2. -/
theorem log_pow_scaled {c : ℝ} (hc : 0 < c) (a m k : ℕ) :
    Real.log (c ^ a * 2 ^ m / 2 ^ k) = (a * Real.logb 2 c + m - k) * Real.log 2 := by
  have h2 : Real.log 2 ≠ 0 := log_two_pos'.ne'
  have e : Real.logb 2 c * Real.log 2 = Real.log c := div_mul_cancel₀ _ h2
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  linear_combination (-(a : ℝ)) * e

/-- Lower bound for log₂c: with r = c^a·2^m/2^k = 1 − x, |x| ≤ t < 1, it suffices that
(lo·a − k + m)·ℓ is below the series lower bound for log r at both ends ℓ of the log 2
interval. -/
theorem lt_logb_two_of_series {c lo t : ℝ} (hc : 0 < c) (a m k n : ℕ) (ha : 0 < a)
    (hx1 : -t ≤ 1 - c ^ a * 2 ^ m / 2 ^ k) (hx2 : 1 - c ^ a * 2 ^ m / 2 ^ k ≤ t) (ht : t < 1)
    (h1 : (lo * a - k + m) * 0.6931471805599 <
      -(∑ i ∈ range n, (1 - c ^ a * 2 ^ m / 2 ^ k) ^ (i + 1) / (i + 1)) - t ^ (n + 1) / (1 - t))
    (h2 : (lo * a - k + m) * 0.6931471805600 <
      -(∑ i ∈ range n, (1 - c ^ a * 2 ^ m / 2 ^ k) ^ (i + 1) / (i + 1)) - t ^ (n + 1) / (1 - t)) :
    lo < Real.logb 2 c := by
  have hser := (log_one_sub_mem n hx1 hx2 ht).1
  rw [sub_sub_cancel, log_pow_scaled hc] at hser
  by_contra hcon
  replace hcon := not_lt.mp hcon
  have hl1 := log_two_gt
  have hl2 := log_two_lt
  have hl0 : 0 < Real.log 2 := log_two_pos'
  have ha' : (0 : ℝ) ≤ a := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcon ha'
  have hA : (a * Real.logb 2 c + m - k) * Real.log 2 ≤ (lo * a - k + m) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hl0.le
  rcases le_or_gt 0 (lo * a - k + m) with hs | hs
  · have : (lo * a - k + m) * Real.log 2 ≤ (lo * a - k + m) * 0.6931471805600 :=
      mul_le_mul_of_nonneg_left hl2.le hs
    linarith
  · have : (lo * a - k + m) * Real.log 2 ≤ (lo * a - k + m) * 0.6931471805599 :=
      mul_le_mul_of_nonpos_left hl1.le hs.le
    linarith

/-- Upper bound for log₂c, symmetric to `lt_logb_two_of_series`. -/
theorem logb_two_lt_of_series {c hi t : ℝ} (hc : 0 < c) (a m k n : ℕ) (ha : 0 < a)
    (hx1 : -t ≤ 1 - c ^ a * 2 ^ m / 2 ^ k) (hx2 : 1 - c ^ a * 2 ^ m / 2 ^ k ≤ t) (ht : t < 1)
    (h1 : -(∑ i ∈ range n, (1 - c ^ a * 2 ^ m / 2 ^ k) ^ (i + 1) / (i + 1)) + t ^ (n + 1) / (1 - t)
      < (hi * a - k + m) * 0.6931471805599)
    (h2 : -(∑ i ∈ range n, (1 - c ^ a * 2 ^ m / 2 ^ k) ^ (i + 1) / (i + 1)) + t ^ (n + 1) / (1 - t)
      < (hi * a - k + m) * 0.6931471805600) :
    Real.logb 2 c < hi := by
  have hser := (log_one_sub_mem n hx1 hx2 ht).2
  rw [sub_sub_cancel, log_pow_scaled hc] at hser
  by_contra hcon
  replace hcon := not_lt.mp hcon
  have hl1 := log_two_gt
  have hl2 := log_two_lt
  have hl0 : 0 < Real.log 2 := log_two_pos'
  have ha' : (0 : ℝ) ≤ a := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcon ha'
  have hA : (hi * a - k + m) * Real.log 2 ≤ (a * Real.logb 2 c + m - k) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hl0.le
  rcases le_or_gt 0 (hi * a - k + m) with hs | hs
  · have : (hi * a - k + m) * 0.6931471805599 ≤ (hi * a - k + m) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl1.le hs
    linarith
  · have : (hi * a - k + m) * 0.6931471805600 ≤ (hi * a - k + m) * Real.log 2 :=
      mul_le_mul_of_nonpos_left hl2.le hs.le
    linarith

end CollatzVerify.Effective3

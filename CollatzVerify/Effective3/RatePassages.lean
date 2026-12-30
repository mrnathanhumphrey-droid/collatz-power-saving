import CollatzVerify.Effective3.Log3Bounds
import CollatzVerify.Effective3.MomentRecurrence

/-!
# The R104 / R109 rate passages, given the certificate values as hypotheses

* Binary (R104): from J₂(27) < 1.61510205289e-6, D₂(n) ≤ 3 for n < 27, and the recurrence
  D₂(n) ≤ D₂(n−1) + J₂(27)·D₂(n−27), conclude D₂(n) ≤ 3·2^{.00000233 n}.
  The rate inequality (2^ρ₂ − 1)·2^{26ρ₂} > 1.61510205289e-6 has true margin 7.5e-17
  (relative 4.7e-11); it is proved with log 2 to ±1e-13 (`log_two_gt`) and 4 terms of the
  exponential series.
* Ternary (R109 §3.7): from J₃(25) < .000602015, D₃(n) < 4 for n < 25, and the recurrence
  with w = 25, conclude D₃(n) ≤ 4·3^{.00055 n}. The rate inequality
  (3^{.00055} − 1)·3^{.00055·24} > .00061324830 (margin 6.5e-12) uses log 3 = L·log 2 with the
  enclosure of L, and 5 series terms.

The certificate values J₂(27), J₃(25), the base bounds and the recurrence are hypotheses here
(the recurrence itself is `Moment.moment_step_b`; the certificate numbers are not formalised).
-/

namespace CollatzVerify.Effective3

open Real Finset

theorem exp_ge_series {y y0 : ℝ} (h0 : 0 ≤ y0) (h : y0 ≤ y) (n : ℕ) :
    ∑ i ∈ range n, y0 ^ i / (Nat.factorial i : ℝ) ≤ Real.exp y :=
  (Real.sum_le_exp_of_nonneg h0 n).trans (Real.exp_le_exp.mpr h)

/-- **Binary rate inequality**: (2^ρ₂ − 1)·(2^ρ₂)^26 > 1.61510205289e-6, ρ₂ = .00000233. -/
theorem rate_ineq_two :
    (1.61510205289e-6 : ℝ) <
      ((2 : ℝ) ^ (0.00000233 : ℝ) - 1) * ((2 : ℝ) ^ (0.00000233 : ℝ)) ^ 26 := by
  have hl := log_two_gt
  have e1 : (2 : ℝ) ^ (0.00000233 : ℝ) = Real.exp (Real.log 2 * 0.00000233) :=
    Real.rpow_def_of_pos (by norm_num) _
  have e26 : ((2 : ℝ) ^ (0.00000233 : ℝ)) ^ 26 =
      Real.exp (26 * (Real.log 2 * 0.00000233)) := by
    rw [e1, ← Real.exp_nat_mul]; norm_num
  rw [e26, e1]
  have ha := exp_ge_series (y0 := 0.6931471805599 * 0.00000233)
    (y := Real.log 2 * 0.00000233) (by norm_num) (by nlinarith) 4
  have hb := exp_ge_series (y0 := 26 * (0.6931471805599 * 0.00000233))
    (y := 26 * (Real.log 2 * 0.00000233)) (by norm_num) (by nlinarith) 4
  have hnum : (1.61510205289e-6 : ℝ) <
      ((∑ i ∈ range 4, (0.6931471805599 * 0.00000233 : ℝ) ^ i / (Nat.factorial i : ℝ)) - 1) *
        ∑ i ∈ range 4, (26 * (0.6931471805599 * 0.00000233) : ℝ) ^ i /
          (Nat.factorial i : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hS1 : 0 ≤ (∑ i ∈ range 4, (0.6931471805599 * 0.00000233 : ℝ) ^ i /
      (Nat.factorial i : ℝ)) - 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hS2 : 0 ≤ ∑ i ∈ range 4, (26 * (0.6931471805599 * 0.00000233) : ℝ) ^ i /
      (Nat.factorial i : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  calc (1.61510205289e-6 : ℝ) < _ := hnum
    _ ≤ (Real.exp (Real.log 2 * 0.00000233) - 1) *
        Real.exp (26 * (Real.log 2 * 0.00000233)) :=
      mul_le_mul (by linarith) hb hS2 (by linarith)

/-- log 3 > (16785921/10590737)·.6931471805599. -/
theorem log_three_gt : (16785921 / 10590737 * 0.6931471805599 : ℝ) < Real.log 3 := by
  have hL := logb_two_three_gt
  have hl := log_two_gt
  have e : Real.log 3 = Real.logb 2 3 * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ log_two_pos'.ne']
  rw [e]
  have h0 : (0 : ℝ) < 16785921 / 10590737 := by norm_num
  calc (16785921 / 10590737 * 0.6931471805599 : ℝ) < 16785921 / 10590737 * Real.log 2 :=
        mul_lt_mul_of_pos_left hl h0
    _ < Real.logb 2 3 * Real.log 2 := mul_lt_mul_of_pos_right hL log_two_pos'

/-- **Ternary rate inequality**: (3^{.00055} − 1)·(3^{.00055})^24 > .00061324830. -/
theorem rate_ineq_three :
    (0.00061324830 : ℝ) <
      ((3 : ℝ) ^ (0.00055 : ℝ) - 1) * ((3 : ℝ) ^ (0.00055 : ℝ)) ^ 24 := by
  have hl := log_three_gt
  have e1 : (3 : ℝ) ^ (0.00055 : ℝ) = Real.exp (Real.log 3 * 0.00055) :=
    Real.rpow_def_of_pos (by norm_num) _
  have e24 : ((3 : ℝ) ^ (0.00055 : ℝ)) ^ 24 = Real.exp (24 * (Real.log 3 * 0.00055)) := by
    rw [e1, ← Real.exp_nat_mul]; norm_num
  rw [e24, e1]
  have ha := exp_ge_series (y0 := 16785921 / 10590737 * 0.6931471805599 * 0.00055)
    (y := Real.log 3 * 0.00055) (by norm_num) (by nlinarith) 5
  have hb := exp_ge_series (y0 := 24 * (16785921 / 10590737 * 0.6931471805599 * 0.00055))
    (y := 24 * (Real.log 3 * 0.00055)) (by norm_num) (by nlinarith) 5
  have hnum : (0.00061324830 : ℝ) <
      ((∑ i ∈ range 5, (16785921 / 10590737 * 0.6931471805599 * 0.00055 : ℝ) ^ i /
          (Nat.factorial i : ℝ)) - 1) *
        ∑ i ∈ range 5, (24 * (16785921 / 10590737 * 0.6931471805599 * 0.00055) : ℝ) ^ i /
          (Nat.factorial i : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hS1 : 0 ≤ (∑ i ∈ range 5, (16785921 / 10590737 * 0.6931471805599 * 0.00055 : ℝ) ^ i /
      (Nat.factorial i : ℝ)) - 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hS2 : 0 ≤ ∑ i ∈ range 5, (24 * (16785921 / 10590737 * 0.6931471805599 * 0.00055) : ℝ) ^ i /
      (Nat.factorial i : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  calc (0.00061324830 : ℝ) < _ := hnum
    _ ≤ (Real.exp (Real.log 3 * 0.00055) - 1) * Real.exp (24 * (Real.log 3 * 0.00055)) :=
      mul_le_mul (by linarith) hb hS2 (by linarith)

/-- (b^x)^n = b^(x·n) for b > 0. -/
theorem rpow_pow_eq {b x : ℝ} (hb : 0 ≤ b) (n : ℕ) : (b ^ x) ^ n = b ^ (x * (n : ℝ)) := by
  rw [Real.rpow_mul hb, Real.rpow_natCast]

/-- **Binary rate passage (R104).** -/
theorem D2_rate (D : ℕ → ℝ) (J : ℝ) (hJ0 : 0 ≤ J) (hJ : J < 1.61510205289e-6)
    (hD0 : ∀ n, 0 ≤ D n) (hbase : ∀ n, n < 27 → D n ≤ 3)
    (hrec : ∀ n, 27 ≤ n → D n ≤ D (n - 1) + J * D (n - 27)) :
    ∀ n : ℕ, D n ≤ 3 * (2 : ℝ) ^ (0.00000233 * (n : ℝ)) := by
  have hr : (1 : ℝ) ≤ (2 : ℝ) ^ (0.00000233 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have hrate : J ≤ ((2 : ℝ) ^ (0.00000233 : ℝ) - 1) * ((2 : ℝ) ^ (0.00000233 : ℝ)) ^ (27 - 1) := by
    exact le_of_lt (lt_trans hJ rate_ineq_two)
  intro n
  have h := Moment.rate_lemma D J 3 _ 27 (by norm_num) hr hJ0 hD0 hrate hbase hrec n
  rwa [rpow_pow_eq (by norm_num)] at h

/-- **Ternary rate passage (R109 §3.7).** -/
theorem D3_rate (D : ℕ → ℝ) (J : ℝ) (hJ0 : 0 ≤ J) (hJ : J < 0.000602015)
    (hD0 : ∀ n, 0 ≤ D n) (hbase : ∀ n, n < 25 → D n < 4)
    (hrec : ∀ n, 25 ≤ n → D n ≤ D (n - 1) + J * D (n - 25)) :
    ∀ n : ℕ, D n ≤ 4 * (3 : ℝ) ^ (0.00055 * (n : ℝ)) := by
  have hr : (1 : ℝ) ≤ (3 : ℝ) ^ (0.00055 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have hrate : J ≤ ((3 : ℝ) ^ (0.00055 : ℝ) - 1) * ((3 : ℝ) ^ (0.00055 : ℝ)) ^ (25 - 1) := by
    exact le_of_lt (lt_trans (lt_trans hJ (by norm_num)) rate_ineq_three)
  intro n
  have h := Moment.rate_lemma D J 4 _ 25 (by norm_num) hr hJ0 hD0 hrate
    (fun n hn => (hbase n hn).le) hrec n
  rwa [rpow_pow_eq (by norm_num)] at h

end CollatzVerify.Effective3

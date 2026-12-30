import CollatzVerify.Effective3.Log3Bounds

/-!
# Enclosures of h = H₂(p*), z = log₂(p*/(1−p*)), κ, and H₂(.63241)

With L = log₂3 and p* = 1/L (`Stopping.pStar`):
* H₂(p*) = log₂L − (1 − p*)·log₂(L − 1)   (`H2_pStar_eq`),
* z = log₂(p*/(1 − p*)) = −log₂(L − 1)      (`zStar_eq`).
So everything reduces to log₂ of the two convergents of `Log3Bounds` and of those minus 1,
which are bounded by the generic power-plus-series lemmas: log₂c = (k − m + log₂ r)/a with
r = c^a·2^m/2^k close to 1, log r from its series with an explicit tail, log 2 from
`log_two_gt`/`log_two_lt`. The powers used: c³/4 (c ≈ L), 2⁷c⁹ (c ≈ L − 1), 4c³ (c = .63241),
2¹³c⁹ (c = .36759).

Results (widths in brackets):
* .94995552718 < H₂(p*) < .94995552720                          [2e-11]
* .773583951825 < z < .773583951831                              [6e-12]
* κ = (1 − H₂(p*))/2 − ρ₂/8, ρ₂ = .00000233:  .02502194515 < κ < .02502194516
* H₂(.63241) < .948803641  (true value .9488036408279; margin 1.7e-10)
* r* = 1 − H₂(p*):  .05004447280 < r* < .05004447282
-/

namespace CollatzVerify.Effective3

open Real Finset CollatzVerify.Stopping

/-! ### log₂ at the four endpoints -/

/-- log₂(16785921/10590737) > .664448707452. -/
theorem logb_Llo_gt : (0.664448707452 : ℝ) < Real.logb 2 (16785921 / 10590737) :=
  lt_logb_two_of_series (t := 0.005) (by norm_num) 3 0 2 6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- log₂(301994/190537) < .664448707456. -/
theorem logb_Lhi_lt : Real.logb 2 (301994 / 190537) < (0.664448707456 : ℝ) :=
  logb_two_lt_of_series (t := 0.005) (by norm_num) 3 0 2 6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- log₂(16785921/10590737 − 1) = log₂(6195184/10590737) > −.773583951831. -/
theorem logb_Llo1_gt : (-0.773583951831 : ℝ) < Real.logb 2 (6195184 / 10590737) :=
  lt_logb_two_of_series (t := 0.027) (by norm_num) 9 7 0 9 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- log₂(301994/190537 − 1) = log₂(111457/190537) < −.773583951825. -/
theorem logb_Lhi1_lt : Real.logb 2 (111457 / 190537) < (-0.773583951825 : ℝ) :=
  logb_two_lt_of_series (t := 0.027) (by norm_num) 9 7 0 9 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-! ### log₂L and log₂(L − 1) -/

theorem logb_L_mem :
    (0.664448707452 : ℝ) < Real.logb 2 (Real.logb 2 3) ∧
      Real.logb 2 (Real.logb 2 3) < (0.664448707456 : ℝ) := by
  obtain ⟨h1, h2⟩ := logb_two_three_mem
  constructor
  · exact lt_trans logb_Llo_gt (Real.logb_lt_logb (by norm_num) (by norm_num) h1)
  · exact lt_trans (Real.logb_lt_logb (by norm_num) (by linarith) h2) logb_Lhi_lt

theorem logb_Lm1_mem :
    (-0.773583951831 : ℝ) < Real.logb 2 (Real.logb 2 3 - 1) ∧
      Real.logb 2 (Real.logb 2 3 - 1) < (-0.773583951825 : ℝ) := by
  obtain ⟨h1, h2⟩ := logb_two_three_mem
  constructor
  · refine lt_trans logb_Llo1_gt (Real.logb_lt_logb (by norm_num) (by norm_num) ?_)
    linarith
  · refine lt_trans (Real.logb_lt_logb (by norm_num) (by linarith) ?_) logb_Lhi1_lt
    linarith

/-! ### The identities -/

private theorem L_ne_zero : Real.logb 2 3 ≠ 0 := by
  have := logb_two_three_gt; intro h; rw [h] at this; norm_num at this

private theorem Lm1_ne_zero : Real.logb 2 3 - 1 ≠ 0 := by
  have := logb_two_three_gt; intro h; linarith

theorem one_sub_pStar_eq : 1 - pStar = (Real.logb 2 3 - 1) / Real.logb 2 3 := by
  rw [pStar_eq_inv, eq_div_iff L_ne_zero, sub_mul, inv_mul_cancel₀ L_ne_zero, one_mul]

/-- H₂(p*) = log₂L − (1 − p*)·log₂(L − 1). -/
theorem H2_pStar_eq :
    H2 pStar = Real.logb 2 (Real.logb 2 3) - (1 - pStar) * Real.logb 2 (Real.logb 2 3 - 1) := by
  have e : Real.logb 2 3 * (Real.logb 2 3)⁻¹ = 1 := mul_inv_cancel₀ L_ne_zero
  unfold H2
  rw [one_sub_pStar_eq, Real.logb_div Lm1_ne_zero L_ne_zero, pStar_eq_inv, Real.logb_inv]
  linear_combination (Real.logb 2 (Real.logb 2 3)) * e

/-- z = log₂(p*/(1 − p*)). -/
noncomputable def zStar : ℝ := Real.logb 2 (pStar / (1 - pStar))

theorem zStar_eq : zStar = -Real.logb 2 (Real.logb 2 3 - 1) := by
  have e : pStar / (1 - pStar) = (Real.logb 2 3 - 1)⁻¹ := by
    rw [one_sub_pStar_eq, pStar_eq_inv, div_div_eq_mul_div, inv_mul_cancel₀ L_ne_zero, one_div]
  unfold zStar
  rw [e, Real.logb_inv]

/-! ### The enclosures -/

/-- **z = log₂(p*/(1 − p*))**: .773583951825 < z < .773583951831 (z ≈ .7735839518283). -/
theorem zStar_mem : (0.773583951825 : ℝ) < zStar ∧ zStar < (0.773583951831 : ℝ) := by
  obtain ⟨h1, h2⟩ := logb_Lm1_mem
  rw [zStar_eq]
  constructor <;> linarith

/-- **h = H₂(p*)**: .94995552718 < h < .94995552720 (h ≈ .9499555271883306). -/
theorem H2_pStar_mem : (0.94995552718 : ℝ) < H2 pStar ∧ H2 pStar < (0.94995552720 : ℝ) := by
  obtain ⟨hL1, hL2⟩ := logb_L_mem
  obtain ⟨hM1, hM2⟩ := logb_Lm1_mem
  obtain ⟨hp1, hp2⟩ := pStar_mem
  rw [H2_pStar_eq]
  have hq1 : (6195184 / 16785921 : ℝ) < 1 - pStar := by
    have : (6195184 / 16785921 : ℝ) = 1 - 10590737 / 16785921 := by norm_num
    linarith
  have hq2 : 1 - pStar < (111457 / 301994 : ℝ) := by
    have : (111457 / 301994 : ℝ) = 1 - 190537 / 301994 := by norm_num
    linarith
  constructor
  · have hprod : (6195184 / 16785921 : ℝ) * 0.773583951825 <
        (1 - pStar) * (-Real.logb 2 (Real.logb 2 3 - 1)) :=
      mul_lt_mul'' hq1 (by linarith) (by norm_num) (by norm_num)
    have hn : (0.94995552718 : ℝ) < 0.664448707452 + 6195184 / 16785921 * 0.773583951825 := by
      norm_num
    nlinarith
  · have hprod : (1 - pStar) * (-Real.logb 2 (Real.logb 2 3 - 1)) <
        (111457 / 301994 : ℝ) * 0.773583951831 :=
      mul_lt_mul'' hq2 (by linarith) (by linarith) (by linarith)
    have hn : 0.664448707456 + 111457 / 301994 * 0.773583951831 < (0.94995552720 : ℝ) := by
      norm_num
    nlinarith

/-- **r* = 1 − H₂(p*)**: .05004447280 < r* < .05004447282. -/
theorem rStar_mem : (0.05004447280 : ℝ) < rStar ∧ rStar < (0.05004447282 : ℝ) := by
  obtain ⟨h1, h2⟩ := H2_pStar_mem
  unfold rStar
  constructor <;> linarith

/-- ρ₂ = .00000233 (R104 binary rate exponent). -/
noncomputable def rho2 : ℝ := 0.00000233

/-- κ = (1 − h)/2 − ρ₂/8. -/
noncomputable def kappa : ℝ := (1 - H2 pStar) / 2 - rho2 / 8

/-- **κ**: .02502194515 < κ < .02502194516 (κ ≈ .02502194515583468). -/
theorem kappa_mem : (0.02502194515 : ℝ) < kappa ∧ kappa < (0.02502194516 : ℝ) := by
  obtain ⟨h1, h2⟩ := H2_pStar_mem
  unfold kappa rho2
  constructor <;> linarith

/-! ### H₂(.63241) -/

/-- log₂(.63241) > −.661067914360 (via 4·c³ ≈ 1.0117). -/
theorem logb_63241_gt : (-0.661067914360 : ℝ) < Real.logb 2 0.63241 :=
  lt_logb_two_of_series (t := 0.012) (by norm_num) 3 2 0 7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- log₂(.36759) > −1.443830575125 (via 2¹³·c⁹ ≈ 1.0038). -/
theorem logb_36759_gt : (-1.443830575125 : ℝ) < Real.logb 2 0.36759 :=
  lt_logb_two_of_series (t := 0.004) (by norm_num) 9 13 0 6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)

/-- **H₂(.63241) < .948803641.** -/
theorem H2_63241_lt : H2 0.63241 < (0.948803641 : ℝ) := by
  have h1 := logb_63241_gt
  have h2 := logb_36759_gt
  unfold H2
  rw [show (1 : ℝ) - 0.63241 = 0.36759 by norm_num]
  have hn : (0.63241 : ℝ) * 0.661067914360 + 0.36759 * 1.443830575125 < 0.948803641 := by
    norm_num
  nlinarith

end CollatzVerify.Effective3

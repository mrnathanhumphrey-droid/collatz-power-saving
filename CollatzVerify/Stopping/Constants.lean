import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Cramér constants for the parity walk (REDUCTION_LD_2026_11_24 §0, Lemma 4.1)

φ(λ) = (1+3^λ)/2^{1+λ}, λ* = log₃(ln2/ln(3/2)), ρ = φ(λ*), p* = log₃2,
H₂ = binary entropy in bits, r = 1 − H₂(p*).
-/

namespace CollatzVerify.Stopping

open Real

noncomputable def phi (lam : ℝ) : ℝ := (1 + (3:ℝ) ^ lam) / (2:ℝ) ^ (1 + lam)
noncomputable def lamStar : ℝ := Real.logb 3 (Real.log 2 / Real.log (3 / 2))
noncomputable def rho : ℝ := phi lamStar
noncomputable def pStar : ℝ := Real.logb 3 2
noncomputable def H2 (p : ℝ) : ℝ := -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)
noncomputable def rStar : ℝ := 1 - H2 pStar

/-! ### Basic log facts -/

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
theorem logh_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
theorem logh_eq : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
  Real.log_div (by norm_num) (by norm_num)

/-- 3^{λ*} = ln2/ln(3/2). -/
theorem three_rpow_lamStar : (3:ℝ) ^ lamStar = Real.log 2 / Real.log (3 / 2) :=
  Real.rpow_logb (by norm_num) (by norm_num) (div_pos log2_pos logh_pos)

theorem rho_pos : 0 < rho := by
  unfold rho phi; positivity

/-- REDUCTION Lemma 4.1(4): r = 1 − H₂(p*) = −log₂ ρ. -/
theorem rStar_eq : rStar = -Real.logb 2 rho := by
  have h2 := log2_pos
  have h3 := log3_pos
  have hh := logh_pos
  have hhe := logh_eq
  have hL2 : Real.log 2 ≠ 0 := h2.ne'
  have hL3 : Real.log 3 ≠ 0 := h3.ne'
  have hLh : Real.log (3 / 2) ≠ 0 := hh.ne'
  -- the three log-log atoms
  set u := Real.log (Real.log 2) with hu
  set v := Real.log (Real.log 3) with hv
  set w := Real.log (Real.log (3 / 2)) with hw
  have hlam : lamStar = (u - w) / Real.log 3 := by
    unfold lamStar Real.logb
    rw [Real.log_div (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne' hLh]
  have h1a : 1 + (3:ℝ) ^ lamStar = Real.log 3 / Real.log (3 / 2) := by
    rw [three_rpow_lamStar]; field_simp; linarith
  have hlogrho : Real.log rho = (v - w) - (1 + lamStar) * Real.log 2 := by
    unfold rho phi
    rw [Real.log_div (by positivity) (by positivity), h1a,
      Real.log_div hL3 hLh, Real.log_rpow (by norm_num)]
  have hp : pStar = Real.log 2 / Real.log 3 := rfl
  have hq : 1 - pStar = Real.log (3 / 2) / Real.log 3 := by
    rw [hp]; field_simp; linarith
  have hlp : Real.log pStar = u - v := by rw [hp, Real.log_div hL2 hL3]
  have hlq : Real.log (1 - pStar) = w - v := by rw [hq, Real.log_div hLh hL3]
  unfold rStar H2 Real.logb
  rw [hlp, hlq, hlogrho, hq, hp, hlam]
  field_simp
  rw [hhe]
  ring

theorem rho_eq : rho = (2:ℝ) ^ (-rStar) := by
  rw [rStar_eq, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) rho_pos]

theorem lamStar_mem : 0 < lamStar ∧ lamStar < 1 := by
  have h2 := log2_pos
  have hh := logh_pos
  constructor
  · unfold lamStar
    apply Real.logb_pos (by norm_num)
    rw [one_lt_div hh]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · unfold lamStar
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (div_pos h2 hh), Real.rpow_one,
      div_lt_iff₀ hh]
    have : Real.log 2 < Real.log ((3 / 2) ^ 3) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this
    push_cast at this
    linarith

/-- r > 0: the KL divergence D(p*‖½) is positive since p* ≠ ½. -/
theorem rStar_pos : 0 < rStar := by
  have h2 := log2_pos
  have h3 := log3_pos
  have hh := logh_pos
  have hhe := logh_eq
  have hp : pStar = Real.log 2 / Real.log 3 := rfl
  have hp0 : 0 < pStar := by rw [hp]; positivity
  have hq0 : 0 < 1 - pStar := by
    have : 1 - pStar = Real.log (3 / 2) / Real.log 3 := by rw [hp]; field_simp; linarith
    rw [this]; positivity
  -- 2p* ≠ 1, since log 4 ≠ log 3
  have hp2 : 2 * pStar ≠ 1 := by
    rw [hp]
    intro h
    have h' : 2 * Real.log 2 = Real.log 3 := by field_simp at h; linarith
    have : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hq2 : 2 * (1 - pStar) ≠ 1 := by intro h; apply hp2; linarith
  -- log x < x − 1 at x = 1/(2p), and log x ≤ x − 1 at x = 1/(2q)
  have k1 : Real.log (1 / (2 * pStar)) < 1 / (2 * pStar) - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) (by
      intro h; apply hp2; field_simp at h; linarith)
  have k2 : Real.log (1 / (2 * (1 - pStar))) ≤ 1 / (2 * (1 - pStar)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp0.ne'] at k1
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hq0.ne'] at k2
  -- p·k1 + q·k2
  have e1 : pStar * (2 * pStar)⁻¹ = 1 / 2 := by field_simp
  have e2 : (1 - pStar) * (2 * (1 - pStar))⁻¹ = 1 / 2 := by field_simp
  have m1 := mul_lt_mul_of_pos_left k1 hp0
  have m2 := mul_le_mul_of_nonneg_left k2 hq0.le
  rw [mul_sub, e1] at m1
  rw [mul_sub, e2] at m2
  -- rStar · log 2 = log 2 + p log p + q log q
  have key : 0 < Real.log 2 + pStar * Real.log pStar + (1 - pStar) * Real.log (1 - pStar) := by
    nlinarith
  unfold rStar H2 Real.logb
  have : 1 - (-pStar * (Real.log pStar / Real.log 2) -
      (1 - pStar) * (Real.log (1 - pStar) / Real.log 2)) =
      (Real.log 2 + pStar * Real.log pStar + (1 - pStar) * Real.log (1 - pStar)) / Real.log 2 := by
    field_simp; ring
  rw [this]
  positivity

/-- r < 1/2, via ρ² ≥ (3/4)^{λ*} > 3/4 > 1/2 (AM–GM). -/
theorem rStar_lt_half : rStar < 1 / 2 := by
  obtain ⟨hl0, hl1⟩ := lamStar_mem
  set a := (3:ℝ) ^ lamStar with ha
  set b := (2:ℝ) ^ lamStar with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hrho : rho = (1 + a) / (2 * b) := by
    unfold rho phi
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  -- (3/4)^λ* = a / (b*b) and it exceeds 3/4
  have h34 : (3 / 4 : ℝ) < a / (b * b) := by
    have e : a / (b * b) = (3 / 4 : ℝ) ^ lamStar := by
      rw [Real.div_rpow (by norm_num) (by norm_num),
        show (4:ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    rw [e]
    have := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1) hl1
    rwa [Real.rpow_one] at this
  have hsq : a / (b * b) ≤ rho ^ 2 := by
    have : rho ^ 2 - a / (b * b) = (1 - a) ^ 2 / (4 * (b * b)) := by
      rw [hrho]; field_simp; ring
    have : 0 ≤ (1 - a) ^ 2 / (4 * (b * b)) := by positivity
    linarith
  have hr2 : (1 / 2 : ℝ) < rho ^ 2 := by linarith
  have hlog : Real.log (1 / 2) < Real.log (rho ^ 2) :=
    Real.log_lt_log (by norm_num) hr2
  rw [Real.log_pow, one_div, Real.log_inv] at hlog
  push_cast at hlog
  have h2 := log2_pos
  rw [rStar_eq]
  unfold Real.logb
  have : -(1 / 2 : ℝ) < Real.log rho / Real.log 2 := by
    rw [lt_div_iff₀ h2]; linarith
  linarith

end CollatzVerify.Stopping

#print axioms CollatzVerify.Stopping.rStar_eq
#print axioms CollatzVerify.Stopping.rho_eq
#print axioms CollatzVerify.Stopping.lamStar_mem
#print axioms CollatzVerify.Stopping.rStar_pos
#print axioms CollatzVerify.Stopping.rStar_lt_half

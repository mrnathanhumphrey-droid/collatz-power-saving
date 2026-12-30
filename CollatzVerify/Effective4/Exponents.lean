import CollatzVerify.Effective3.EntropyBounds

/-!
# The three ledger exponents α_D, α_IV, α_new and their gaps to GOAL = .9488094

With h = H₂(p*), L = log₂3, r = 1/26, ρ₂ = .00000233 (`Effective3.rho2`), ρ₃ = .00055 and
κ = (1 − h)/2 − ρ₂/8 (`Effective3.kappa`):
* discards: α_D = H₂(.63241) (R107 Lemma 3), bounded by `Effective3.H2_63241_lt`;
* layout IV: α_IV = h − (1 − h)·.032632 + (ρ₃·L·.63241 + ρ₂·(.032632 + .04))/4 (vr159 `aIV`);
* lines I–III: α_new = h − (1 − h)r + ρ₃L·.63241/4 + ρ₂(r + .072)/4 + κ(r − .0131)
  (R109 §15 (73); vr144 W1.9, vr156 S2).

Lean takes each α as its defining formula (the derivations are audited hypotheses;
see STATUS.md §E).
Both formulas are affine in h and L, so the enclosures `H2_pStar_mem`, `logb_two_three_mem_dec`
give them by `linarith`.

Results:
* .9484603 < α_IV < .9484604            (true value .948460340853)
* .948803221 < α_new < .948803222       (true value .948803221734)
* GOAL − α_D > .000005759, GOAL − α_IV > .000349, GOAL − α_new > .000006178.
-/

namespace CollatzVerify.Effective4

open Real CollatzVerify.Stopping CollatzVerify.Effective3

/-- The ledger target exponent GOAL = .9488094. -/
noncomputable def GOAL : ℝ := 0.9488094

/-- ρ₃ = .00055 (R104 ternary rate exponent). -/
noncomputable def rho3 : ℝ := 0.00055

/-- α_IV = h − (1 − h)·.032632 + (ρ₃·L·.63241 + ρ₂·(.032632 + .04))/4. -/
noncomputable def alphaIV : ℝ :=
  H2 pStar - (1 - H2 pStar) * 0.032632 +
    (rho3 * Real.logb 2 3 * 0.63241 + rho2 * (0.032632 + 0.04)) / 4

/-- α_new = h − (1 − h)r + ρ₃L·.63241/4 + ρ₂(r + .072)/4 + κ(r − .0131), r = 1/26. -/
noncomputable def alphaNew : ℝ :=
  H2 pStar - (1 - H2 pStar) * (1 / 26) + rho3 * Real.logb 2 3 * 0.63241 / 4 +
    rho2 * (1 / 26 + 0.072) / 4 + kappa * (1 / 26 - 0.0131)

/-- **α_IV < .9484604** (margin 6e-11; the bound .94846035, with 9e-12 of room,
would be too tight). -/
theorem alphaIV_lt : alphaIV < (0.9484604 : ℝ) := by
  obtain ⟨h1, h2⟩ := H2_pStar_mem
  obtain ⟨l1, l2⟩ := logb_two_three_mem_dec
  unfold alphaIV rho3 rho2
  linarith

/-- α_IV > .9484603. -/
theorem alphaIV_gt : (0.9484603 : ℝ) < alphaIV := by
  obtain ⟨h1, h2⟩ := H2_pStar_mem
  obtain ⟨l1, l2⟩ := logb_two_three_mem_dec
  unfold alphaIV rho3 rho2
  linarith

/-- **α_new < .948803222** (the outward R109 value; margin 2.7e-10). -/
theorem alphaNew_lt : alphaNew < (0.948803222 : ℝ) := by
  obtain ⟨h1, h2⟩ := H2_pStar_mem
  obtain ⟨l1, l2⟩ := logb_two_three_mem_dec
  unfold alphaNew kappa rho3 rho2
  linarith

/-- α_new > .948803221. -/
theorem alphaNew_gt : (0.948803221 : ℝ) < alphaNew := by
  obtain ⟨h1, h2⟩ := H2_pStar_mem
  obtain ⟨l1, l2⟩ := logb_two_three_mem_dec
  unfold alphaNew kappa rho3 rho2
  linarith

/-- **Discards gap**: GOAL − H₂(.63241) > .000005759. -/
theorem goal_sub_alphaD : (0.000005759 : ℝ) < GOAL - H2 0.63241 := by
  have := H2_63241_lt
  unfold GOAL
  linarith

/-- **IV gap**: GOAL − α_IV > .000349. -/
theorem goal_sub_alphaIV : (0.000349 : ℝ) < GOAL - alphaIV := by
  have := alphaIV_lt
  unfold GOAL
  linarith

/-- **I–III gap**: GOAL − α_new > .000006178. -/
theorem goal_sub_alphaNew : (0.000006178 : ℝ) < GOAL - alphaNew := by
  have := alphaNew_lt
  unfold GOAL
  linarith

end CollatzVerify.Effective4

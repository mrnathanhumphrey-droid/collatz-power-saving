import CollatzVerify.Stopping.Chernoff
import CollatzVerify.Stopping.Terras

/-!
# Independent audit sanity checks for `CollatzVerify.Stopping` (2026-11-24)

Imports the original library only; defines nothing new.
-/

namespace CollatzVerify.StoppingAudit.Sanity
open CollatzVerify.Stopping Finset

/-! ## Part 1D: sanity values -/

-- S1: T is the shortcut map
example : T 27 = 41 := by decide
example : T 8 = 4 := by decide
example : T 0 = 0 := by decide

-- S2: o 3 27 = 2 (27 odd, 41 odd, 62 even)
example : o 3 27 = 2 := by decide
example : e 0 27 = 1 ∧ e 1 27 = 1 ∧ e 2 27 = 0 := by decide

-- S3: sigma(27) = 59 shortcut steps: survives 58, not 59
example : Survives 58 27 := by decide +kernel
example : ¬ Survives 59 27 := by decide +kernel
example : T^[59] 27 < 27 := by decide +kernel

-- S4: W 3 = [8, 16)
example : W 3 = Finset.Ico 8 16 := by rfl

-- S5: Gap 17 1538 is false; failing pair (485, 306)
example : ¬ Gap 17 1538 := by
  intro h
  have := h 485 306 (by norm_num) (by norm_num) (by decide +kernel)
  revert this
  decide +kernel

-- S5b: Gap 18 1539 is false; failing pair (1539, 971)
example : ¬ Gap 18 1539 := by
  intro h
  have := h 1539 971 (by norm_num) (by norm_num) (by decide +kernel)
  revert this
  decide +kernel

-- S5c: the certificate loop itself returns false at (17, 1538) and (18, 1539)
example : gapLoop 17 1538 1 0 = false := by decide +kernel
example : gapLoop 18 1539 1 0 = false := by decide +kernel

-- S6: non-triviality: Σ_{A 2 2} runMin 2 3 1 = 27/8 < 4 = #W 2
example : ∑ n ∈ A 2 2, runMin 2 3 (by norm_num) 1 n < ((W 2).card : ℝ) := by
  have hA : A 2 2 = {7} := by decide
  have hW : (W 2).card = 4 := by decide
  have hI : Finset.Ioc 2 3 = {3} := by decide
  have ho : o 3 7 = 3 := by decide
  rw [hA, hW, Finset.sum_singleton]
  unfold runMin
  simp only [hI, Finset.inf'_singleton, Real.rpow_one, x, ho]
  norm_num

/-! ## Part 1B: vacuity witnesses -/

-- V0: Gap 18 1538 and its monotone consequences are inhabited
example : Gap 20 100 := gap_mono gap_18_1538 (by norm_num) (by norm_num)

-- V1: W 18 and A 18 18 are nonempty; 2^18 + 27 ∈ A 18 18
example : 2 ^ 18 + 1 ∈ W 18 := by simp [W]
example : 2 ^ 18 + 27 ∈ A 18 18 := by
  rw [A, Finset.mem_filter]
  refine ⟨by simp [W], ?_⟩
  decide +kernel

-- V2: lemma_1_4 with l = 18, k = 100, n = 2^18 + 1, t = 5
example : Survives 5 (2 ^ 18 + 1) ↔ ∀ s ∈ Icc 1 5, 2 ^ s < 3 ^ o s (2 ^ 18 + 1) :=
  lemma_1_4 (l := 18) (k := 100) (gap_mono gap_18_1538 le_rfl (by norm_num))
    (by simp [W]) (by norm_num)

-- V3: lemma_1_4_set with l = 18, k = 100
example : (W 18).filter (Survives 100) = A 18 100 :=
  lemma_1_4_set (gap_mono gap_18_1538 le_rfl (by norm_num))

-- V4: survivor_alive with a genuine survivor: n = 2^18 + 27 (sigma = 26), t = 25
example : 2 ^ 25 < 3 ^ o 25 (2 ^ 18 + 27) :=
  survivor_alive (l := 18) (by norm_num) (by norm_num) (by norm_num) (by simp [W])
    (by decide +kernel)

-- V4b: the survival hypothesis genuinely holds at t = 25 and fails at t = 26
example : Survives 25 (2 ^ 18 + 27) := by decide +kernel
example : ¬ Survives 26 (2 ^ 18 + 27) := by decide +kernel

-- V5: prop_1_5_i with l = 18, k = 19, λ = 1/2
example : (((W 18).filter (Survives 19)).card : ℝ) ≤
      ∑ n ∈ A 18 18, runMin 18 19 (by norm_num) (1 / 2) n ∧
    ∑ n ∈ A 18 18, runMin 18 19 (by norm_num) (1 / 2) n ≤
      ∑ n ∈ W 18, runMin 18 19 (by norm_num) (1 / 2) n :=
  prop_1_5_i (gap_mono gap_18_1538 le_rfl (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num)

-- V6: prop_1_5_i_concrete with l = 18, k = 1538, λ = 0.48808
example : (((W 18).filter (Survives 1538)).card : ℝ) ≤
    ∑ n ∈ A 18 18, runMin 18 1538 (by norm_num) 0.48808 n :=
  prop_1_5_i_concrete le_rfl (by norm_num) le_rfl (by norm_num)

end CollatzVerify.StoppingAudit.Sanity

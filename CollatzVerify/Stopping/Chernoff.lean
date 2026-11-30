import CollatzVerify.Stopping.Survival
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Chernoff / running-min reduction: REDUCTION_LD_2026_11_24 Prop 1.5(i)
-/

namespace CollatzVerify.Stopping
open Finset

/-- Counting by weights: #B ≤ Σ_{n∈S} w(n) when w ≥ 0 on S and w ≥ 1 on B ⊆ S. -/
theorem card_le_sum_weights (S B : Finset ℕ) (hBS : B ⊆ S) (w : ℕ → ℝ)
    (hw0 : ∀ n ∈ S, 0 ≤ w n) (hw1 : ∀ n ∈ B, 1 ≤ w n) : (B.card : ℝ) ≤ ∑ n ∈ S, w n := by
  calc (B.card : ℝ) = ∑ n ∈ B, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ B, w n := Finset.sum_le_sum hw1
    _ ≤ ∑ n ∈ S, w n := Finset.sum_le_sum_of_subset_of_nonneg hBS (fun i hi _ => hw0 i hi)

/-- min_{l<t≤k} x_t(n)^λ. -/
noncomputable def runMin (l k : ℕ) (hlk : l < k) (lam : ℝ) (n : ℕ) : ℝ :=
  (Ioc l k).inf' ⟨k, by simp [hlk]⟩ (fun t => x t n ^ lam)       -- Real.rpow

theorem runMin_nonneg (l k : ℕ) (hlk : l < k) (lam : ℝ) (n : ℕ) :
    0 ≤ runMin l k hlk lam n := by
  unfold runMin
  apply Finset.le_inf'
  intro t _
  apply Real.rpow_nonneg
  unfold x
  positivity

/-- Prop 1.5(i): under (Gap_{l,k}), #{n ∈ W_l : σ(n) > k} ≤ Σ_{A_l} min x_t^λ ≤ Σ_{W_l} min x_t^λ. -/
theorem prop_1_5_i {l k : ℕ} (hG : Gap l k) (hl : 1 ≤ l) (hlk : l < k) {lam : ℝ} (hlam : 0 < lam) :
    (((W l).filter (Survives k)).card : ℝ) ≤ ∑ n ∈ A l l, runMin l k hlk lam n ∧
    ∑ n ∈ A l l, runMin l k hlk lam n ≤ ∑ n ∈ W l, runMin l k hlk lam n := by
  have halive : ∀ n ∈ (W l).filter (Survives k), ∀ t ∈ Icc 1 k, 2 ^ t < 3 ^ o t n := by
    intro n hn
    rw [Finset.mem_filter] at hn
    exact (lemma_1_4 hG hn.1 le_rfl).1 hn.2
  refine ⟨card_le_sum_weights _ _ ?_ _ (fun n _ => runMin_nonneg l k hlk lam n) ?_, ?_⟩
  · intro n hn
    have hW := (Finset.mem_filter.1 hn).1
    simp only [A, Finset.mem_filter]
    refine ⟨hW, fun t ht => halive n hn t ?_⟩
    rw [Finset.mem_Icc] at ht ⊢
    omega
  · intro n hn
    unfold runMin
    apply Finset.le_inf'
    intro t ht
    rw [Finset.mem_Ioc] at ht
    have h1 : 1 < x t n :=
      (one_lt_x_iff t n).2 (halive n hn t (Finset.mem_Icc.2 ⟨by omega, ht.2⟩))
    exact Real.one_le_rpow h1.le hlam.le
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => runMin_nonneg l k hlk lam i)

/-- Prop 1.5(i) in the concrete range l ≥ 18, k ≤ 1538 (Lemma 1.4(a)). -/
theorem prop_1_5_i_concrete {l k : ℕ} (hl : 18 ≤ l) (hlk : l < k) (hk : k ≤ 1538) {lam : ℝ} (hlam : 0 < lam) :
    (((W l).filter (Survives k)).card : ℝ) ≤ ∑ n ∈ A l l, runMin l k hlk lam n :=
  (prop_1_5_i (gap_mono gap_18_1538 hl hk) (by omega) hlk hlam).1

end CollatzVerify.Stopping

#print axioms CollatzVerify.Stopping.card_le_sum_weights
#print axioms CollatzVerify.Stopping.prop_1_5_i
#print axioms CollatzVerify.Stopping.prop_1_5_i_concrete

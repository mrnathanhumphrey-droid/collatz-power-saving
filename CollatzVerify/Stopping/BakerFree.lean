import CollatzVerify.Stopping.Chernoff

/-!
# Baker-free reduction (REDUCTION_LD_2026_11_24 Lemma 1.3, Prop 1.5(ii)) and Gap_{20,2592}
-/

namespace CollatzVerify.Stopping
open Finset

/-! ### Lemma 1.4(a), second range -/

/-- The finite computation for Gap_{20,2592}, checked by the kernel (approved). -/
theorem gapLoop_20_2592 : gapLoop 20 2592 1 0 = true := by decide +kernel

/-- REDUCTION Lemma 1.4(a), second range: (Gap_{20,2592}). -/
theorem gap_20_2592 : Gap 20 2592 := by
  intro t o' h1 hk ho
  exact gapLoop_sound 20 2592 1 0 gapLoop_20_2592 t h1 (by omega) o' ho

/-! ### Lemma 1.3 -/

/-- While 2^j ≤ 2·3^{o_j} for every j < t, C_t ≤ o_t·3^{o_t} (i.e. S_t ≤ o_t). -/
theorem C_le_half_alive (n t : ℕ) (h : ∀ j < t, 2 ^ j ≤ 2 * 3 ^ o j n) :
    C t n ≤ o t n * 3 ^ o t n := by
  induction t with
  | zero => simp [C]
  | succ t ih =>
    have ih' := ih (fun j hj => h j (by omega))
    rcases Nat.mod_two_eq_zero_or_one (T^[t] n) with hp | hp
    · have he : e t n = 0 := hp
      have hC : C (t + 1) n = C t n := by simp [C, he]
      rw [hC, o_succ, he, add_zero]
      exact ih'
    · have he : e t n = 1 := hp
      have hC : C (t + 1) n = 3 * C t n + 2 ^ t := by simp [C, he]
      have ht := h t (by omega)
      rw [hC, o_succ, he, pow_succ]
      nlinarith [ih', ht]

/-- The step of Lemma 1.3: from T^t(n) ≥ n and S_t ≤ o_t, get 2^t (n−t) ≤ n 3^{o_t}. -/
theorem lemma_1_3_step (n t : ℕ) (htn : t ≤ n) (hT : n ≤ T^[t] n)
    (hC : C t n ≤ o t n * 3 ^ o t n) : 2 ^ t * (n - t) ≤ n * 3 ^ o t n := by
  have h11 := lemma_1_1 t n
  have hot := o_le t n
  obtain ⟨d, rfl⟩ : ∃ d, n = d + t := ⟨n - t, by omega⟩
  rw [show d + t - t = d by omega]
  set X := 2 ^ t
  set Y := 3 ^ o t (d + t)
  have hC' : C t (d + t) ≤ t * Y := le_trans hC (Nat.mul_le_mul_right _ hot)
  -- X (d+t) ≤ Y (d + 2t)
  have h1 : X * (d + t) ≤ Y * (d + 2 * t) := by
    have : X * (d + t) ≤ X * T^[t] (d + t) := Nat.mul_le_mul_left _ hT
    nlinarith
  -- multiply through by (d + 2t) and cancel
  by_cases hpos : d + 2 * t = 0
  · have : d = 0 := by omega
    subst this; simp
  · have hpos' : 0 < d + 2 * t := Nat.pos_of_ne_zero hpos
    have key : X * d * (d + 2 * t) ≤ Y * (d + t) * (d + 2 * t) := by
      have hsq : d * (d + 2 * t) ≤ (d + t) * (d + t) := by nlinarith
      calc X * d * (d + 2 * t) = X * (d * (d + 2 * t)) := by ring
        _ ≤ X * ((d + t) * (d + t)) := Nat.mul_le_mul_left _ hsq
        _ = (X * (d + t)) * (d + t) := by ring
        _ ≤ (Y * (d + 2 * t)) * (d + t) := Nat.mul_le_mul_right _ h1
        _ = Y * (d + t) * (d + 2 * t) := by ring
    have := Nat.le_of_mul_le_mul_right key hpos'
    calc X * d ≤ Y * (d + t) := this
      _ = (d + t) * Y := by ring

/-- Lemma 1.3 support: every j ≤ t ≤ k has 2^j ≤ 2·3^{o_j} (x_j ≥ 1/2). -/
theorem half_alive {k n : ℕ} (hS : Survives k n) (hk : 2 * k ≤ n) :
    ∀ t ≤ k, ∀ j ≤ t, 2 ^ j ≤ 2 * 3 ^ o j n := by
  intro t
  induction t with
  | zero => intro _ j hj; have : j = 0 := by omega
            subst this; simp [o]
  | succ t ih =>
    intro htk j hj
    rcases Nat.lt_or_ge j (t + 1) with hlt | hge
    · exact ih (by omega) j (by omega)
    · have hj' : j = t + 1 := by omega
      subst hj'
      have hC := C_le_half_alive n (t + 1) (fun j hj => ih (by omega) j (by omega))
      have hstep := lemma_1_3_step n (t + 1) (by omega) (hS (t + 1) htk) hC
      -- 2^{t+1}·n ≤ 2^{t+1}·2(n − (t+1)) ≤ 2 n 3^o
      have hn : 0 < n := by omega
      have h2 : n ≤ 2 * (n - (t + 1)) := by omega
      have : 2 ^ (t + 1) * n ≤ (2 * 3 ^ o (t + 1) n) * n := by
        calc 2 ^ (t + 1) * n ≤ 2 ^ (t + 1) * (2 * (n - (t + 1))) := Nat.mul_le_mul_left _ h2
          _ = 2 * (2 ^ (t + 1) * (n - (t + 1))) := by ring
          _ ≤ 2 * (n * 3 ^ o (t + 1) n) := Nat.mul_le_mul_left _ hstep
          _ = (2 * 3 ^ o (t + 1) n) * n := by ring
      exact Nat.le_of_mul_le_mul_right this hn

/-- REDUCTION Lemma 1.3: σ(n) > k, k ≤ n/2 ⇒ x_t(n) ≥ 1 − t/n (ℕ form). -/
theorem lemma_1_3 {k n : ℕ} (hS : Survives k n) (hk : 2 * k ≤ n) :
    ∀ t ∈ Icc 1 k, 2 ^ t * (n - t) ≤ n * 3 ^ o t n := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  have hC := C_le_half_alive n t (fun j hj => half_alive hS hk t ht.2 j hj.le)
  exact lemma_1_3_step n t (by omega) (hS t ht.2) hC

theorem lemma_1_3_real {k n : ℕ} (hS : Survives k n) (hk : 2 * k ≤ n) :
    ∀ t ∈ Icc 1 k, 1 - (t:ℝ) / n ≤ x t n ∧ (1 / 2 : ℝ) ≤ x t n := by
  intro t ht
  have ht' := Finset.mem_Icc.1 ht
  have hn : (0:ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have h2t : (0:ℝ) < 2 ^ t := by positivity
  have hmain := lemma_1_3 hS hk t ht
  have hhalf := half_alive hS hk t ht'.2 t le_rfl
  have hcast : (2:ℝ) ^ t * ((n:ℝ) - t) ≤ n * 3 ^ o t n := by
    have : ((2 ^ t * (n - t) : ℕ) : ℝ) ≤ ((n * 3 ^ o t n : ℕ) : ℝ) := by exact_mod_cast hmain
    push_cast [Nat.cast_sub (show t ≤ n by omega)] at this
    exact this
  have hhalfR : (2:ℝ) ^ t ≤ 2 * 3 ^ o t n := by exact_mod_cast hhalf
  unfold x
  constructor
  · rw [show (1:ℝ) - t / n = (n - t) / n by field_simp, div_le_div_iff₀ hn h2t]
    nlinarith
  · rw [div_le_div_iff₀ (by norm_num) h2t]
    linarith

/-! ### A'_l -/

/-- Decidability of the A' membership predicate (needed by `filter`; elaboration aid only). -/
instance A'_dec (l : ℕ) :
    DecidablePred (fun n : ℕ => ∀ t ∈ Icc 1 l, 2 ^ t * (2 ^ l - t) ≤ 2 ^ l * 3 ^ o t n) :=
  fun _ => by infer_instance

/-- A'_l = {n ∈ W_l : x_t(n) ≥ 1 − t·2^{−l} ∀ 1 ≤ t ≤ l} (ℕ form). -/
def A' (l : ℕ) : Finset ℕ :=
  (W l).filter (fun n => ∀ t ∈ Icc 1 l, 2 ^ t * (2 ^ l - t) ≤ 2 ^ l * 3 ^ o t n)

theorem mem_A'_iff_real (l n : ℕ) :
    n ∈ A' l ↔ n ∈ W l ∧ ∀ t ∈ Icc 1 l, 1 - (t:ℝ) / 2 ^ l ≤ x t n := by
  unfold A'
  rw [Finset.mem_filter]
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro t ht
  have htl : t ≤ 2 ^ l := by
    have := Nat.lt_two_pow_self (n := l)
    have := (Finset.mem_Icc.1 ht).2
    omega
  have h2l : (0:ℝ) < 2 ^ l := by positivity
  have h2t : (0:ℝ) < 2 ^ t := by positivity
  unfold x
  rw [show (1:ℝ) - t / 2 ^ l = (2 ^ l - t) / 2 ^ l by field_simp, div_le_div_iff₀ h2l h2t]
  constructor
  · intro h
    have : ((2 ^ t * (2 ^ l - t) : ℕ) : ℝ) ≤ ((2 ^ l * 3 ^ o t n : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub htl] at this
    linarith
  · intro h
    have : ((2 ^ t * (2 ^ l - t) : ℕ) : ℝ) ≤ ((2 ^ l * 3 ^ o t n : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub htl]
      linarith
    exact_mod_cast this

theorem A_subset_A' (l : ℕ) : A l l ⊆ A' l := by
  intro n hn
  simp only [A, A', Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, fun t ht => ?_⟩
  have h := hn.2 t ht
  calc 2 ^ t * (2 ^ l - t) ≤ 2 ^ t * 2 ^ l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ 3 ^ o t n * 2 ^ l := Nat.mul_le_mul_right _ h.le
    _ = 2 ^ l * 3 ^ o t n := by ring

theorem A'_eq_A {l : ℕ} (hl : 1 ≤ l) (hG : Gap (l - 1) l) : A' l = A l l := by
  apply Finset.Subset.antisymm _ (A_subset_A' l)
  intro n hn
  simp only [A, A', Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, fun t ht => ?_⟩
  have h := hn.2 t ht
  have ht' := Finset.mem_Icc.1 ht
  by_contra hc
  have hle : 3 ^ o t n ≤ 2 ^ t := by omega
  have hlt : 3 ^ o t n < 2 ^ t := by
    have h3 : 3 ^ o t n % 2 = 1 := by simp [Nat.pow_mod]
    have h2 : 2 ^ t % 2 = 0 := by
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [pow_succ]; omega
    omega
  have hgap := hG t (o t n) ht'.1 ht'.2 hlt
  rw [show l - 1 + 1 = l by omega] at hgap
  have htl : t ≤ 2 ^ l := by
    have := Nat.lt_two_pow_self (n := l)
    omega
  obtain ⟨D, hD⟩ : ∃ D, 2 ^ t = 3 ^ o t n + D := ⟨2 ^ t - 3 ^ o t n, by omega⟩
  rw [show 2 ^ t - 3 ^ o t n = D by omega] at hgap
  have hsplit : 2 ^ t * (2 ^ l - t) + 2 ^ t * t = 2 ^ t * 2 ^ l := by
    rw [← Nat.mul_add, Nat.sub_add_cancel htl]
  rw [hD] at hsplit hgap
  nlinarith

theorem A'_eq_A_range {l : ℕ} (h1 : 19 ≤ l) (h2 : l ≤ 2592) : A' l = A l l := by
  apply A'_eq_A (by omega)
  rcases Nat.lt_or_ge l 1539 with h | h
  · exact gap_mono gap_18_1538 (by omega) (by omega)
  · exact gap_mono gap_20_2592 (by omega) h2

/-! ### Prop 1.5(ii) -/

/-- REDUCTION Prop 1.5(ii) (Baker-free form). -/
theorem prop_1_5_ii {l k : ℕ} (hl : 1 ≤ l) (hlk : l < k) (hk : k ≤ 2 ^ (l - 1)) {lam : ℝ} (hlam : 0 < lam) :
    (((W l).filter (Survives k)).card : ℝ) ≤
      (1 - (k : ℝ) / 2 ^ l) ^ (-lam) * ∑ n ∈ A' l, runMin l k hlk lam n := by
  have h2l : (2:ℕ) ^ l = 2 * 2 ^ (l - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h2lR : (0:ℝ) < 2 ^ l := by positivity
  set cc : ℝ := 1 - (k:ℝ) / 2 ^ l with hcc
  have hcc_half : (1 / 2 : ℝ) ≤ cc := by
    have : (2 * k : ℝ) ≤ 2 ^ l := by
      have : 2 * k ≤ 2 ^ l := by omega
      exact_mod_cast this
    rw [hcc]
    have : (k:ℝ) / 2 ^ l ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h2lR (by norm_num)]; linarith
    linarith
  have hcc0 : 0 < cc := by linarith
  -- facts about a survivor
  have hsurv : ∀ n ∈ (W l).filter (Survives k),
      n ∈ A' l ∧ ∀ t ∈ Ioc l k, cc ≤ x t n := by
    intro n hn
    rw [Finset.mem_filter] at hn
    have hW := Finset.mem_Ico.1 (show n ∈ Finset.Ico (2 ^ l) (2 ^ (l + 1)) from hn.1)
    have h2k : 2 * k ≤ n := by omega
    have hnR : (2:ℝ) ^ l ≤ n := by exact_mod_cast hW.1
    have hreal := lemma_1_3_real hn.2 h2k
    have bound : ∀ t ∈ Icc 1 k, 1 - (t:ℝ) / 2 ^ l ≤ x t n := by
      intro t ht
      have := (hreal t ht).1
      have : (t:ℝ) / n ≤ t / 2 ^ l :=
        div_le_div_of_nonneg_left (by positivity) h2lR hnR
      linarith
    refine ⟨(mem_A'_iff_real l n).2 ⟨hn.1, fun t ht => bound t ?_⟩, fun t ht => ?_⟩
    · rw [Finset.mem_Icc] at ht ⊢; omega
    · have ht' := Finset.mem_Ioc.1 ht
      have h1 := bound t (Finset.mem_Icc.2 ⟨by omega, ht'.2⟩)
      have : (t:ℝ) / 2 ^ l ≤ k / 2 ^ l := by
        apply div_le_div_of_nonneg_right _ h2lR.le
        exact_mod_cast ht'.2
      rw [hcc]; linarith
  -- weights
  have hw0 : ∀ n ∈ A' l, 0 ≤ cc ^ (-lam) * runMin l k hlk lam n :=
    fun n _ => mul_nonneg (Real.rpow_nonneg hcc0.le _) (runMin_nonneg l k hlk lam n)
  have hw1 : ∀ n ∈ (W l).filter (Survives k), 1 ≤ cc ^ (-lam) * runMin l k hlk lam n := by
    intro n hn
    have hge : cc ^ lam ≤ runMin l k hlk lam n := by
      unfold runMin
      apply Finset.le_inf'
      intro t ht
      exact Real.rpow_le_rpow hcc0.le ((hsurv n hn).2 t ht) hlam.le
    have hpos : 0 < cc ^ (-lam) := Real.rpow_pos_of_pos hcc0 _
    calc (1:ℝ) = cc ^ (-lam) * cc ^ lam := by
          rw [Real.rpow_neg hcc0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hcc0 _).ne']
      _ ≤ cc ^ (-lam) * runMin l k hlk lam n := mul_le_mul_of_nonneg_left hge hpos.le
  have := card_le_sum_weights (A' l) ((W l).filter (Survives k))
    (fun n hn => (hsurv n hn).1) (fun n => cc ^ (-lam) * runMin l k hlk lam n) hw0 hw1
  rw [← Finset.mul_sum] at this
  exact this

end CollatzVerify.Stopping

#print axioms CollatzVerify.Stopping.gap_20_2592
#print axioms CollatzVerify.Stopping.lemma_1_3
#print axioms CollatzVerify.Stopping.lemma_1_3_real
#print axioms CollatzVerify.Stopping.mem_A'_iff_real
#print axioms CollatzVerify.Stopping.A_subset_A'
#print axioms CollatzVerify.Stopping.A'_eq_A
#print axioms CollatzVerify.Stopping.A'_eq_A_range
#print axioms CollatzVerify.Stopping.prop_1_5_ii

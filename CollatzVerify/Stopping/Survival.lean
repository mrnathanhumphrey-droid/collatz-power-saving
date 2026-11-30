import CollatzVerify.Stopping.GapCheck
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Survival criterion (REDUCTION_LD_2026_11_24 §1, Lemmas 1.1, 1.2, 1.4)

All inequalities are the source's real inequalities multiplied through by powers of 2.
-/

namespace CollatzVerify.Stopping
open Finset

/-! ### Elementary facts about `T`, `e`, `o`, `C` -/

theorem two_mul_T_even {y : ℕ} (h : y % 2 = 0) : 2 * T y = y := by
  unfold T; rw [if_pos h]; omega

theorem two_mul_T_odd {y : ℕ} (h : y % 2 = 1) : 2 * T y = 3 * y + 1 := by
  unfold T; rw [if_neg (by omega)]; omega

theorem o_succ (t n : ℕ) : o (t + 1) n = o t n + e t n := by
  simp [o, Finset.sum_range_succ]

theorem e_le_one (t n : ℕ) : e t n ≤ 1 := by
  unfold e; omega

theorem o_le (t n : ℕ) : o t n ≤ t := by
  induction t with
  | zero => simp [o]
  | succ t ih => rw [o_succ]; have := e_le_one t n; omega

theorem o_zero_right (t : ℕ) : o t 0 = 0 := by
  have hfix : ∀ i, T^[i] 0 = 0 := fun i => Function.iterate_fixed (by simp [T]) i
  simp [o, e, hfix]

/-- The real/natural bridge: x_t(n) > 1 ⟺ 3^{o_t} > 2^t. -/
theorem one_lt_x_iff (t n : ℕ) : 1 < x t n ↔ 2 ^ t < 3 ^ o t n := by
  unfold x
  rw [one_lt_div (by positivity)]
  norm_cast

/-- Lemma 1.1 (affine form), times 2^t. -/
theorem lemma_1_1 (t n : ℕ) : 2 ^ t * T^[t] n = 3 ^ o t n * n + C t n := by
  induction t with
  | zero => simp [o, C]
  | succ t ih =>
    rw [Function.iterate_succ_apply', o_succ]
    rcases Nat.mod_two_eq_zero_or_one (T^[t] n) with h | h
    · have he : e t n = 0 := h
      have hC : C (t + 1) n = C t n := by simp [C, he]
      rw [he, hC, add_zero, pow_succ, mul_assoc, two_mul_T_even h, ih]
    · have he : e t n = 1 := h
      have hC : C (t + 1) n = 3 * C t n + 2 ^ t := by simp [C, he]
      rw [he, hC, pow_succ, mul_assoc, two_mul_T_odd h]
      have : 2 ^ t * (3 * T^[t] n + 1) = 3 * (2 ^ t * T^[t] n) + 2 ^ t := by ring
      rw [this, ih]
      ring

/-- Lemma 1.2: x_t(n) > 1 ⇒ T^t(n) > n. -/
theorem lemma_1_2 (t n : ℕ) (h : 2 ^ t < 3 ^ o t n) : n < T^[t] n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [o_zero_right, pow_zero] at h
    have := Nat.one_le_two_pow (n := t)
    omega
  · have h1 := lemma_1_1 t n
    have h2 : 2 ^ t * n < 3 ^ o t n * n := Nat.mul_lt_mul_of_lt_of_le h (le_refl n) hn
    have h3 : 2 ^ t * n < 2 ^ t * T^[t] n := by omega
    exact Nat.lt_of_mul_lt_mul_left h3

/-- Lemma 1.2(3): A_k ⊆ {n ∈ W_l : σ(n) > k}. -/
theorem lemma_1_2_subset (l k : ℕ) : A l k ⊆ (W l).filter (Survives k) := by
  intro n hn
  simp only [A, Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, fun s hs => ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp
  · exact le_of_lt (lemma_1_2 s n (hn.2 s (Finset.mem_Icc.2 ⟨hs0, hs⟩)))

/-- Invariant behind S_s < (s-1)/2: while alive, 2·C_t ≤ o_t·3^{o_t}. -/
theorem C_bound (t n : ℕ) (h : ∀ j ∈ Icc 1 t, 2 ^ j < 3 ^ o j n) :
    2 * C t n ≤ o t n * 3 ^ o t n := by
  induction t with
  | zero => simp [C]
  | succ t ih =>
    have ih' := ih (fun j hj => h j (by simp only [Finset.mem_Icc] at hj ⊢; omega))
    rcases Nat.mod_two_eq_zero_or_one (T^[t] n) with hp | hp
    · have he : e t n = 0 := hp
      have hC : C (t + 1) n = C t n := by simp [C, he]
      rw [hC, o_succ, he, add_zero]
      exact ih'
    · have he : e t n = 1 := hp
      have hC : C (t + 1) n = 3 * C t n + 2 ^ t := by simp [C, he]
      have hal := h (t + 1) (by simp)
      rw [o_succ, he, pow_succ, pow_succ] at hal
      rw [hC, o_succ, he, pow_succ]
      nlinarith [ih', hal]

/-- Lemma 1.4 (exactness of the script criterion), under (Gap_{l,k}). -/
theorem lemma_1_4 {l k n t : ℕ} (hG : Gap l k) (hn : n ∈ W l) (ht : t ≤ k) :
    Survives t n ↔ ∀ s ∈ Icc 1 t, 2 ^ s < 3 ^ o s n := by
  constructor
  · intro hS
    by_contra hne
    push Not at hne
    have hex : ∃ s, 1 ≤ s ∧ s ≤ t ∧ ¬ 2 ^ s < 3 ^ o s n := by
      obtain ⟨s, hs, h⟩ := hne
      exact ⟨s, (Finset.mem_Icc.1 hs).1, (Finset.mem_Icc.1 hs).2, by omega⟩
    classical
    let s := Nat.find hex
    have hs : 1 ≤ s ∧ s ≤ t ∧ ¬ 2 ^ s < 3 ^ o s n := Nat.find_spec hex
    have hmin : ∀ j, j < s → ¬ (1 ≤ j ∧ j ≤ t ∧ ¬ 2 ^ j < 3 ^ o j n) :=
      fun j hj => Nat.find_min hex hj
    obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    -- alive at every 1 ≤ j ≤ s'
    have halive : ∀ j ∈ Icc 1 s', 2 ^ j < 3 ^ o j n := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have := hmin j (by omega)
      by_contra hc
      exact this ⟨hj.1, by omega, hc⟩
    have hs'le : 2 ^ s' ≤ 3 ^ o s' n := by
      rcases Nat.eq_zero_or_pos s' with h0 | hpos
      · subst h0; simp [o]
      · exact le_of_lt (halive s' (Finset.mem_Icc.2 ⟨hpos, le_rfl⟩))
    have hdead : 3 ^ o s n ≤ 2 ^ s := by have := hs.2.2; omega
    -- step s' is even
    have heven : e s' n = 0 := by
      have := e_le_one s' n
      by_contra hc
      have he1 : e s' n = 1 := by omega
      have : o s n = o s' n + 1 := by rw [hs', o_succ, he1]
      rw [this, hs', pow_succ, pow_succ] at hdead
      have hpos : 0 < 3 ^ o s' n := by positivity
      omega
    have hos : o s n = o s' n := by rw [hs', o_succ, heven, add_zero]
    have hCs : C s n = C s' n := by rw [hs']; simp [C, heven]
    -- 3^{o_s} ≠ 2^s by parity
    have hlt : 3 ^ o s n < 2 ^ s := by
      have h3 : 3 ^ o s n % 2 = 1 := by simp [Nat.pow_mod]
      have h2 : 2 ^ s % 2 = 0 := by rw [hs', pow_succ]; omega
      omega
    -- the Gap inequality at (s, o_s)
    have hgap := hG s (o s n) hs.1 (le_trans hs.2.1 ht) hlt
    have hW := Finset.mem_Ico.1 hn
    have h2l : 2 ^ (l + 1) ≤ 2 * n := by rw [pow_succ]; omega
    obtain ⟨D, hD⟩ : ∃ D, 2 ^ s = 3 ^ o s n + D := ⟨2 ^ s - 3 ^ o s n, by omega⟩
    have hDsub : 2 ^ s - 3 ^ o s n = D := by omega
    rw [hDsub] at hgap
    -- 2·C_s ≤ s'·3^{o_s} ≤ s·2^s
    have hCb := C_bound s' n halive
    rw [← hos, ← hCs] at hCb
    have hos' : o s n ≤ s' := by rw [hos]; exact o_le s' n
    have hC1 : 2 * C s n ≤ s * 2 ^ s := by
      calc 2 * C s n ≤ o s n * 3 ^ o s n := hCb
        _ ≤ s * 2 ^ s := Nat.mul_le_mul (by omega) (by omega)
    have hC2 : 2 * C s n < 2 * n * D := by
      calc 2 * C s n ≤ s * 2 ^ s := hC1
        _ < 2 ^ (l + 1) * D := hgap
        _ ≤ 2 * n * D := Nat.mul_le_mul_right _ h2l
    have hC3 : C s n < n * D := by nlinarith
    have hT := lemma_1_1 s n
    have hsurv := hS s hs.2.1
    rw [hD] at hT
    have hmul := Nat.mul_le_mul_left (3 ^ o s n + D) hsurv
    nlinarith [hmul]
  · intro h s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp
    · exact le_of_lt (lemma_1_2 s n (h s (Finset.mem_Icc.2 ⟨hs0, hs⟩)))

/-- Lemma 1.4, set form: under (Gap_{l,k}), {n ∈ W_l : σ(n) > k} = A_k. -/
theorem lemma_1_4_set {l k : ℕ} (hG : Gap l k) : (W l).filter (Survives k) = A l k := by
  ext n
  simp only [A, Finset.mem_filter]
  constructor
  · rintro ⟨hn, hs⟩
    exact ⟨hn, (lemma_1_4 hG hn le_rfl).1 hs⟩
  · rintro ⟨hn, hs⟩
    exact ⟨hn, (lemma_1_4 hG hn le_rfl).2 hs⟩

/-- The Gap lemma requested at M0: for l ≥ 18, 1 ≤ t ≤ 1538, a survivor to time t
has 3^{o_t} > 2^t. -/
theorem survivor_alive {l t n : ℕ} (hl : 18 ≤ l) (ht1 : 1 ≤ t) (ht : t ≤ 1538)
    (hn : n ∈ W l) (hs : ∀ s ≤ t, n ≤ T^[s] n) : 2 ^ t < 3 ^ o t n :=
  (lemma_1_4 (gap_mono gap_18_1538 hl le_rfl) hn ht).1 hs t
    (Finset.mem_Icc.2 ⟨ht1, le_rfl⟩)

end CollatzVerify.Stopping

#print axioms CollatzVerify.Stopping.one_lt_x_iff
#print axioms CollatzVerify.Stopping.lemma_1_1
#print axioms CollatzVerify.Stopping.lemma_1_2
#print axioms CollatzVerify.Stopping.lemma_1_2_subset
#print axioms CollatzVerify.Stopping.gap_18_1538
#print axioms CollatzVerify.Stopping.gap_mono
#print axioms CollatzVerify.Stopping.lemma_1_4
#print axioms CollatzVerify.Stopping.lemma_1_4_set
#print axioms CollatzVerify.Stopping.survivor_alive

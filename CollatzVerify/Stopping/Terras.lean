import CollatzVerify.Stopping.Survival
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Function

/-!
# The exact head (Terras): REDUCTION_LD_2026_11_24 §2

Lemma 2.1 (Terras shift), Prop 2.2 (parity-vector bijection), Cor 2.3(1).
-/

namespace CollatzVerify.Stopping
open Finset

/-- T(y + 2K) = T(y) + K (y even) or T(y) + 3K (y odd). -/
theorem T_add_two_mul (y K : ℕ) :
    T (y + 2 * K) = T y + (if y % 2 = 0 then K else 3 * K) := by
  unfold T
  split_ifs <;> omega

/-- Lemma 2.1, both parts at once, for every q. -/
theorem terras_aux (t n : ℕ) : ∀ q, (∀ j < t, e j (n + 2 ^ t * q) = e j n) ∧
    T^[t] (n + 2 ^ t * q) = T^[t] n + 3 ^ o t n * q := by
  induction t with
  | zero => intro q; simp [o]
  | succ t ih =>
    intro q
    have hm : n + 2 ^ (t + 1) * q = n + 2 ^ t * (2 * q) := by ring
    obtain ⟨hp, hT⟩ := ih (2 * q)
    have h2 : 3 ^ o t n * (2 * q) = 2 * (3 ^ o t n * q) := by ring
    rw [hm]
    have hpar : e t (n + 2 ^ t * (2 * q)) = e t n := by
      unfold e; rw [hT, h2]; omega
    refine ⟨fun j hj => ?_, ?_⟩
    · by_cases h : j < t
      · exact hp j h
      · have : j = t := by omega
        subst this; exact hpar
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hT, h2,
        T_add_two_mul, o_succ]
      unfold e
      split_ifs with h
      · rw [h, add_zero]
      · have h1 : T^[t] n % 2 = 1 := by omega
        rw [h1, pow_succ]; ring

/-- Lemma 2.1(i). -/
theorem terras_shift_parity (t n q : ℕ) : ∀ j < t, e j (n + 2 ^ t * q) = e j n :=
  (terras_aux t n q).1

/-- Lemma 2.1(ii). -/
theorem terras_shift (t n q : ℕ) : T^[t] (n + 2 ^ t * q) = T^[t] n + 3 ^ o t n * q :=
  (terras_aux t n q).2

/-- Affine form T^l(2^l q + r) = 3^{o_l(r)} q + T^l(r). -/
theorem terras_affine (l q r : ℕ) : T^[l] (2 ^ l * q + r) = 3 ^ o l r * q + T^[l] r := by
  rw [Nat.add_comm (2 ^ l * q) r, terras_shift, Nat.add_comm]

/-- The head parity vector (e_0, …, e_{l-1}) of n. -/
def headVec (l n : ℕ) : Fin l → Bool := fun i => decide (e i n = 1)

theorem headVec_add (l r q : ℕ) : headVec l (r + 2 ^ l * q) = headVec l r := by
  funext i
  simp only [headVec]
  rw [terras_shift_parity l r q i i.isLt]

theorem e_eq_of_headVec_eq {l a b : ℕ} (h : headVec l a = headVec l b) :
    ∀ j < l, e j a = e j b := by
  intro j hj
  have hh := congrFun h ⟨j, hj⟩
  simp only [headVec, decide_eq_decide] at hh
  have h1 := e_le_one j a
  have h2 := e_le_one j b
  by_cases ha : e j a = 1
  · have := hh.1 ha; omega
  · have := mt hh.2 ha; omega

/-- Adding P·b (P odd, b ∈ {0,1}) is detected by parity. -/
theorem par_aux (Y P b1 b2 : ℕ) (hP : P % 2 = 1) (h1 : b1 < 2) (h2 : b2 < 2)
    (h : (Y + P * b1) % 2 = (Y + P * b2) % 2) : b1 = b2 := by
  rcases (show b1 = 0 ∨ b1 = 1 by omega) with rfl | rfl <;>
  rcases (show b2 = 0 ∨ b2 = 1 by omega) with rfl | rfl <;>
  simp only [mul_zero, mul_one, add_zero] at h <;> omega

/-- Injectivity core of Prop 2.2 (induction on l). -/
theorem head_inj (l : ℕ) : ∀ r1 r2, r1 < 2 ^ l → r2 < 2 ^ l →
    (∀ j < l, e j r1 = e j r2) → r1 = r2 := by
  induction l with
  | zero => intro r1 r2 h1 h2 _; simp at h1 h2; omega
  | succ l ih =>
    intro r1 r2 h1 h2 he
    have hpos : 0 < 2 ^ l := by positivity
    rw [pow_succ] at h1 h2
    have hd1 : r1 % 2 ^ l + 2 ^ l * (r1 / 2 ^ l) = r1 := Nat.mod_add_div r1 (2 ^ l)
    have hd2 : r2 % 2 ^ l + 2 ^ l * (r2 / 2 ^ l) = r2 := Nat.mod_add_div r2 (2 ^ l)
    have hb1 : r1 / 2 ^ l < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
    have hb2 : r2 / 2 ^ l < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
    have ha : r1 % 2 ^ l = r2 % 2 ^ l := by
      apply ih _ _ (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)
      intro j hj
      rw [← terras_shift_parity l (r1 % 2 ^ l) (r1 / 2 ^ l) j hj,
        ← terras_shift_parity l (r2 % 2 ^ l) (r2 / 2 ^ l) j hj, hd1, hd2]
      exact he j (by omega)
    have hel := he l (by omega)
    rw [← hd1, ← hd2] at hel
    unfold e at hel
    rw [terras_shift, terras_shift, ha] at hel
    have hodd : 3 ^ o l (r2 % 2 ^ l) % 2 = 1 := by simp [Nat.pow_mod]
    have hb : r1 / 2 ^ l = r2 / 2 ^ l := par_aux _ _ _ _ hodd hb1 hb2 hel
    rw [← hd1, ← hd2, ha, hb]

/-- Prop 2.2: n mod 2^l ↦ (e_0, …, e_{l-1}) is a bijection Z/2^l → {0,1}^l. -/
theorem terras_bijective (l : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ l) => headVec l r.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun r1 r2 h => Fin.ext (head_inj l r1 r2 r1.isLt r2.isLt (e_eq_of_headVec_eq h)), ?_⟩
  simp

/-- Cor 2.3(1): n ↦ (e_0, …, e_{l-1}) is a bijection W_l → {0,1}^l. -/
theorem cor_2_3_1 (l : ℕ) : Set.BijOn (headVec l) (W l) Set.univ := by
  have hpos : 0 < 2 ^ l := by positivity
  have hW : ∀ n, n ∈ (W l : Set ℕ) ↔ 2 ^ l ≤ n ∧ n < 2 * 2 ^ l := by
    intro n
    rw [Finset.mem_coe, W, Finset.mem_Ico, pow_succ, Nat.mul_comm (2 ^ l) 2]
  have hsub : ∀ n, 2 ^ l ≤ n → headVec l n = headVec l (n - 2 ^ l) := by
    intro n hn
    have : n = (n - 2 ^ l) + 2 ^ l * 1 := by omega
    conv_lhs => rw [this]
    exact headVec_add l _ 1
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro n1 h1 n2 h2 h
    rw [hW] at h1 h2
    rw [hsub n1 h1.1, hsub n2 h2.1] at h
    have := head_inj l (n1 - 2 ^ l) (n2 - 2 ^ l) (by omega) (by omega)
      (e_eq_of_headVec_eq h)
    omega
  · intro v _
    obtain ⟨r, hr⟩ := (terras_bijective l).2 v
    refine ⟨r.val + 2 ^ l * 1, ?_, ?_⟩
    · rw [hW]; have := r.isLt; omega
    · rw [headVec_add]; exact hr

end CollatzVerify.Stopping

#print axioms CollatzVerify.Stopping.terras_shift_parity
#print axioms CollatzVerify.Stopping.terras_shift
#print axioms CollatzVerify.Stopping.terras_affine
#print axioms CollatzVerify.Stopping.terras_bijective
#print axioms CollatzVerify.Stopping.cor_2_3_1

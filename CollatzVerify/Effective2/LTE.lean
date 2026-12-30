import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Lifting the exponent at 2 and 3, and the order of 2 modulo 3^n

Sources: REAUDIT_R106_R108_2026_12_29.md §1 ("Lifting the exponent":
v₂(9^m − 1) = 3 + v₂(m), v₃((−2)^m − 1) = 1 + v₃(m)), and the standard consequence that
2 has order 2·3^(n−1) modulo 3^n with 2^(3^(n−1)) ≡ −1.

Valuations are Mathlib's `padicValNat` / `padicValInt` (value 0 at 0). All statements assume
m ≥ 1 resp. n ≥ 1, as in the source.
-/

namespace CollatzVerify.Effective2

/-- v₃(4^k − 1) = 1 + v₃(k) for k ≥ 1. -/
theorem v3_four_pow_sub_one {k : ℕ} (hk : k ≠ 0) :
    padicValNat 3 (4 ^ k - 1) = 1 + padicValNat 3 k := by
  have h := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1) (by decide) (by norm_num)
    (by norm_num) (by norm_num) hk
  rw [one_pow] at h
  rw [h]
  norm_num

/-- v₃(2^m + 1) = 1 + v₃(m) for m odd. -/
theorem v3_two_pow_add_one {m : ℕ} (hm : Odd m) :
    padicValNat 3 (2 ^ m + 1) = 1 + padicValNat 3 m := by
  have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by decide) (by norm_num)
    (by norm_num) hm
  rw [one_pow] at h
  rw [h]
  norm_num

/-- **LTE at 2.** v₂(9^m − 1) = 3 + v₂(m) for m ≥ 1. -/
theorem v2_nine_pow_sub_one {m : ℕ} (hm : m ≠ 0) :
    padicValNat 2 (9 ^ m - 1) = 3 + padicValNat 2 m := by
  have h := padicValNat.pow_two_sub_one (x := 3) (n := 2 * m) (by norm_num) (by norm_num)
    (by omega) (even_two_mul m)
  have h9 : (3 : ℕ) ^ (2 * m) = 9 ^ m := by rw [pow_mul]; norm_num
  rw [h9] at h
  have h2m : padicValNat 2 (2 * m) = 1 + padicValNat 2 m := by
    rw [padicValNat.mul (by norm_num) hm]
    simp
  have h4 : padicValNat 2 (3 + 1) = 2 := by
    have : (3 + 1 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, padicValNat.prime_pow]
  have h2 : padicValNat 2 (3 - 1) = 1 := by simp
  rw [h4, h2, h2m] at h
  omega

/-- **LTE at 3.** v₃((−2)^m − 1) = 1 + v₃(m) for m ≥ 1 (in ℤ). -/
theorem v3_neg_two_pow_sub_one {m : ℕ} (hm : m ≠ 0) :
    padicValInt 3 ((-2 : ℤ) ^ m - 1) = 1 + padicValNat 3 m := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
  · -- m = 2k: (−2)^m − 1 = 4^k − 1
    have hk0 : k ≠ 0 := by omega
    have hz : (-2 : ℤ) ^ m - 1 = ((4 ^ k - 1 : ℕ) : ℤ) := by
      have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.cast_sub h1, hk, ← two_mul, pow_mul]
      norm_num
    rw [hz, padicValInt.of_nat, v3_four_pow_sub_one hk0, hk, ← two_mul,
      padicValNat.mul (by norm_num) hk0]
    have : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
    omega
  · -- m odd: (−2)^m − 1 = −(2^m + 1)
    have hz : (-2 : ℤ) ^ m - 1 = -(((2 ^ m + 1 : ℕ) : ℤ)) := by
      rw [Odd.neg_pow hodd]
      push_cast
      ring
    rw [hz, padicValInt, Int.natAbs_neg, Int.natAbs_natCast, v3_two_pow_add_one hodd]

/-- For n ≥ 1: 3^n ∣ 2^k − 1 ⟺ 2·3^(n−1) ∣ k. -/
theorem three_pow_dvd_two_pow_sub_one_iff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    3 ^ n ∣ 2 ^ k - 1 ↔ 2 * 3 ^ (n - 1) ∣ k := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
  · rw [hm, ← two_mul, pow_mul, Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)]
    norm_num
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    have hne : 4 ^ m - 1 ≠ 0 := by
      have : 4 ≤ 4 ^ m := Nat.le_self_pow (by omega) 4
      omega
    rw [padicValNat_dvd_iff_le hne, v3_four_pow_sub_one hm0.ne',
      padicValNat_dvd_iff_le hm0.ne']
    omega
  · -- k odd: 2^k ≡ 2 (mod 3), so 3 ∤ 2^k − 1; and 2 ∤ k.
    have hmod : (2 ^ k - 1) % 3 = 1 := by
      obtain ⟨r, rfl⟩ := hodd
      have h4 : 4 ^ r % 3 = 1 := by
        rw [Nat.pow_mod]; norm_num
      have hpos : 1 ≤ 4 ^ r := Nat.one_le_pow _ _ (by norm_num)
      have : 2 ^ (2 * r + 1) = 2 * 4 ^ r := by rw [pow_succ, pow_mul]; norm_num; ring
      rw [this]
      omega
    constructor
    · intro h
      exfalso
      have h3 : 3 ∣ 2 ^ k - 1 := (dvd_pow_self 3 (by omega)).trans h
      omega
    · intro h
      exfalso
      have : 2 ∣ k := (dvd_mul_right 2 _).trans h
      rw [Nat.odd_iff] at hodd
      omega

/-- For n ≥ 1: (2 : ZMod 3^n)^k = 1 ⟺ 2·3^(n−1) ∣ k. -/
theorem two_pow_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (2 : ZMod (3 ^ n)) ^ k = 1 ↔ 2 * 3 ^ (n - 1) ∣ k := by
  rw [← three_pow_dvd_two_pow_sub_one_iff hn]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have : (2 : ZMod (3 ^ n)) ^ k = ((2 ^ k : ℕ) : ZMod (3 ^ n)) := by push_cast; rfl
  rw [this, show (1 : ZMod (3 ^ n)) = ((1 : ℕ) : ZMod (3 ^ n)) by simp,
    ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm, Nat.modEq_iff_dvd' h1]

/-- **Order of 2 modulo 3^n.** For n ≥ 1, orderOf (2 : ZMod (3^n)) = 2·3^(n−1). -/
theorem orderOf_two_zmod_three_pow {n : ℕ} (hn : 1 ≤ n) :
    orderOf (2 : ZMod (3 ^ n)) = 2 * 3 ^ (n - 1) := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((two_pow_eq_one_iff hn _).2 dvd_rfl)
  · exact (two_pow_eq_one_iff hn _).1 (pow_orderOf_eq_one _)

/-- For n ≥ 1, 2^(3^(n−1)) = −1 in ZMod (3^n). -/
theorem two_pow_three_pow_eq_neg_one {n : ℕ} (hn : 1 ≤ n) :
    (2 : ZMod (3 ^ n)) ^ (3 ^ (n - 1)) = -1 := by
  have hodd : Odd (3 ^ (n - 1)) := Odd.pow (by decide)
  have hv := v3_two_pow_add_one hodd
  rw [padicValNat.prime_pow] at hv
  have hdvd : 3 ^ n ∣ 2 ^ (3 ^ (n - 1)) + 1 := by
    rw [padicValNat_dvd_iff_le (by positivity)]
    omega
  have h0 : ((2 ^ (3 ^ (n - 1)) + 1 : ℕ) : ZMod (3 ^ n)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

end CollatzVerify.Effective2

#print axioms CollatzVerify.Effective2.v2_nine_pow_sub_one
#print axioms CollatzVerify.Effective2.v3_neg_two_pow_sub_one
#print axioms CollatzVerify.Effective2.orderOf_two_zmod_three_pow
#print axioms CollatzVerify.Effective2.two_pow_three_pow_eq_neg_one

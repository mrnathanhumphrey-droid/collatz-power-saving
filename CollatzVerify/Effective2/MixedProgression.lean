import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Mixed binary–ternary progression lemma (R109 Lemma 3)

Sources: R109 §5, Lemma 3 (capacity (23)); REAUDIT_FOUNDATIONS_2026_12_29.md §4 ("Lemma 3").

Statement. Let u₀ ≠ 0, a = v₂(u₀), t = v₃(u₀), b, d ≥ 0. On the progression j = j₀ + k·u₀,
for k in an integer interval with at most 3^((b−t)₊)·2^d elements, the pair
(j mod 3^b, ⌊j / 2^a⌋ mod 2^d) is injective.

Conventions (restatement for Lean).
* Everything is in ℤ. `x % m` is `Int.emod` (value in [0, m) for m > 0) and `x / 2^a` is
  `Int.ediv`; since 2^a > 0, `Int.ediv` by 2^a is the floor ⌊x / 2^a⌋ (also for negative x).
* `b - t` is natural subtraction, i.e. (b − t)₊.
* "k₁, k₂ in an integer interval of cardinality ≤ 3^((b−t)₊)·2^d" is stated as
  lo ≤ kᵢ < lo + 3^((b−t)₊)·2^d (every such interval lies inside one of these).
* The second statement of the paper's Lemma 3 (sums of products F·G over the progression) is not
  formalised here.
-/

namespace CollatzVerify.Effective2

/-- u ≠ 0 factors as p^(v_p u)·w with p ∤ w. -/
theorem exists_pow_padicValInt_mul (p : ℕ) [Fact p.Prime] {u : ℤ} (hu : u ≠ 0) :
    ∃ w : ℤ, u = (p : ℤ) ^ padicValInt p u * w ∧ ¬ (p : ℤ) ∣ w := by
  obtain ⟨w, hw⟩ := padicValInt_dvd (p := p) u
  refine ⟨w, hw, fun hdw => ?_⟩
  obtain ⟨c, hc⟩ := hdw
  have h : (p : ℤ) ^ (padicValInt p u + 1) ∣ u :=
    ⟨c, by rw [pow_succ, mul_assoc, ← hc]; exact hw⟩
  rcases (padicValInt_dvd_iff _ u).1 h with h0 | hle
  · exact hu h0
  · omega

/-- Floor division of the progression by 2^(v₂ u₀) is again a progression, with odd step. -/
theorem ediv_progression {u₀ : ℤ} (hu : u₀ ≠ 0) (j₀ : ℤ) :
    ∃ w : ℤ, ¬ (2 : ℤ) ∣ w ∧
      ∀ k : ℤ, (j₀ + k * u₀) / 2 ^ padicValInt 2 u₀ = j₀ / 2 ^ padicValInt 2 u₀ + k * w := by
  obtain ⟨w, hw, hnd⟩ := exists_pow_padicValInt_mul 2 hu
  simp only [Nat.cast_ofNat] at hw hnd
  refine ⟨w, hnd, fun k => ?_⟩
  generalize padicValInt 2 u₀ = a at hw ⊢
  subst hw
  have hpos : (2 : ℤ) ^ a ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show k * (2 ^ a * w) = (k * w) * 2 ^ a by ring, Int.add_mul_ediv_right _ _ hpos]

/-- Ternary half: equal j mod 3^b forces 3^((b−t)₊) ∣ k₁ − k₂. -/
theorem three_pow_dvd_of_emod_eq {u₀ j₀ k₁ k₂ : ℤ} (hu : u₀ ≠ 0) (b : ℕ)
    (h : (j₀ + k₁ * u₀) % 3 ^ b = (j₀ + k₂ * u₀) % 3 ^ b) :
    (3 : ℤ) ^ (b - padicValInt 3 u₀) ∣ k₁ - k₂ := by
  obtain ⟨w, hw, hnd⟩ := exists_pow_padicValInt_mul 3 hu
  simp only [Nat.cast_ofNat] at hw hnd
  have hm : (j₀ + k₂ * u₀) ≡ (j₀ + k₁ * u₀) [ZMOD 3 ^ b] := h.symm
  have hd := hm.dvd
  rw [show (j₀ + k₁ * u₀) - (j₀ + k₂ * u₀) = (k₁ - k₂) * u₀ by ring] at hd
  generalize padicValInt 3 u₀ = t at hw ⊢
  subst hw
  rcases le_or_gt b t with hbt | hbt
  · rw [Nat.sub_eq_zero_of_le hbt, pow_zero]; exact one_dvd _
  · have h3t : (3 : ℤ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsplit : (3 : ℤ) ^ b = 3 ^ (b - t) * 3 ^ t := by
      rw [← pow_add, Nat.sub_add_cancel hbt.le]
    rw [hsplit, show (k₁ - k₂) * (3 ^ t * w) = ((k₁ - k₂) * w) * 3 ^ t by ring,
      mul_dvd_mul_iff_right h3t] at hd
    exact ((Prime.coprime_iff_not_dvd Int.prime_three).2 hnd).pow_left.dvd_of_dvd_mul_right hd

/-- Binary half: equal ⌊j / 2^a⌋ mod 2^d forces 2^d ∣ k₁ − k₂. -/
theorem two_pow_dvd_of_ediv_emod_eq {u₀ j₀ k₁ k₂ : ℤ} (hu : u₀ ≠ 0) (d : ℕ)
    (h : ((j₀ + k₁ * u₀) / 2 ^ padicValInt 2 u₀) % 2 ^ d =
      ((j₀ + k₂ * u₀) / 2 ^ padicValInt 2 u₀) % 2 ^ d) :
    (2 : ℤ) ^ d ∣ k₁ - k₂ := by
  obtain ⟨w, hnd, hq⟩ := ediv_progression hu j₀
  rw [hq, hq] at h
  have hm : (j₀ / 2 ^ padicValInt 2 u₀ + k₂ * w) ≡ (j₀ / 2 ^ padicValInt 2 u₀ + k₁ * w)
      [ZMOD 2 ^ d] := h.symm
  have hd := hm.dvd
  rw [show (j₀ / 2 ^ padicValInt 2 u₀ + k₁ * w) - (j₀ / 2 ^ padicValInt 2 u₀ + k₂ * w)
      = (k₁ - k₂) * w by ring] at hd
  exact ((Prime.coprime_iff_not_dvd Int.prime_two).2 hnd).pow_left.dvd_of_dvd_mul_right hd

/-- **R109 Lemma 3 (mixed progressions).** For u₀ ≠ 0, a = v₂(u₀), t = v₃(u₀), and k₁, k₂ in
an integer interval [lo, lo + 3^((b−t)₊)·2^d), equal (j mod 3^b) and equal (⌊j/2^a⌋ mod 2^d)
on j = j₀ + k·u₀ force k₁ = k₂. -/
theorem mixed_progression_injective {u₀ j₀ : ℤ} (hu : u₀ ≠ 0) (b d : ℕ) {lo k₁ k₂ : ℤ}
    (h₁ : lo ≤ k₁) (h₁' : k₁ < lo + 3 ^ (b - padicValInt 3 u₀) * 2 ^ d)
    (h₂ : lo ≤ k₂) (h₂' : k₂ < lo + 3 ^ (b - padicValInt 3 u₀) * 2 ^ d)
    (hter : (j₀ + k₁ * u₀) % 3 ^ b = (j₀ + k₂ * u₀) % 3 ^ b)
    (hbin : ((j₀ + k₁ * u₀) / 2 ^ padicValInt 2 u₀) % 2 ^ d =
      ((j₀ + k₂ * u₀) / 2 ^ padicValInt 2 u₀) % 2 ^ d) :
    k₁ = k₂ := by
  have h3 := three_pow_dvd_of_emod_eq hu b hter
  have h2 := two_pow_dvd_of_ediv_emod_eq hu d hbin
  have hcop : IsCoprime ((3 : ℤ) ^ (b - padicValInt 3 u₀)) ((2 : ℤ) ^ d) :=
    IsCoprime.pow ⟨1, -1, by norm_num⟩
  have hprod := hcop.mul_dvd h3 h2
  have habs : |k₁ - k₂| < 3 ^ (b - padicValInt 3 u₀) * 2 ^ d := by
    rw [abs_lt]; constructor <;> linarith
  linarith [Int.eq_zero_of_abs_lt_dvd hprod habs]

/-- **The capacity is exact.** Indices k and k + 3^((b−t)₊)·2^d always give the same pair, so no
interval with one more element is injective. -/
theorem mixed_progression_capacity_exact {u₀ : ℤ} (hu : u₀ ≠ 0) (j₀ : ℤ) (b d : ℕ) (k : ℤ) :
    (j₀ + (k + 3 ^ (b - padicValInt 3 u₀) * 2 ^ d) * u₀) % 3 ^ b = (j₀ + k * u₀) % 3 ^ b ∧
    ((j₀ + (k + 3 ^ (b - padicValInt 3 u₀) * 2 ^ d) * u₀) / 2 ^ padicValInt 2 u₀) % 2 ^ d =
      ((j₀ + k * u₀) / 2 ^ padicValInt 2 u₀) % 2 ^ d := by
  constructor
  · obtain ⟨w, hw, -⟩ := exists_pow_padicValInt_mul 3 hu
    simp only [Nat.cast_ofNat] at hw
    have hdvd : (3 : ℤ) ^ b ∣ 3 ^ (b - padicValInt 3 u₀) * 2 ^ d * u₀ := by
      have h1 : (3 : ℤ) ^ b ∣ 3 ^ (b - padicValInt 3 u₀) * 3 ^ padicValInt 3 u₀ := by
        rw [← pow_add]; exact pow_dvd_pow _ (by omega)
      refine h1.trans ⟨2 ^ d * w, ?_⟩
      linear_combination (3 ^ (b - padicValInt 3 u₀) * 2 ^ d) * hw
    obtain ⟨m, hm⟩ := hdvd
    rw [show j₀ + (k + 3 ^ (b - padicValInt 3 u₀) * 2 ^ d) * u₀ = (j₀ + k * u₀) + m * 3 ^ b by
      linear_combination hm, Int.add_mul_emod_self_right]
  · obtain ⟨w, -, hq⟩ := ediv_progression hu j₀
    rw [hq, hq, show j₀ / 2 ^ padicValInt 2 u₀ + (k + 3 ^ (b - padicValInt 3 u₀) * 2 ^ d) * w
      = (j₀ / 2 ^ padicValInt 2 u₀ + k * w) + (3 ^ (b - padicValInt 3 u₀) * w) * 2 ^ d by ring,
      Int.add_mul_emod_self_right]

end CollatzVerify.Effective2

#print axioms CollatzVerify.Effective2.mixed_progression_injective
#print axioms CollatzVerify.Effective2.mixed_progression_capacity_exact

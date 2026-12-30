import CollatzVerify.Effective2.MixedProgression

/-!
# Exact cluster coordinates: the smallest step (R109 §6, (25)–(26))

Sources: R109 §6 ("Indeed, writing (3^{s_j}v, u) = t(Y, e), primitivity makes t integral.
Integrality of v and the congruence impose exactly the two divisibilities on t in (25)", and
(26)); REAUDIT_FOUNDATIONS_2026_12_29.md §4 ("§6. (25) … (26): e is prime to 6").

Setting. A box vector on the line of the primitive direction (Y : e) is (3^s v, u) = t·(Y, e) with
t ∈ ℤ. Then v is integral ⟺ 3^s ∣ t·Y, and the congruence 3^s v ≡ u (mod 2^M) reads
t·Y ≡ t·e, i.e. 2^M ∣ t·(Y − e). Here M plays the role of K − i and s of s_j.
B = v₂(Y − e), C = v₃(Y); natural subtraction gives (·)₊.

What the hypotheses are used for (checked in the proofs below).
* `cluster_step_iff` (the divisibility equivalence) uses only Y ≠ 0 and Y ≠ e, which follow from
  B ≥ 1 and C ≥ 1 (Mathlib's valuation of 0 is 0). It does not use gcd(Y, e) = 1 or e > 0.
* Primitivity gcd(Y, e) = 1 is what gives 2 ∤ e and 3 ∤ e (`cluster_e_coprime_six`), and hence
  the valuations (26) of the step u_I = e·t₀ (`cluster_step_valuations`). Without it (26) fails:
  see `cluster_step_valuation_needs_primitivity` (Y = 6, e = 2).
* In the paper primitivity is also what makes t integral in the first place; here t ∈ ℤ is
  taken as given.
-/

namespace CollatzVerify.Effective2

/-- p^s ∣ t·x ⟺ p^((s − v_p x)₊) ∣ t, for x ≠ 0. -/
theorem prime_pow_dvd_mul_iff (p : ℕ) [Fact p.Prime] {x : ℤ} (hx : x ≠ 0) (s : ℕ) (t : ℤ) :
    (p : ℤ) ^ s ∣ t * x ↔ (p : ℤ) ^ (s - padicValInt p x) ∣ t := by
  rw [padicValInt_dvd_iff, padicValInt_dvd_iff]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [padicValInt.mul ht hx]
    simp only [mul_eq_zero, ht, hx, or_false, false_or]
    omega

/-- v₂ and v₃ of 2^α·3^β. -/
theorem padicValInt_two_pow_mul_three_pow (α β : ℕ) :
    padicValInt 2 ((2 : ℤ) ^ α * 3 ^ β) = α ∧ padicValInt 3 ((2 : ℤ) ^ α * 3 ^ β) = β := by
  have hc : (2 : ℤ) ^ α * 3 ^ β = ((2 ^ α * 3 ^ β : ℕ) : ℤ) := by push_cast; ring
  have h2 : (2 : ℕ) ^ α ≠ 0 := by positivity
  have h3 : (3 : ℕ) ^ β ≠ 0 := by positivity
  rw [hc, padicValInt.of_nat, padicValInt.of_nat, padicValNat.mul h2 h3, padicValNat.mul h2 h3,
    padicValNat.prime_pow, padicValNat.prime_pow, padicValNat.pow _ (by norm_num),
    padicValNat.pow _ (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3),
    padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2)]
  simp

/-- **(25), divisibility form.** If B = v₂(Y − e) ≥ 1 and C = v₃(Y) ≥ 1, then for every t ∈ ℤ:
(3^s ∣ t·Y and 2^M ∣ t·(Y − e)) ⟺ 2^((M−B)₊)·3^((s−C)₊) ∣ t. -/
theorem cluster_step_iff {Y e : ℤ} (hB : 1 ≤ padicValInt 2 (Y - e)) (hC : 1 ≤ padicValInt 3 Y)
    (M s : ℕ) (t : ℤ) :
    ((3 : ℤ) ^ s ∣ t * Y ∧ (2 : ℤ) ^ M ∣ t * (Y - e)) ↔
      (2 : ℤ) ^ (M - padicValInt 2 (Y - e)) * 3 ^ (s - padicValInt 3 Y) ∣ t := by
  have hY : Y ≠ 0 := by rintro rfl; simp at hC
  have hYe : Y - e ≠ 0 := by intro h; rw [h] at hB; simp at hB
  have h3 := prime_pow_dvd_mul_iff 3 hY s t
  have h2 := prime_pow_dvd_mul_iff 2 hYe M t
  simp only [Nat.cast_ofNat] at h3 h2
  rw [h3, h2]
  have hcop : IsCoprime ((2 : ℤ) ^ (M - padicValInt 2 (Y - e))) ((3 : ℤ) ^ (s - padicValInt 3 Y)) :=
    IsCoprime.pow ⟨-1, 1, by norm_num⟩
  constructor
  · rintro ⟨h3t, h2t⟩
    exact hcop.mul_dvd h2t h3t
  · intro h
    exact ⟨(dvd_mul_left _ _).trans h, (dvd_mul_right _ _).trans h⟩

/-- The smallest positive admissible multiplier is t₀ = 2^((M−B)₊)·3^((s−C)₊). -/
theorem cluster_step_min {Y e : ℤ} (hB : 1 ≤ padicValInt 2 (Y - e)) (hC : 1 ≤ padicValInt 3 Y)
    (M s : ℕ) :
    let t₀ : ℤ := 2 ^ (M - padicValInt 2 (Y - e)) * 3 ^ (s - padicValInt 3 Y)
    0 < t₀ ∧ ((3 : ℤ) ^ s ∣ t₀ * Y ∧ (2 : ℤ) ^ M ∣ t₀ * (Y - e)) ∧
      ∀ t : ℤ, 0 < t → ((3 : ℤ) ^ s ∣ t * Y ∧ (2 : ℤ) ^ M ∣ t * (Y - e)) → t₀ ≤ t := by
  intro t₀
  refine ⟨by positivity, (cluster_step_iff hB hC M s t₀).2 dvd_rfl, fun t ht h => ?_⟩
  exact Int.le_of_dvd ht ((cluster_step_iff hB hC M s t).1 h)

/-- **Primitivity ⇒ e is prime to 6** (2 ∤ e and 3 ∤ e), when B ≥ 1 and C ≥ 1. -/
theorem cluster_e_coprime_six {Y e : ℤ} (hg : Int.gcd Y e = 1)
    (hB : 1 ≤ padicValInt 2 (Y - e)) (hC : 1 ≤ padicValInt 3 Y) :
    ¬ (2 : ℤ) ∣ e ∧ ¬ (3 : ℤ) ∣ e := by
  have h2 : ((2 : ℕ) : ℤ) ∣ Y - e := by
    have := (padicValInt_dvd_iff (p := 2) 1 (Y - e)).2 (Or.inr hB); simpa using this
  have h3 : ((3 : ℕ) : ℤ) ∣ Y := by
    have := (padicValInt_dvd_iff (p := 3) 1 Y).2 (Or.inr hC); simpa using this
  constructor
  · intro he
    have hY : ((2 : ℕ) : ℤ) ∣ Y := by
      have := dvd_add h2 (show ((2 : ℕ) : ℤ) ∣ e by simpa using he); simpa using this
    have := Int.dvd_gcd hY (show ((2 : ℕ) : ℤ) ∣ e by simpa using he)
    rw [hg] at this; norm_num at this
  · intro he
    have := Int.dvd_gcd h3 (show ((3 : ℕ) : ℤ) ∣ e by simpa using he)
    rw [hg] at this; norm_num at this

/-- **(26).** Under primitivity, with t₀ = 2^((M−B)₊)·3^((s−C)₊) and u_I = e·t₀:
v₂(u_I) = (M − B)₊ and v₃(u_I) = (s − C)₊. -/
theorem cluster_step_valuations {Y e : ℤ} (hg : Int.gcd Y e = 1)
    (hB : 1 ≤ padicValInt 2 (Y - e)) (hC : 1 ≤ padicValInt 3 Y) (M s : ℕ) :
    padicValInt 2 (e * (2 ^ (M - padicValInt 2 (Y - e)) * 3 ^ (s - padicValInt 3 Y))) =
        M - padicValInt 2 (Y - e) ∧
      padicValInt 3 (e * (2 ^ (M - padicValInt 2 (Y - e)) * 3 ^ (s - padicValInt 3 Y))) =
        s - padicValInt 3 Y := by
  obtain ⟨h2e, h3e⟩ := cluster_e_coprime_six hg hB hC
  have he0 : e ≠ 0 := by rintro rfl; exact h2e (dvd_zero _)
  have ht0 : (2 : ℤ) ^ (M - padicValInt 2 (Y - e)) * 3 ^ (s - padicValInt 3 Y) ≠ 0 := by
    positivity
  obtain ⟨hv2, hv3⟩ := padicValInt_two_pow_mul_three_pow (M - padicValInt 2 (Y - e))
    (s - padicValInt 3 Y)
  have hz2 : padicValInt 2 e = 0 := padicValInt.eq_zero_of_not_dvd (by simpa using h2e)
  have hz3 : padicValInt 3 e = 0 := padicValInt.eq_zero_of_not_dvd (by simpa using h3e)
  rw [padicValInt.mul he0 ht0, padicValInt.mul he0 ht0, hv2, hv3, hz2, hz3]
  simp

/-- Primitivity is needed for (26): Y = 6, e = 2 (gcd 2), M = 3, s = 1 give B = 2, C = 1,
t₀ = 2, and v₂(e·t₀) = 2 ≠ 1 = (M − B)₊. -/
theorem cluster_step_valuation_needs_primitivity :
    padicValInt 2 ((2 : ℤ) * (2 ^ (3 - padicValInt 2 ((6 : ℤ) - 2)) *
        3 ^ (1 - padicValInt 3 (6 : ℤ)))) ≠ 3 - padicValInt 2 ((6 : ℤ) - 2) := by
  have hB : padicValInt 2 ((6 : ℤ) - 2) = 2 := by
    rw [show (6 : ℤ) - 2 = 2 ^ 2 * 3 ^ 0 by norm_num]
    exact (padicValInt_two_pow_mul_three_pow 2 0).1
  have hC : padicValInt 3 (6 : ℤ) = 1 := by
    rw [show (6 : ℤ) = 2 ^ 1 * 3 ^ 1 by norm_num]
    exact (padicValInt_two_pow_mul_three_pow 1 1).2
  rw [hB, hC, show (2 : ℤ) * (2 ^ (3 - 2) * 3 ^ (1 - 1)) = 2 ^ 2 * 3 ^ 0 by norm_num,
    (padicValInt_two_pow_mul_three_pow 2 0).1]
  norm_num

end CollatzVerify.Effective2

#print axioms CollatzVerify.Effective2.cluster_step_iff
#print axioms CollatzVerify.Effective2.cluster_step_min
#print axioms CollatzVerify.Effective2.cluster_e_coprime_six
#print axioms CollatzVerify.Effective2.cluster_step_valuations
#print axioms CollatzVerify.Effective2.cluster_step_valuation_needs_primitivity

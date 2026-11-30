import CollatzVerify.Effective.Defs

/-!
# (L2) Lattice facts

`Λ = span(V0, V1) ⊆ Γ'(q, B)`; determinant of combinations; primitive division keeps
membership at precision `p^(h - e)`, `e = v_p(g)`, and keeps `F(u) < p^(h-e)`
(external review, round 1, §1; REDTEAM_C5 §1(b)).
-/

set_option linter.unusedSimpArgs false

namespace CollatzVerify.Effective

/-- `Γ'(q, B)` is closed under integer combinations: every vector of `Λ = span(V0, V1)`
satisfies the congruence. -/
theorem inGamma_comb {q B : ℤ} {V0 V1 : ℤ × ℤ} (h0 : InGamma q B V0) (h1 : InGamma q B V1)
    (c0 c1 : ℤ) : InGamma q B (c0 • V0 + c1 • V1) := by
  unfold InGamma at *
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  refine ⟨c0 * a + c1 * b, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination c0 * ha + c1 * hb

/-- Determinant of a combination against the basis (Theorem C(i) / JB(ii) algebra):
`det(V0, c1•V1 − c0•V0) = c1 · det(V0, V1)`. -/
theorem det_comb_left (V0 V1 : ℤ × ℤ) (c0 c1 : ℤ) :
    det V0 (c1 • V1 - c0 • V0) = c1 * det V0 V1 := by
  simp only [det, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_add, Prod.snd_add]
  ring

/-- `det(V1, c1•V1 − c0•V0) = c0 · det(V0, V1)`. -/
theorem det_comb_right (V0 V1 : ℤ × ℤ) (c0 c1 : ℤ) :
    det V1 (c1 • V1 - c0 • V0) = c0 * det V0 V1 := by
  simp only [det, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_add, Prod.snd_add]
  ring

/-- Determinant of two combinations: `det(aV0 + bV1, cV0 + dV1) = (ad − bc)·det(V0,V1)`. -/
theorem det_comb_comb (V0 V1 : ℤ × ℤ) (a b c d : ℤ) :
    det (a • V0 + b • V1) (c • V0 + d • V1) = (a * d - b * c) * det V0 V1 := by
  simp only [det, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_add, Prod.snd_add]
  ring

/-- Lower precision: `Γ'(q) ⊆ Γ'(q')` for `q' ∣ q`. -/
theorem inGamma_of_dvd {q q' B : ℤ} {v : ℤ × ℤ} (hq : q' ∣ q) (hv : InGamma q B v) :
    InGamma q' B v := by
  exact dvd_trans hq hv

/-- **Primitive division preserves membership.** If `g • u ∈ Γ'(p^h, B)`, `g = p^e · g'` with
`p ∤ g'` (so `e = v_p(g)`) and `e ≤ h`, then `u ∈ Γ'(p^(h-e), B)`. -/
theorem inGamma_div {p : ℕ} (hp : p.Prime) {h e : ℕ} {B g g' : ℤ} {u : ℤ × ℤ}
    (hg : g = (p : ℤ) ^ e * g') (hg' : ¬ (p : ℤ) ∣ g') (he : e ≤ h)
    (hv : InGamma ((p : ℤ) ^ h) B (g • u)) : InGamma ((p : ℤ) ^ (h - e)) B u := by
  unfold InGamma at *
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hv
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime ((p : ℤ) ^ (h - e)) g' :=
    ((Irreducible.coprime_iff_not_dvd hp'.irreducible).mpr hg').pow_left
  have hpe : ((p : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hsplit : (p : ℤ) ^ h = (p : ℤ) ^ e * (p : ℤ) ^ (h - e) := by
    rw [← pow_add, Nat.add_sub_cancel' he]
  have h2 : (p : ℤ) ^ e * (p : ℤ) ^ (h - e) ∣ (p : ℤ) ^ e * ((u.1 + B * u.2) * g') := by
    rw [← hsplit]
    have : g * u.1 + B * (g * u.2) = (p : ℤ) ^ e * ((u.1 + B * u.2) * g') := by rw [hg]; ring
    rw [← this]; exact hv
  have h3 := (mul_dvd_mul_iff_left hpe).mp h2
  exact hcop.dvd_of_dvd_mul_right h3

/-- `F(g • u) = |g| · F(u)`. -/
theorem Fw_smul (Z R : ℝ) (g : ℤ) (u : ℤ × ℤ) : Fw Z R (g • u) = |(g : ℝ)| * Fw Z R u := by
  simp only [Fw, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_mul, abs_mul]
  ring

/-- **Primitive division keeps the size margin.** `F(g•u) < p^h`, `g = p^e g'`, `g' ≠ 0`,
`e ≤ h` ⇒ `F(u) < p^(h-e)`; more precisely `F(u)/p^(h-e) ≤ F(g•u)/p^h`. -/
theorem Fw_div_lt {p : ℕ} (hp : p.Prime) {h e : ℕ} {Z R : ℝ} {g g' : ℤ} {u : ℤ × ℤ}
    (hg : g = (p : ℤ) ^ e * g') (hg' : g' ≠ 0) (he : e ≤ h)
    (hF : Fw Z R (g • u) < (p : ℝ) ^ h) : Fw Z R u < (p : ℝ) ^ (h - e) := by
  rw [Fw_smul] at hF
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpos : (0 : ℝ) < (p : ℝ) ^ (h - e) := pow_pos hp0 _
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 _
  rcases le_or_gt (Fw Z R u) 0 with h0 | h0
  · linarith
  · have hg1 : (p : ℝ) ^ e ≤ |(g : ℝ)| := by
      rw [hg]; push_cast
      rw [abs_mul, abs_of_pos hpe]
      have : (1 : ℝ) ≤ |(g' : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hg'
      nlinarith
    have hsplit : (p : ℝ) ^ h = (p : ℝ) ^ e * (p : ℝ) ^ (h - e) := by
      rw [← pow_add, Nat.add_sub_cancel' he]
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon hpe.le, mul_le_mul_of_nonneg_right hg1 h0.le]

end CollatzVerify.Effective

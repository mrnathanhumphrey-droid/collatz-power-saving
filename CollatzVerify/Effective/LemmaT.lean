import CollatzVerify.Effective.Defs

/-!
# (L1) Lemma T and the side-condition corollary

REDTEAM_C5_2026_11_29.md §2.3 / §4 (Lemma T: HOLDS); external review, round 1, §1, §5 (side condition
`|u_P| > R` OR `|u_Q| > Z`); Theorem JB (i).
-/

namespace CollatzVerify.Effective

/-- Two vectors of `Γ'(q, B)` have determinant divisible by `q`. -/
theorem det_dvd_of_inGamma {q B : ℤ} {x y : ℤ × ℤ}
    (hx : InGamma q B x) (hy : InGamma q B y) : q ∣ det x y := by
  unfold InGamma at hx hy
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a * y.2 - x.2 * b, by unfold det; linear_combination y.2 * ha - x.2 * hb⟩

/-- Lemma T, arithmetic core: `q ∣ det(y,u)` and `|det(y,u)| < q` force `det(y,u) = 0`. -/
theorem lemmaT_core {q : ℤ} {y u : ℤ × ℤ}
    (hdvd : q ∣ det y u) (hlt : |det y u| < q) : det y u = 0 := by
  exact Int.eq_zero_of_abs_lt_dvd hdvd hlt

/-- The determinant of a box vector against `u` is bounded by the weighted size of `u`. -/
theorem abs_det_le_Fw {Z R : ℝ} {y : ℤ × ℤ} (u : ℤ × ℤ) (hy : InBox Z R y) :
    |(det y u : ℝ)| ≤ Fw Z R u := by
  obtain ⟨h1, h2⟩ := hy
  unfold det Fw
  push_cast
  calc |(y.1 : ℝ) * u.2 - y.2 * u.1| ≤ |(y.1 : ℝ) * u.2| + |(y.2 : ℝ) * u.1| := abs_sub _ _
    _ = |(y.1 : ℝ)| * |(u.2 : ℝ)| + |(y.2 : ℝ)| * |(u.1 : ℝ)| := by rw [abs_mul, abs_mul]
    _ ≤ R * |(u.2 : ℝ)| + Z * |(u.1 : ℝ)| := by gcongr
    _ = Z * |(u.1 : ℝ)| + R * |(u.2 : ℝ)| := by ring

/-- **Lemma T.** If `y ∈ Γ'(q,B)` lies in the box, `u ∈ Γ'(q,B)` and `F(u) < q`, then
`det(y, u) = 0`. -/
theorem lemmaT {q B : ℤ} {Z R : ℝ} {y u : ℤ × ℤ}
    (hy : InGamma q B y) (hbox : InBox Z R y) (hu : InGamma q B u)
    (hF : Fw Z R u < q) : det y u = 0 := by
  have hd := det_dvd_of_inGamma hy hu
  apply lemmaT_core hd
  have h1 := abs_det_le_Fw u hbox
  have h3 : ((|det y u| : ℤ) : ℝ) < (q : ℝ) := by rw [Int.cast_abs]; linarith
  exact_mod_cast h3

/-- Lemma T at a lower precision: `u ∈ Γ'(q', B)` with `q' ∣ q`, `F(u) < q'`. -/
theorem lemmaT_of_dvd {q q' B : ℤ} {Z R : ℝ} {y u : ℤ × ℤ} (hq' : q' ∣ q)
    (hy : InGamma q B y) (hbox : InBox Z R y) (hu : InGamma q' B u)
    (hF : Fw Z R u < q') : det y u = 0 := by
  exact lemmaT (dvd_trans hq' hy) hbox hu hF

/-- `det(y, u) = 0` with `u` primitive ⇒ `y` is an integer multiple of `u`. -/
theorem eq_smul_of_det_eq_zero {y u : ℤ × ℤ} (hu : Primitive u) (h : det y u = 0) :
    ∃ c : ℤ, y = c • u := by
  obtain ⟨a, b, hab⟩ := hu
  unfold det at h
  refine ⟨a * y.1 + b * y.2, Prod.ext ?_ ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination (-y.1) * hab + b * h
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination (-y.2) * hab - a * h

/-- **Lemma T, parallel form.** Under Lemma T's hypotheses with `u` primitive, every box vector
of `Γ'(q,B)` is an integer multiple of `u`. -/
theorem lemmaT_parallel {q B : ℤ} {Z R : ℝ} {y u : ℤ × ℤ}
    (hy : InGamma q B y) (hbox : InBox Z R y) (hu : InGamma q B u) (hprim : Primitive u)
    (hF : Fw Z R u < q) : ∃ c : ℤ, y = c • u := by
  exact eq_smul_of_det_eq_zero hprim (lemmaT hy hbox hu hF)

/-- **Side-condition corollary.** `u ∈ Γ'(q,B)` primitive with `F(u) < q` and
(`|u_P| > R` or `|u_Q| > Z`) ⇒ the row has no event. -/
theorem no_event_of_side {q B : ℤ} {Z R : ℝ} {u : ℤ × ℤ}
    (hu : InGamma q B u) (hprim : Primitive u) (hF : Fw Z R u < q)
    (hside : R < |(u.1 : ℝ)| ∨ Z < |(u.2 : ℝ)|) :
    ∀ y, ¬ IsEvent q B Z R y := by
  intro y ⟨hy0, hyG, hbox⟩
  obtain ⟨c, rfl⟩ := lemmaT_parallel hyG hbox hu hprim hF
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy0 (by simp)
  have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc
  obtain ⟨h1, h2⟩ := hbox
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_mul, abs_mul] at h1 h2
  rcases hside with h | h
  · nlinarith [abs_nonneg (u.1 : ℝ)]
  · nlinarith [abs_nonneg (u.2 : ℝ)]

/-- **Certificate ⇔ direction.** Under Lemma T's hypotheses with `u` primitive, a primitive
event equals `±u`; so the row has an event iff `u` (or `-u`) is itself an event. -/
theorem primitive_event_eq_pm {q B : ℤ} {Z R : ℝ} {y u : ℤ × ℤ}
    (hu : InGamma q B u) (hprim : Primitive u) (hF : Fw Z R u < q)
    (hy : IsEvent q B Z R y) (hyprim : Primitive y) : y = u ∨ y = -u := by
  obtain ⟨hy0, hyG, hbox⟩ := hy
  obtain ⟨c, rfl⟩ := lemmaT_parallel hyG hbox hu hprim hF
  obtain ⟨a, b, hab⟩ := hyprim
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hab
  have h1 : c * (a * u.1 + b * u.2) = 1 := by linear_combination hab
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl
  · left; simp
  · right; simp

end CollatzVerify.Effective

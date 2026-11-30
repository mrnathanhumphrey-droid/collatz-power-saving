import CollatzVerify.Effective.LemmaT

/-!
# (L6) U2 exact test, two-vector edge exclusion, h-lemmas

external review, round 2, §2 (band-edge vector short; adjacent-vector exclusion), §3 (h, H_i, μ_i),
§4 (exact single-candidate test); verification of round 2_2026_11_30.md (all HOLDS);
L2_THEOREM_U_S1_2026_11_30.md §3.1 (U2-red).
-/

namespace CollatzVerify.Effective

/-- **Two-vector exclusion.** Two independent vectors of `Γ'(q,B)` both with `F < q` ⇒ no event. -/
theorem two_vector_no_event {q B : ℤ} {Z R : ℝ} {v w : ℤ × ℤ}
    (hv : InGamma q B v) (hw : InGamma q B w) (hvw : det v w ≠ 0)
    (hFv : Fw Z R v < q) (hFw : Fw Z R w < q) : ∀ y, ¬ IsEvent q B Z R y := by
  intro y ⟨hy0, hyG, hbox⟩
  have d1 := lemmaT hyG hbox hv hFv
  have d2 := lemmaT hyG hbox hw hFw
  apply hy0
  have c1 : det v w * y.1 = det y w * v.1 - det y v * w.1 := by unfold det; ring
  have c2 : det v w * y.2 = det y w * v.2 - det y v * w.2 := by unfold det; ring
  rw [d1, d2] at c1 c2
  have e1 : det v w * y.1 = 0 := by rw [c1]; ring
  have e2 : det v w * y.2 = 0 := by rw [c2]; ring
  exact Prod.ext ((mul_eq_zero.mp e1).resolve_left hvw) ((mul_eq_zero.mp e2).resolve_left hvw)

/-- **Adjacent-vector size inequality** (external review r2 (1)): for `0 ≤ ε < 1` and
`1 < y < (3 + √(5 − 4ε))/2`, `(y + (1+ε)/y)/3 < 1`. In particular this holds on `1 < y ≤ 2`. -/
theorem adjacent_bound {y ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hy1 : 1 < y)
    (hy2 : y < (3 + Real.sqrt (5 - 4 * ε)) / 2) : (y + (1 + ε) / y) / 3 < 1 := by
  have hs0 := Real.sqrt_nonneg (5 - 4 * ε)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 - 4 * ε by linarith)
  have hs1 : 1 < Real.sqrt (5 - 4 * ε) := by nlinarith
  have hy0 : 0 < y := by linarith
  have key : y ^ 2 - 3 * y + 1 + ε < 0 := by nlinarith
  have : (1 + ε) / y < 3 - y := by rw [div_lt_iff₀ hy0]; nlinarith
  linarith

theorem adjacent_bound_two {y ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hy1 : 1 < y) (hy2 : y ≤ 2) :
    (y + (1 + ε) / y) / 3 < 1 := by
  have hy0 : 0 < y := by linarith
  have key : y ^ 2 - 3 * y + 1 + ε < 0 := by nlinarith
  have : (1 + ε) / y < 3 - y := by rw [div_lt_iff₀ hy0]; nlinarith
  linarith

/-- **Band-edge vector is short** (external review r2 §2): with `1 ≤ X < L`, `ε ≥ 0`,
`|η| ≤ ε·X²/L`: `(X/L + |1+η|/X)/3 < (2+ε)/3`. -/
theorem band_edge_short {X L ε η : ℝ} (hX : 1 ≤ X) (hXL : X < L) (hε : 0 ≤ ε)
    (hη : |η| ≤ ε * X ^ 2 / L) : (X / L + |1 + η| / X) / 3 < (2 + ε) / 3 := by
  have hL : 0 < L := by linarith
  have hX0 : 0 < X := by linarith
  have h1 : X / L < 1 := (div_lt_one hL).mpr hXL
  have h2 : |1 + η| ≤ 1 + ε * X ^ 2 / L := by
    have := abs_add_le (1 : ℝ) η
    rw [abs_one] at this
    linarith
  have h4 : ε * X ^ 2 / L ≤ ε * X := by
    rw [div_le_iff₀ hL]
    nlinarith [mul_nonneg (mul_nonneg hε hX0.le) (sub_nonneg.mpr hXL.le)]
  have h3 : |1 + η| / X ≤ 1 + ε := by
    rw [div_le_iff₀ hX0]
    nlinarith [mul_nonneg hε hX0.le]
  linarith

/-! ### h-lemmas: event-lattice coordinates `T_j = (P_j + B Q_j)/q` -/

/-- `det(V0, V1) = q · det C`, `C = [[T0, T1], [Q0, Q1]]` (so `|det C| = I`). -/
theorem det_eq_q_mul_detC {q B T0 T1 : ℤ} {V0 V1 : ℤ × ℤ}
    (hT0 : q * T0 = V0.1 + B * V0.2) (hT1 : q * T1 = V1.1 + B * V1.2) :
    det V0 V1 = q * (T0 * V1.2 - T1 * V0.2) := by
  unfold det
  linear_combination (-V1.2) * hT0 + V0.2 * hT1

/-- `h² ∣ det C` for any common divisor `h` of the four entries of `C`. -/
theorem sq_dvd_detC {h T0 T1 Q0 Q1 : ℤ} (h0 : h ∣ T0) (h1 : h ∣ T1) (h2 : h ∣ Q0)
    (h3 : h ∣ Q1) : h ^ 2 ∣ T0 * Q1 - T1 * Q0 := by
  obtain ⟨a, rfl⟩ := h0
  obtain ⟨b, rfl⟩ := h1
  obtain ⟨c, rfl⟩ := h2
  obtain ⟨d, rfl⟩ := h3
  exact ⟨a * d - b * c, by ring⟩

/-- **`h·H_i ∣ I`** (so `H_i ∣ I/h` and `μ_i = I/(h H_i) ∈ ℤ`): for a coprime coefficient pair
`(p, t)`, `H = gcd(t T1 − p T0, t Q1 − p Q0)`. -/
theorem h_mul_H_dvd_detC {h T0 T1 Q0 Q1 p t : ℤ} (h0 : h ∣ T0) (h1 : h ∣ T1) (h2 : h ∣ Q0)
    (h3 : h ∣ Q1) (hpt : IsCoprime p t) :
    h * (Int.gcd (t * T1 - p * T0) (t * Q1 - p * Q0) : ℤ) ∣ T0 * Q1 - T1 * Q0 := by
  obtain ⟨a0, rfl⟩ := h0
  obtain ⟨a1, rfl⟩ := h1
  obtain ⟨b0, rfl⟩ := h2
  obtain ⟨b1, rfl⟩ := h3
  have ex : t * (h * a1) - p * (h * a0) = h * (t * a1 - p * a0) := by ring
  have ey : t * (h * b1) - p * (h * b0) = h * (t * b1 - p * b0) := by ring
  rw [ex, ey, Int.gcd_mul_left]
  push_cast
  have dx : (Int.gcd (t * a1 - p * a0) (t * b1 - p * b0) : ℤ) ∣ t * a1 - p * a0 :=
    Int.gcd_dvd_left _ _
  have dy : (Int.gcd (t * a1 - p * a0) (t * b1 - p * b0) : ℤ) ∣ t * b1 - p * b0 :=
    Int.gcd_dvd_right _ _
  generalize (Int.gcd (t * a1 - p * a0) (t * b1 - p * b0) : ℤ) = d at dx dy ⊢
  have dp : d ∣ p * (a0 * b1 - a1 * b0) := by
    have : p * (a0 * b1 - a1 * b0) = a1 * (t * b1 - p * b0) - b1 * (t * a1 - p * a0) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right dy _) (dvd_mul_of_dvd_right dx _)
  have dt : d ∣ t * (a0 * b1 - a1 * b0) := by
    have : t * (a0 * b1 - a1 * b0) = a0 * (t * b1 - p * b0) - b0 * (t * a1 - p * a0) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right dy _) (dvd_mul_of_dvd_right dx _)
  obtain ⟨u, w, huw⟩ := hpt
  have dM : d ∣ a0 * b1 - a1 * b0 := by
    have : a0 * b1 - a1 * b0 =
        u * (p * (a0 * b1 - a1 * b0)) + w * (t * (a0 * b1 - a1 * b0)) := by
      linear_combination (-(a0 * b1 - a1 * b0)) * huw
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right dp _) (dvd_mul_of_dvd_right dt _)
  have : h * a0 * (h * b1) - h * a1 * (h * b0) = h * (h * (a0 * b1 - a1 * b0)) := by ring
  rw [this]
  exact mul_dvd_mul_left h (mul_dvd_mul (abs_dvd_self h) dM)

/-- `g = gcd(P, Q) = gcd(qT − BQ, Q)` satisfies `H ∣ g` and `g ∣ q·H`, `H = gcd(T, Q)`
(so `g/H` divides `q = p^a`: a power of the modulus prime). -/
theorem H_dvd_g_dvd_qH {q B T Q P : ℤ} (hP : P = q * T - B * Q) :
    (Int.gcd T Q : ℤ) ∣ (Int.gcd P Q : ℤ) ∧ (Int.gcd P Q : ℤ) ∣ q * (Int.gcd T Q : ℤ) := by
  have hHT : (Int.gcd T Q : ℤ) ∣ T := Int.gcd_dvd_left _ _
  have hHQ : (Int.gcd T Q : ℤ) ∣ Q := Int.gcd_dvd_right _ _
  have hgP : (Int.gcd P Q : ℤ) ∣ P := Int.gcd_dvd_left _ _
  have hgQ : (Int.gcd P Q : ℤ) ∣ Q := Int.gcd_dvd_right _ _
  constructor
  · have hHP : (Int.gcd T Q : ℤ) ∣ P := by
      rw [hP]; exact dvd_sub (dvd_mul_of_dvd_right hHT _) (dvd_mul_of_dvd_right hHQ _)
    exact_mod_cast Int.dvd_gcd hHP hHQ
  · have hgqT : (Int.gcd P Q : ℤ) ∣ q * T := by
      have : q * T = P + B * Q := by rw [hP]; ring
      rw [this]; exact dvd_add hgP (dvd_mul_of_dvd_right hgQ _)
    have hgqQ : (Int.gcd P Q : ℤ) ∣ q * Q := dvd_mul_of_dvd_right hgQ _
    have h1 : (Int.gcd P Q : ℤ) ∣ (Int.gcd (q * T) (q * Q) : ℤ) := by
      exact_mod_cast Int.dvd_gcd hgqT hgqQ
    rw [Int.gcd_mul_left] at h1
    push_cast at h1
    exact dvd_trans h1 (mul_dvd_mul_right (abs_dvd_self q) _)

/-- **Full-precision criterion.** If `g • u = v`, `g ≠ 0`, `q ≠ 0`, `q·T = v_P + B v_Q`, then
`u ∈ Γ'(q,B) ↔ g ∣ T`. -/
theorem inGamma_div_iff {q B T g : ℤ} {u v : ℤ × ℤ} (hq : q ≠ 0) (hg : g ≠ 0)
    (hv : g • u = v) (hT : q * T = v.1 + B * v.2) : InGamma q B u ↔ g ∣ T := by
  subst hv
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hT
  unfold InGamma
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    apply mul_left_cancel₀ hq
    linear_combination hT + g * hm
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    apply mul_left_cancel₀ hg
    linear_combination -hT

/-- With `g = gcd(P, Q) > 0` and `H = gcd(T, Q)`: `g ∣ T ↔ g = H` (external review r2: the primitive
direction has full precision iff `g_i = H_i`). -/
theorem g_dvd_T_iff {q B T Q P : ℤ} (hP : P = q * T - B * Q) (hg : Int.gcd P Q ≠ 0) :
    (Int.gcd P Q : ℤ) ∣ T ↔ Int.gcd P Q = Int.gcd T Q := by
  have hHg := (H_dvd_g_dvd_qH (B := B) hP).1
  constructor
  · intro hgT
    have hgQ : (Int.gcd P Q : ℤ) ∣ Q := Int.gcd_dvd_right _ _
    have h1 : Int.gcd P Q ∣ Int.gcd T Q := Int.dvd_gcd hgT hgQ
    have h2 : Int.gcd T Q ∣ Int.gcd P Q := by exact_mod_cast hHg
    exact Nat.dvd_antisymm h1 h2
  · intro h
    rw [h]
    exact Int.gcd_dvd_left _ _

/-- **U2 exact single-candidate test** (external review r2 (4)), in ℤ² form: if every event is a multiple of
the primitive `u = v/g` (Lemma T), then a *primitive* event exists iff
`g ∣ T`, `|v_P| ≤ g·R`, `|v_Q| ≤ g·Z`. (Events are primitive in the source definition.) -/
theorem U2_exact_test {q B T g : ℤ} {Z R : ℝ} {u v : ℤ × ℤ} (hq : q ≠ 0) (hg : 0 < g)
    (hv : g • u = v) (hT : q * T = v.1 + B * v.2) (hu0 : u ≠ 0)
    (hpar : ∀ y, IsEvent q B Z R y → ∃ c : ℤ, y = c • u) (hprim : Primitive u) :
    (∃ y, IsEvent q B Z R y ∧ Primitive y) ↔
      (g ∣ T ∧ |(v.1 : ℝ)| ≤ g * R ∧ |(v.2 : ℝ)| ≤ g * Z) := by
  subst hv
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  constructor
  · rintro ⟨y, ⟨hy0, hyG, hbox⟩, hyprim⟩
    obtain ⟨c, rfl⟩ := hpar y ⟨hy0, hyG, hbox⟩
    obtain ⟨a, b, hab⟩ := hyprim
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hab
    have h1 : c * (a * u.1 + b * u.2) = 1 := by linear_combination hab
    have huG : InGamma q B u ∧ InBox Z R u := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl
      · rw [one_smul] at hyG hbox
        exact ⟨hyG, hbox⟩
      · rw [neg_one_smul] at hyG hbox
        refine ⟨?_, ?_⟩
        · unfold InGamma at hyG ⊢
          simp only [Prod.fst_neg, Prod.snd_neg] at hyG
          have e : u.1 + B * u.2 = -(-u.1 + B * -u.2) := by ring
          rw [e]; exact dvd_neg.mpr hyG
        · obtain ⟨b1, b2⟩ := hbox
          simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, abs_neg] at b1 b2
          exact ⟨b1, b2⟩
    obtain ⟨huG, hub1, hub2⟩ := huG
    refine ⟨(inGamma_div_iff hq hg.ne' rfl hT).mp huG, ?_, ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul, Int.cast_mul, abs_mul, abs_of_pos hg0]
      exact mul_le_mul_of_nonneg_left hub1 hg0.le
    · simp only [Prod.smul_snd, smul_eq_mul, Int.cast_mul, abs_mul, abs_of_pos hg0]
      exact mul_le_mul_of_nonneg_left hub2 hg0.le
  · rintro ⟨hgT, h1, h2⟩
    refine ⟨u, ⟨hu0, (inGamma_div_iff hq hg.ne' rfl hT).mpr hgT, ?_, ?_⟩, hprim⟩
    · simp only [Prod.smul_fst, smul_eq_mul, Int.cast_mul, abs_mul, abs_of_pos hg0] at h1
      exact le_of_mul_le_mul_left h1 hg0
    · simp only [Prod.smul_snd, smul_eq_mul, Int.cast_mul, abs_mul, abs_of_pos hg0] at h2
      exact le_of_mul_le_mul_left h2 hg0

/-- **U2-red** (Theorem U §3.1), non-log form: with `j = F'·J'` and U1 (a),(b) in the form
`|c1| ≤ (1+ε)Qb/(3j)`, `|c1θ − c0| ≤ 1/(3jQb)`, and `s = 1/(|c1|·|c1θ − c0|)`:
`J' ≤ (1+ε)Qb/(3F'|c1|)`, `J' ≤ 1/(3F'Qb|c1θ − c0|)`, and `9F'²J'² ≤ s(1+ε)`. -/
theorem U2_red {Fp J Qb ε c1 δ : ℝ} (hFp : 0 < Fp) (hJ : 0 < J) (hQb : 0 < Qb)
    (hc1 : 0 < c1) (hδ : 0 < δ)
    (ha : c1 ≤ (1 + ε) * Qb / (3 * (Fp * J))) (hb : δ ≤ 1 / (3 * (Fp * J) * Qb)) :
    J ≤ (1 + ε) * Qb / (3 * Fp * c1) ∧ J ≤ 1 / (3 * Fp * Qb * δ) ∧
      9 * Fp ^ 2 * J ^ 2 ≤ (1 / (c1 * δ)) * (1 + ε) := by
  have hFJ : 0 < Fp * J := mul_pos hFp hJ
  have ha' : c1 * (3 * (Fp * J)) ≤ (1 + ε) * Qb := by
    rwa [le_div_iff₀ (by positivity)] at ha
  have hb' : δ * (3 * (Fp * J) * Qb) ≤ 1 := by
    rwa [le_div_iff₀ (by positivity)] at hb
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hb0 : 0 ≤ (1 + ε) * Qb := le_trans (by positivity) ha'
    have := mul_le_mul ha' hb' (by positivity) hb0
    have key : Qb * (9 * Fp ^ 2 * J ^ 2 * (c1 * δ)) ≤ Qb * (1 + ε) := by nlinarith
    exact le_of_mul_le_mul_left key hQb

end CollatzVerify.Effective

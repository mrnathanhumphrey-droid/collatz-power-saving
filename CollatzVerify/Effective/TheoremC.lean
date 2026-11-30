import CollatzVerify.Effective.LemmaT

/-!
# (L4) Theorem C identity and Theorem JB

L2_LEMMA_B_EV_S2_2026_11_29.md §2.2 (Theorem C(i)): `g_i·|⟨u'_n, e⟩| = q_i·Δ`,
`g_i·|⟨u'_{n+1}, e⟩| = |p_i|·Δ`, where `v = q_i V1 − p_i V0 = ±g_i·e^⊥`.
L2_JOINT_MATCH_S1_2026_11_29.md §5 (Theorem JB) + REDTEAM_THEOREM_JB (all HOLDS).

Coordinates: `e = (z, r)`, `e^⊥ = (r, -z)`, `⟨V, e⟩ = V_P·z + V_Q·r = -det(V, e^⊥)`.
The sign `±` is absorbed into the integer `g`.
-/

namespace CollatzVerify.Effective

/-- `⟨V, e⟩` for `e = (z, r)`. -/
def ipe (V : ℤ × ℤ) (z r : ℤ) : ℤ := V.1 * z + V.2 * r

/-- **Theorem C (i).** If `c1•V1 − c0•V0 = g•(r, -z)` then
`|g|·|⟨V0,e⟩| = |c1|·|det(V0,V1)|` and `|g|·|⟨V1,e⟩| = |c0|·|det(V0,V1)|`. -/
theorem theoremC_identity (V0 V1 : ℤ × ℤ) (c0 c1 g z r : ℤ)
    (hv : c1 • V1 - c0 • V0 = g • ((r, -z) : ℤ × ℤ)) :
    |g| * |ipe V0 z r| = |c1| * |det V0 V1| ∧ |g| * |ipe V1 z r| = |c0| * |det V0 V1| := by
  have e1 := congrArg Prod.fst hv
  have e2 := congrArg Prod.snd hv
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  have k0 : g * ipe V0 z r = -(c1 * det V0 V1) := by
    unfold ipe det; linear_combination (-V0.2) * e1 + V0.1 * e2
  have k1 : g * ipe V1 z r = -(c0 * det V0 V1) := by
    unfold ipe det; linear_combination (-V1.2) * e1 + V1.1 * e2
  constructor
  · rw [← abs_mul, k0, abs_neg, abs_mul]
  · rw [← abs_mul, k1, abs_neg, abs_mul]

/-- Box bound (JB (iii)): `|⟨V, e⟩| ≤ Z|V_P| + R|V_Q| = F(V)` for `|z| ≤ Z`, `|r| ≤ R`. -/
theorem abs_ipe_le_Fw (V : ℤ × ℤ) {z r : ℤ} {Z R : ℝ}
    (hz : |(z : ℝ)| ≤ Z) (hr : |(r : ℝ)| ≤ R) : |((ipe V z r : ℤ) : ℝ)| ≤ Fw Z R V := by
  unfold ipe Fw
  push_cast
  calc |(V.1 : ℝ) * z + V.2 * r| ≤ |(V.1 : ℝ) * z| + |(V.2 : ℝ) * r| := abs_add_le _ _
    _ = |(V.1 : ℝ)| * |(z : ℝ)| + |(V.2 : ℝ)| * |(r : ℝ)| := by rw [abs_mul, abs_mul]
    _ ≤ |(V.1 : ℝ)| * Z + |(V.2 : ℝ)| * R := by gcongr
    _ = Z * |(V.1 : ℝ)| + R * |(V.2 : ℝ)| := by ring

/-- **Content divides the index, with the side-coprime part** (S2 2.1(b),(c); JB (iv), in
divisibility form `g·F' ∣ I`). Hypotheses: `V0, V1, e^⊥ ∈ Γ'(q,B)`, `det(V0,V1) = q·I`,
`c1•V1 − c0•V0 = g•e^⊥` with `(c0,c1)` coprime, `F'` divides all four coordinates and is
coprime to `q`. -/
theorem content_mul_dvd_index {q B I Fp : ℤ} {V0 V1 : ℤ × ℤ} {c0 c1 g z r : ℤ}
    (hq : q ≠ 0) (h0 : InGamma q B V0) (h1 : InGamma q B V1)
    (hy : InGamma q B ((r, -z) : ℤ × ℤ)) (hdet : det V0 V1 = q * I)
    (hc : IsCoprime c0 c1) (hv : c1 • V1 - c0 • V0 = g • ((r, -z) : ℤ × ℤ))
    (hF0 : Fp ∣ V0.1) (hF0' : Fp ∣ V0.2) (hF1 : Fp ∣ V1.1) (hF1' : Fp ∣ V1.2)
    (hFq : IsCoprime Fp q) : g * Fp ∣ I := by
  obtain ⟨t0, ht0⟩ := det_dvd_of_inGamma h0 hy
  obtain ⟨t1, ht1⟩ := det_dvd_of_inGamma h1 hy
  have e1 := congrArg Prod.fst hv
  have e2 := congrArg Prod.snd hv
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  have k0 : g * det V0 ((r, -z) : ℤ × ℤ) = c1 * det V0 V1 := by
    unfold det; dsimp only; linear_combination V0.2 * e1 - V0.1 * e2
  have k1 : g * det V1 ((r, -z) : ℤ × ℤ) = c0 * det V0 V1 := by
    unfold det; dsimp only; linear_combination V1.2 * e1 - V1.1 * e2
  have hF0d : Fp ∣ det V0 ((r, -z) : ℤ × ℤ) := by
    unfold det; exact Dvd.dvd.sub (Dvd.dvd.mul_right hF0 _) (Dvd.dvd.mul_right hF0' _)
  have hF1d : Fp ∣ det V1 ((r, -z) : ℤ × ℤ) := by
    unfold det; exact Dvd.dvd.sub (Dvd.dvd.mul_right hF1 _) (Dvd.dvd.mul_right hF1' _)
  rw [ht0, hdet] at k0
  rw [ht1, hdet] at k1
  have k0' : g * t0 = c1 * I := mul_left_cancel₀ hq (by linear_combination k0)
  have k1' : g * t1 = c0 * I := mul_left_cancel₀ hq (by linear_combination k1)
  rw [ht0] at hF0d
  rw [ht1] at hF1d
  obtain ⟨s0, hs0⟩ := hFq.dvd_of_dvd_mul_left hF0d
  obtain ⟨s1, hs1⟩ := hFq.dvd_of_dvd_mul_left hF1d
  have d0 : g * Fp ∣ c1 * I := ⟨s0, by rw [← k0', hs0]; ring⟩
  have d1 : g * Fp ∣ c0 * I := ⟨s1, by rw [← k1', hs1]; ring⟩
  obtain ⟨a, b, hab⟩ := hc
  have hI : I = a * (c0 * I) + b * (c1 * I) := by linear_combination (-I) * hab
  rw [hI]
  exact dvd_add (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d0 _)

/-- **Theorem JB (z-side).** On an event: `|c1|·F'·q ≤ F(V0)` and `|c0|·F'·q ≤ F(V1)`.
Inputs: Theorem C(i) hypotheses, `|det(V0,V1)| = q·I`, `I > 0`, `|g|·F' ≤ I`, event box. -/
theorem theoremJB {q I Fp : ℤ} {V0 V1 : ℤ × ℤ} {c0 c1 g z r : ℤ} {Z R : ℝ}
    (hI : 0 < I) (hFp : 0 < Fp) (hdet : |det V0 V1| = q * I)
    (hv : c1 • V1 - c0 • V0 = g • ((r, -z) : ℤ × ℤ)) (hgI : |g| * Fp ≤ I)
    (hz : |(z : ℝ)| ≤ Z) (hr : |(r : ℝ)| ≤ R) :
    (|c1| * Fp * q : ℝ) ≤ Fw Z R V0 ∧ (|c0| * Fp * q : ℝ) ≤ Fw Z R V1 := by
  obtain ⟨k0, k1⟩ := theoremC_identity V0 V1 c0 c1 g z r hv
  rw [hdet] at k0 k1
  have k0r : |(g : ℝ)| * |((ipe V0 z r : ℤ) : ℝ)| = |(c1 : ℝ)| * ((q : ℝ) * I) := by
    have := congrArg (Int.cast : ℤ → ℝ) k0; push_cast at this; exact this
  have k1r : |(g : ℝ)| * |((ipe V1 z r : ℤ) : ℝ)| = |(c0 : ℝ)| * ((q : ℝ) * I) := by
    have := congrArg (Int.cast : ℤ → ℝ) k1; push_cast at this; exact this
  have b0 := abs_ipe_le_Fw V0 hz hr
  have b1 := abs_ipe_le_Fw V1 hz hr
  have hgI' : |(g : ℝ)| * Fp ≤ I := by exact_mod_cast hgI
  have hIr : (0 : ℝ) < I := by exact_mod_cast hI
  have hFr : (0 : ℝ) < Fp := by exact_mod_cast hFp
  push_cast
  constructor
  · have key : (I : ℝ) * (|(c1 : ℝ)| * Fp * q) ≤ I * Fw Z R V0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hgI') (abs_nonneg ((ipe V0 z r : ℤ) : ℝ)),
        mul_nonneg hIr.le (sub_nonneg.mpr b0)]
    exact le_of_mul_le_mul_left key hIr
  · have key : (I : ℝ) * (|(c0 : ℝ)| * Fp * q) ≤ I * Fw Z R V1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hgI') (abs_nonneg ((ipe V1 z r : ℤ) : ℝ)),
        mul_nonneg hIr.le (sub_nonneg.mpr b1)]
    exact le_of_mul_le_mul_left key hIr

/-- **JB r-side test** (REDTEAM_THEOREM_JB Step 5): on an event `|v_P| = |g|·|r| ≤ |g|·R`, so
`|v_P|·F' ≤ I·R`; and the z-side mirror `|v_Q|·F' ≤ I·Z`. -/
theorem theoremJB_rside {I Fp : ℤ} {v : ℤ × ℤ} {g z r : ℤ} {Z R : ℝ}
    (hFp : 0 < Fp) (hv : v = g • ((r, -z) : ℤ × ℤ)) (hgI : |g| * Fp ≤ I)
    (hz : |(z : ℝ)| ≤ Z) (hr : |(r : ℝ)| ≤ R) :
    |(v.1 : ℝ)| * Fp ≤ I * R ∧ |(v.2 : ℝ)| * Fp ≤ I * Z := by
  subst hv
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  have hgI' : |(g : ℝ)| * Fp ≤ I := by exact_mod_cast hgI
  have hFp' : (0 : ℝ) < Fp := by exact_mod_cast hFp
  rw [abs_mul, abs_mul, abs_neg]
  constructor
  · nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (g : ℝ)) hFp'.le) (sub_nonneg.mpr hr),
      mul_nonneg (sub_nonneg.mpr hgI') (le_trans (abs_nonneg _) hr)]
  · nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (g : ℝ)) hFp'.le) (sub_nonneg.mpr hz),
      mul_nonneg (sub_nonneg.mpr hgI') (le_trans (abs_nonneg _) hz)]

end CollatzVerify.Effective

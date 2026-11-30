import CollatzVerify.Effective.Lattice

/-!
# (L3) Hermite / Gauss size bound in the weighted ℓ¹ form

external review, round 1, §1: exact Gauss reduction for `Z²P² + R²Q²` gives `F(v) ≤ (2/(3·3^{1/4}))·q`
when `det(diag(Z,R)Λ) = ZRΔ = q²/9`.
Route: Hermite `γ₂ = 2/√3` (`‖w‖₂² ≤ (2/√3)·covol`) and `ℓ¹ ≤ √2·ℓ²`, so
`F(v)² ≤ 2‖w‖₂² ≤ (4/√3)·ZRΔ`.
-/

namespace CollatzVerify.Effective

/-- Weighted Euclidean square `Z²v_P² + R²v_Q²`. -/
def Qw (Z R : ℝ) (v : ℤ × ℤ) : ℝ := (Z * v.1) ^ 2 + (R * v.2) ^ 2

/-- Weighted inner product `Z²x_Py_P + R²x_Qy_Q`. -/
def Bw (Z R : ℝ) (x y : ℤ × ℤ) : ℝ := Z ^ 2 * x.1 * y.1 + R ^ 2 * x.2 * y.2

/-- Coefficient map `c ↦ c.1•V0 + c.2•V1`. -/
def wv (V0 V1 c : ℤ × ℤ) : ℤ × ℤ := c.1 • V0 + c.2 • V1

theorem Qw_nonneg (Z R : ℝ) (x : ℤ × ℤ) : 0 ≤ Qw Z R x := by
  unfold Qw; positivity

/-- Lagrange identity in the weighted metric. -/
theorem lagrange_w (Z R : ℝ) (x y : ℤ × ℤ) :
    Qw Z R x * Qw Z R y = Bw Z R x y ^ 2 + (Z * R * (det x y : ℝ)) ^ 2 := by
  simp only [Qw, Bw, det]; push_cast; ring

theorem det_sq_le_w (Z R : ℝ) (x y : ℤ × ℤ) :
    (Z * R * (det x y : ℝ)) ^ 2 ≤ Qw Z R x * Qw Z R y := by
  rw [lagrange_w]; nlinarith [sq_nonneg (Bw Z R x y)]

theorem Bw_sub_smul (Z R : ℝ) (x y : ℤ × ℤ) (m : ℤ) :
    Bw Z R x (y - m • x) = Bw Z R x y - m * Qw Z R x := by
  simp only [Bw, Qw, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast; ring

theorem det_sub_smul (x y : ℤ × ℤ) (m : ℤ) : det x (y - m • x) = det x y := by
  simp only [det, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem int_abs_le_sq (n : ℤ) : |n| ≤ n ^ 2 := by
  rcases eq_or_ne n 0 with rfl | h
  · simp
  · have h1 := Int.one_le_abs h
    nlinarith [sq_abs n]

/-- Coefficient bound: `Qw(w c) ≤ M` ⇒ `|c_i| ≤ ⌈M (Qw V0 + Qw V1)/(ZR)²⌉`. -/
theorem coeff_bound {V0 V1 : ℤ × ℤ} (hΔ : det V0 V1 ≠ 0) {Z R : ℝ} (hZ : 0 < Z) (hR : 0 < R)
    {M : ℝ} (hM : 0 ≤ M) (c : ℤ × ℤ) (hc : Qw Z R (wv V0 V1 c) ≤ M) :
    |c.1| ≤ ⌈M * (Qw Z R V0 + Qw Z R V1) / (Z * R) ^ 2⌉ ∧
      |c.2| ≤ ⌈M * (Qw Z R V0 + Qw Z R V1) / (Z * R) ^ 2⌉ := by
  have hZR : 0 < (Z * R) ^ 2 := by positivity
  have hΔ1 : (1 : ℝ) ≤ (det V0 V1 : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |det V0 V1| := Int.one_le_abs hΔ
    have h2 : (1 : ℝ) ≤ |(det V0 V1 : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs (det V0 V1 : ℝ)]
  have d1 : det (wv V0 V1 c) V1 = c.1 * det V0 V1 := by
    simp only [wv, det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have d0 : det V0 (wv V0 V1 c) = c.2 * det V0 V1 := by
    simp only [wv, det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have q0 := Qw_nonneg Z R V0
  have q1 := Qw_nonneg Z R V1
  set K := M * (Qw Z R V0 + Qw Z R V1) / (Z * R) ^ 2 with hK
  have b1 : ((c.1 : ℝ)) ^ 2 ≤ K := by
    rw [hK, le_div_iff₀ hZR]
    have e := det_sq_le_w Z R (wv V0 V1 c) V1
    rw [d1] at e
    push_cast at e
    calc (c.1 : ℝ) ^ 2 * (Z * R) ^ 2 ≤ (c.1 : ℝ) ^ 2 * (Z * R) ^ 2 * (det V0 V1 : ℝ) ^ 2 :=
          le_mul_of_one_le_right (by positivity) hΔ1
      _ = (Z * R * ((c.1 : ℝ) * (det V0 V1 : ℝ))) ^ 2 := by ring
      _ ≤ Qw Z R (wv V0 V1 c) * Qw Z R V1 := e
      _ ≤ M * Qw Z R V1 := mul_le_mul_of_nonneg_right hc q1
      _ ≤ M * (Qw Z R V0 + Qw Z R V1) := mul_le_mul_of_nonneg_left (by linarith) hM
  have b2 : ((c.2 : ℝ)) ^ 2 ≤ K := by
    rw [hK, le_div_iff₀ hZR]
    have e := det_sq_le_w Z R V0 (wv V0 V1 c)
    rw [d0] at e
    push_cast at e
    calc (c.2 : ℝ) ^ 2 * (Z * R) ^ 2 ≤ (c.2 : ℝ) ^ 2 * (Z * R) ^ 2 * (det V0 V1 : ℝ) ^ 2 :=
          le_mul_of_one_le_right (by positivity) hΔ1
      _ = (Z * R * ((c.2 : ℝ) * (det V0 V1 : ℝ))) ^ 2 := by ring
      _ ≤ Qw Z R V0 * Qw Z R (wv V0 V1 c) := e
      _ ≤ Qw Z R V0 * M := mul_le_mul_of_nonneg_left hc q0
      _ ≤ M * (Qw Z R V0 + Qw Z R V1) := by nlinarith
  have a1 : ((|c.1| : ℤ) : ℝ) ≤ ((⌈K⌉ : ℤ) : ℝ) := by
    have := int_abs_le_sq c.1
    have h' : ((|c.1| : ℤ) : ℝ) ≤ ((c.1 ^ 2 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h' ⊢
    linarith [Int.le_ceil K]
  have a2 : ((|c.2| : ℤ) : ℝ) ≤ ((⌈K⌉ : ℤ) : ℝ) := by
    have := int_abs_le_sq c.2
    have h' : ((|c.2| : ℤ) : ℝ) ≤ ((c.2 ^ 2 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h' ⊢
    linarith [Int.le_ceil K]
  exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩

/-- **Hermite bound in dimension 2 (weighted).** For a rank-2 integer lattice
`Λ = span(V0, V1)` and `Z, R > 0` there is a primitive coefficient pair `(c0, c1)` with
`Z²v_P² + R²v_Q² ≤ (2/√3)·Z·R·|det(V0,V1)|`, `v = c0•V0 + c1•V1`. -/
theorem hermite_two {V0 V1 : ℤ × ℤ} (hΔ : det V0 V1 ≠ 0) {Z R : ℝ} (hZ : 0 < Z) (hR : 0 < R) :
    ∃ c0 c1 : ℤ, IsCoprime c0 c1 ∧
      Qw Z R (c0 • V0 + c1 • V1) ≤ (2 / Real.sqrt 3) * (Z * R * |(det V0 V1 : ℝ)|) := by
  classical
  set M := Qw Z R V0 with hMdef
  have hM : 0 ≤ M := Qw_nonneg Z R V0
  set N := ⌈M * (Qw Z R V0 + Qw Z R V1) / (Z * R) ^ 2⌉ with hN
  set S := (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).filter
    (fun c : ℤ × ℤ => IsCoprime c.1 c.2 ∧ Qw Z R (wv V0 V1 c) ≤ M) with hS
  have hbox : ∀ c : ℤ × ℤ, Qw Z R (wv V0 V1 c) ≤ M →
      c ∈ Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N := by
    intro c hc
    obtain ⟨h1, h2⟩ := coeff_bound hΔ hZ hR hM c hc
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hw10 : wv V0 V1 ((1 : ℤ), (0 : ℤ)) = V0 := by simp [wv]
  have h10 : ((1 : ℤ), (0 : ℤ)) ∈ S := by
    rw [hS, Finset.mem_filter]
    refine ⟨hbox _ (by rw [hw10]), isCoprime_one_left, by rw [hw10]⟩
  obtain ⟨a, haS, hamin⟩ := S.exists_min_image (fun c => Qw Z R (wv V0 V1 c)) ⟨_, h10⟩
  rw [hS, Finset.mem_filter] at haS
  obtain ⟨_, hacop, haM⟩ := haS
  have hglob : ∀ d : ℤ × ℤ, IsCoprime d.1 d.2 → Qw Z R (wv V0 V1 a) ≤ Qw Z R (wv V0 V1 d) := by
    intro d hd
    by_cases hdM : Qw Z R (wv V0 V1 d) ≤ M
    · exact hamin d (by rw [hS, Finset.mem_filter]; exact ⟨hbox d hdM, hd, hdM⟩)
    · push_neg at hdM; linarith
  obtain ⟨u, v, huv⟩ := hacop
  set A := wv V0 V1 a with hA
  set Dv := wv V0 V1 (-v, u) with hDv
  have hdetAD : det A Dv = det V0 V1 := by
    rw [hA, hDv]
    simp only [wv]
    rw [det_comb_comb]
    have : a.1 * u - a.2 * -v = 1 := by linear_combination huv
    rw [this, one_mul]
  have hΔr : (det V0 V1 : ℝ) ≠ 0 := by exact_mod_cast hΔ
  have hQA : 0 < Qw Z R A := by
    have e := det_sq_le_w Z R A Dv
    rw [hdetAD] at e
    have hpos : 0 < (Z * R * (det V0 V1 : ℝ)) ^ 2 := by positivity
    rcases (Qw_nonneg Z R A).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at e; linarith
  set m := round (Bw Z R A Dv / Qw Z R A) with hm
  have hD' : Dv - m • A = wv V0 V1 (-v - m * a.1, u - m * a.2) := by
    rw [hA, hDv]
    refine Prod.ext ?_ ?_ <;>
      simp only [wv, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> ring
  have hcop' : IsCoprime (-v - m * a.1) (u - m * a.2) :=
    ⟨-a.2, a.1, by linear_combination huv⟩
  have hmin' : Qw Z R A ≤ Qw Z R (Dv - m • A) := by
    rw [hD']; exact hglob _ hcop'
  have hB : |Bw Z R A (Dv - m • A)| ≤ Qw Z R A / 2 := by
    rw [Bw_sub_smul]
    have hr := abs_sub_round (Bw Z R A Dv / Qw Z R A)
    rw [← hm] at hr
    have e : Bw Z R A Dv - (m : ℝ) * Qw Z R A =
        Qw Z R A * (Bw Z R A Dv / Qw Z R A - m) := by field_simp
    rw [e, abs_mul, abs_of_pos hQA]
    nlinarith
  have hlag := lagrange_w Z R A (Dv - m • A)
  rw [det_sub_smul, hdetAD] at hlag
  have hB2 : Bw Z R A (Dv - m • A) ^ 2 ≤ (Qw Z R A / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  set X := Z * R * |(det V0 V1 : ℝ)| with hX
  have hX0 : 0 ≤ X := by positivity
  have hX2 : (Z * R * (det V0 V1 : ℝ)) ^ 2 = X ^ 2 := by
    rw [hX, ← sq_abs (Z * R * (det V0 V1 : ℝ)), abs_mul, abs_of_pos (mul_pos hZ hR)]
  have key : 3 * Qw Z R A ^ 2 ≤ 4 * X ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hmin' hQA.le]
  refine ⟨a.1, a.2, ⟨u, v, huv⟩, ?_⟩
  show Qw Z R A ≤ 2 / Real.sqrt 3 * X
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
  by_contra hcon
  push_neg at hcon
  have e : (Qw Z R A * Real.sqrt 3) * (Qw Z R A * Real.sqrt 3) = 3 * Qw Z R A ^ 2 := by
    rw [show (Qw Z R A * Real.sqrt 3) * (Qw Z R A * Real.sqrt 3) =
      Qw Z R A ^ 2 * Real.sqrt 3 ^ 2 by ring, hs3]; ring
  nlinarith [mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 2 * X) hcon]

/-- `F(v)² ≤ 2·(Z²v_P² + R²v_Q²)` (`ℓ¹ ≤ √2·ℓ²`). -/
theorem Fw_sq_le (Z R : ℝ) (hZ : 0 ≤ Z) (hR : 0 ≤ R) (v : ℤ × ℤ) :
    Fw Z R v ^ 2 ≤ 2 * Qw Z R v := by
  have e1 : (Z * (v.1 : ℝ)) ^ 2 = (Z * |(v.1 : ℝ)|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  have e2 : (R * (v.2 : ℝ)) ^ 2 = (R * |(v.2 : ℝ)|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  unfold Fw Qw
  rw [e1, e2]
  nlinarith [sq_nonneg (Z * |(v.1 : ℝ)| - R * |(v.2 : ℝ)|)]

/-- **Weighted ℓ¹ Hermite bound.** `F(v)² ≤ (4/√3)·Z·R·Δ` for some primitive combination. -/
theorem hermite_Fw {V0 V1 : ℤ × ℤ} (hΔ : det V0 V1 ≠ 0) {Z R : ℝ} (hZ : 0 < Z) (hR : 0 < R) :
    ∃ c0 c1 : ℤ, IsCoprime c0 c1 ∧
      Fw Z R (c0 • V0 + c1 • V1) ^ 2 ≤ (4 / Real.sqrt 3) * (Z * R * |(det V0 V1 : ℝ)|) := by
  obtain ⟨c0, c1, hc, hQ⟩ := hermite_two hΔ hZ hR
  refine ⟨c0, c1, hc, ?_⟩
  calc Fw Z R (c0 • V0 + c1 • V1) ^ 2 ≤ 2 * Qw Z R (c0 • V0 + c1 • V1) :=
        Fw_sq_le Z R hZ.le hR.le _
    _ ≤ 2 * (2 / Real.sqrt 3 * (Z * R * |(det V0 V1 : ℝ)|)) := by linarith
    _ = 4 / Real.sqrt 3 * (Z * R * |(det V0 V1 : ℝ)|) := by ring

/-- **Row form (external review (b), size half).** If `Z·R·Δ = q²/9` then some primitive combination has
`F(v) ≤ (2/(3·3^{1/4}))·q ≈ 0.50656·q`. -/
theorem gauss_row_bound {V0 V1 : ℤ × ℤ} (hΔ : det V0 V1 ≠ 0) {Z R q : ℝ}
    (hZ : 0 < Z) (hR : 0 < R) (hq : 0 < q)
    (hrow : Z * R * |(det V0 V1 : ℝ)| = q ^ 2 / 9) :
    ∃ c0 c1 : ℤ, IsCoprime c0 c1 ∧
      Fw Z R (c0 • V0 + c1 • V1) ≤ 2 / (3 * (3 : ℝ) ^ ((1 : ℝ) / 4)) * q := by
  obtain ⟨c0, c1, hc, hF2⟩ := hermite_Fw hΔ hZ hR
  refine ⟨c0, c1, hc, ?_⟩
  rw [hrow] at hF2
  set F := Fw Z R (c0 • V0 + c1 • V1) with hFdef
  have hF0 : 0 ≤ F := by rw [hFdef]; unfold Fw; positivity
  set t := (3 : ℝ) ^ ((1 : ℝ) / 4) with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht2 : t ^ 2 = Real.sqrt 3 := by
    rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 * F ^ 2 ≤ 4 * q ^ 2 / 9 := by
    have := mul_le_mul_of_nonneg_left hF2 hs0.le
    rwa [show Real.sqrt 3 * (4 / Real.sqrt 3 * (q ^ 2 / 9)) = 4 * q ^ 2 / 9 by
      field_simp] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  by_contra hcon
  push_neg at hcon
  have e : (F * (3 * t)) * (F * (3 * t)) = 9 * Real.sqrt 3 * F ^ 2 := by
    rw [← ht2]; ring
  nlinarith [mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 2 * q) hcon]

end CollatzVerify.Effective

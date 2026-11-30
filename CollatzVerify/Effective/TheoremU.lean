import CollatzVerify.Effective.Defs
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# (L5) Theorem U1 (JB → continued fraction), Legendre step, partial-quotient inequalities

L2_THEOREM_U_S1_2026_11_30.md §2 (Theorem U1 (a)–(d), red team HOLDS);
external review, round 2, §4 (quadratic U1: `A + 2 > 9h²μ²/(1+ε)`), verification of round 2 C2 (HOLDS).

All statements are over ℝ with the coordinate identities as hypotheses.
Notation: `Qb = q*_band`, `P0 = |V0_P|`, `j = I/g*`, `θ = V1_P/V0_P`.
-/

namespace CollatzVerify.Effective

/-- **Theorem U1 (a)–(c).** Hypotheses (all exact identities from §1 / JB):
* `|c1|·q·I = g·|⟨V0,e⟩|` (Theorem C(i) with `Δ = qI`), `|⟨V0,e⟩| ≤ Z·P0·(1+ε)` (box),
* `Z·P0 = q·Qb/3`, `P0 = 3·R·I·Qb`, `g·j = I`,
* `v_P = P0·(c1θ − c0)`, `|v_P| ≤ g·R` (r-side of the event).
Conclusions: (a) `|c1| ≤ (1+ε)Qb/(3j)`, (b) `|c1θ − c0| ≤ 1/(3jQb)`,
(c) `|c1|·|c1θ − c0| ≤ (1+ε)/(9j²)`. -/
theorem theoremU1_size {q I g j Qb P0 Z R ε θ ip vP : ℝ} {c0 c1 : ℝ}
    (hq : 0 < q) (hI : 0 < I) (hg : 0 < g) (hj : 0 < j) (hQb : 0 < Qb) (hR : 0 < R)
    (hC : |c1| * q * I = g * |ip|) (hip : |ip| ≤ Z * P0 * (1 + ε))
    (hZP : Z * P0 = q * Qb / 3) (hP0 : P0 = 3 * R * I * Qb) (hgj : g * j = I)
    (hvP : vP = P0 * (c1 * θ - c0)) (hvR : |vP| ≤ g * R) :
    |c1| ≤ (1 + ε) * Qb / (3 * j) ∧ |c1 * θ - c0| ≤ 1 / (3 * j * Qb) ∧
      |c1| * |c1 * θ - c0| ≤ (1 + ε) / (9 * j ^ 2) := by
  have hgq : 0 < g * q := mul_pos hg hq
  have ha : |c1| ≤ (1 + ε) * Qb / (3 * j) := by
    have h1 : |c1| * q * I ≤ g * (q * Qb / 3 * (1 + ε)) := by
      rw [hC, ← hZP]; exact mul_le_mul_of_nonneg_left hip hg.le
    rw [← hgj] at h1
    rw [le_div_iff₀ (by positivity)]
    have : (g * q) * (|c1| * (3 * j)) ≤ (g * q) * ((1 + ε) * Qb) := by nlinarith [h1]
    exact le_of_mul_le_mul_left this hgq
  have hb : |c1 * θ - c0| ≤ 1 / (3 * j * Qb) := by
    have hP0pos : 0 < P0 := by rw [hP0]; positivity
    have h2 : P0 * |c1 * θ - c0| ≤ g * R := by
      rw [hvP, abs_mul, abs_of_pos hP0pos] at hvR; exact hvR
    rw [hP0, ← hgj] at h2
    rw [le_div_iff₀ (by positivity)]
    have hgR : 0 < g * R := mul_pos hg hR
    have : (g * R) * (|c1 * θ - c0| * (3 * j * Qb)) ≤ (g * R) * 1 := by nlinarith [h2]
    exact le_of_mul_le_mul_left this hgR
  refine ⟨ha, hb, ?_⟩
  have hb0 : 0 ≤ (1 + ε) * Qb / (3 * j) := le_trans (abs_nonneg _) ha
  calc |c1| * |c1 * θ - c0| ≤ (1 + ε) * Qb / (3 * j) * (1 / (3 * j * Qb)) :=
        mul_le_mul ha hb (abs_nonneg _) hb0
    _ = (1 + ε) / (9 * j ^ 2) := by field_simp; ring

/-- **Legendre step (U1 (d)).** For coprime `c0, c1` with `c1 ≠ 0` and
`|c1|·|c1θ − c0| < 1/2`, `c0/c1` is a convergent of `θ` (Mathlib `Real.exists_rat_eq_convergent`). -/
theorem legendre_step (θ : ℝ) {c0 c1 : ℤ} (hc : IsCoprime c0 c1) (hc1 : c1 ≠ 0)
    (h : |(c1 : ℝ)| * |(c1 : ℝ) * θ - c0| < 1 / 2) :
    ∃ n, ((c0 : ℚ) / c1) = θ.convergent n := by
  apply Real.exists_rat_eq_convergent
  have hc1' : (c1 : ℝ) ≠ 0 := by exact_mod_cast hc1
  have hc1r : (0 : ℝ) < |(c1 : ℝ)| := abs_pos.mpr hc1'
  have hden : ((((c0 : ℚ) / c1).den : ℤ)) ≤ |c1| := by
    rw [← Rat.divInt_eq_div]
    exact Int.le_of_dvd (abs_pos.mpr hc1) ((dvd_abs _ _).mpr (Rat.den_dvd c0 c1))
  have hdenr : ((((c0 : ℚ) / c1).den : ℝ)) ≤ |(c1 : ℝ)| := by
    have := (Int.cast_le (R := ℝ)).mpr hden
    push_cast at this
    exact this
  have hdpos : (0 : ℝ) < (((c0 : ℚ) / c1).den : ℝ) := by
    exact_mod_cast Rat.den_pos _
  have e : θ - ((((c0 : ℚ) / c1 : ℚ)) : ℝ) = ((c1 : ℝ) * θ - c0) / c1 := by
    push_cast; field_simp
  rw [e, abs_div]
  calc |(c1 : ℝ) * θ - c0| / |(c1 : ℝ)| < 1 / (2 * |(c1 : ℝ)| ^ 2) := by
        rw [div_lt_div_iff₀ hc1r (by positivity)]; nlinarith
    _ ≤ 1 / (2 * (((c0 : ℚ) / c1).den : ℝ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith

/-- **U1 (d), combined.** Under U1 (c) with `(1+ε) < 9j²/2`, `c0/c1` is a convergent of `θ`. -/
theorem theoremU1_convergent (θ : ℝ) {c0 c1 : ℤ} {ε j : ℝ} (hc : IsCoprime c0 c1)
    (hc1 : c1 ≠ 0) (hj : 0 < j) (hε : 1 + ε < 9 * j ^ 2 / 2)
    (h : |(c1 : ℝ)| * |(c1 : ℝ) * θ - c0| ≤ (1 + ε) / (9 * j ^ 2)) :
    ∃ n, ((c0 : ℚ) / c1) = θ.convergent n := by
  apply legendre_step θ hc hc1
  calc |(c1 : ℝ)| * |(c1 : ℝ) * θ - c0| ≤ (1 + ε) / (9 * j ^ 2) := h
    _ < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith

/-- **Partial-quotient bound from the CF identity.** If `|tθ − p| = 1/(α·t + t')` with
`A ≤ α < A + 1`, `0 ≤ t' ≤ t`, `t > 0`, then `s := 1/(t|tθ − p|) < A + 2`; and if moreover
`t|tθ − p| ≤ (1+ε)/(9j²)` then `A + 2 > 9j²/(1+ε)`. -/
theorem pq_bound {θ t p t' α A ε j : ℝ} (ht : 0 < t) (ht' : 0 ≤ t') (htt : t' ≤ t)
    (hα : α < A + 1) (hα0 : 0 < α) (hε : 0 < 1 + ε) (hj : 0 < j)
    (hcf : |t * θ - p| = 1 / (α * t + t'))
    (hprod : t * |t * θ - p| ≤ (1 + ε) / (9 * j ^ 2)) :
    1 / (t * |t * θ - p|) < A + 2 ∧ 9 * j ^ 2 / (1 + ε) < A + 2 := by
  have hD : 0 < α * t + t' := by nlinarith
  have hpos : 0 < t * |t * θ - p| := by rw [hcf]; positivity
  have h1 : 1 / (t * |t * θ - p|) < A + 2 := by
    rw [hcf, show t * (1 / (α * t + t')) = t / (α * t + t') by ring, one_div_div,
      div_lt_iff₀ ht]
    nlinarith
  refine ⟨h1, ?_⟩
  have h2 : 1 / ((1 + ε) / (9 * j ^ 2)) ≤ 1 / (t * |t * θ - p|) :=
    one_div_le_one_div_of_le hpos hprod
  rw [one_div_div] at h2
  linarith

/-- **Quadratic U1 (external review round 2, (5)).** With `s = h·μ > 0`, `X > 0`, `L > 0`, `ε ≥ 0`,
`|η| ≤ ε·X²/L`, the event conditions `3sX/L ≤ 1` and `(3s/X)|1+η| < 1` force
`L > 9s²/(1+ε)`; with `L < A + 2` also `A + 2 > 9s²/(1+ε)`. -/
theorem quadratic_U1 {s X L ε η A : ℝ} (hs : 0 < s) (hX : 0 < X) (hL : 0 < L) (hε : 0 ≤ ε)
    (hη : |η| ≤ ε * X ^ 2 / L) (hP : 3 * s * X / L ≤ 1) (hQ : 3 * s / X * |1 + η| < 1)
    (hLA : L < A + 2) :
    3 * s / (1 + ε) < X ∧ 9 * s ^ 2 / (1 + ε) < L ∧ 9 * s ^ 2 / (1 + ε) < A + 2 := by
  have hP' : 3 * s * X ≤ L := by rwa [div_le_one hL] at hP
  have hQ' : 3 * s * |1 + η| < X := by
    rw [div_mul_eq_mul_div, div_lt_one hX] at hQ; exact hQ
  have habs : 1 - |η| ≤ |1 + η| := by
    have := abs_add_le (1 + η) (-η)
    rw [show 1 + η + -η = (1 : ℝ) by ring, abs_one, abs_neg] at this
    linarith
  have hη' : |η| * L ≤ ε * X ^ 2 := by rwa [le_div_iff₀ hL] at hη
  have hη2 : 3 * s * |η| ≤ ε * X := by
    have key : L * (3 * s * |η|) ≤ L * (ε * X) := by
      nlinarith [mul_le_mul_of_nonneg_left hP' (mul_nonneg hε hX.le),
        mul_le_mul_of_nonneg_left hη' (by positivity : (0 : ℝ) ≤ 3 * s)]
    exact le_of_mul_le_mul_left key hL
  have hX3 : 3 * s < (1 + ε) * X := by
    nlinarith [mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ 3 * s)]
  have hε1 : (0 : ℝ) < 1 + ε := by linarith
  have c1 : 3 * s / (1 + ε) < X := by rw [div_lt_iff₀ hε1]; linarith
  have c2 : 9 * s ^ 2 / (1 + ε) < L := by
    rw [div_lt_iff₀ hε1]
    nlinarith [mul_le_mul_of_nonneg_right hP' hε1.le,
      mul_lt_mul_of_pos_left hX3 (by positivity : (0 : ℝ) < 3 * s)]
  exact ⟨c1, c2, lt_trans c2 hLA⟩

end CollatzVerify.Effective

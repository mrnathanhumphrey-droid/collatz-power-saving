import CollatzVerify.Effective.Hermite
import CollatzVerify.Effective.TheoremC
import CollatzVerify.Effective.TheoremU

/-!
# Independent audit: semantic status of borderline mutants (2026-11-30)

For mutants that were killed at a proof step (not by an unknown identifier), these show the
MUTATED STATEMENT is false at concrete data, so the kill is semantic, not only proof shape.
Imports the original library only.
-/

namespace CollatzVerify.EffectiveAudit.Semantics
open CollatzVerify.Effective

/-- M01 (Lemma T with `F(u) ≤ q`) is false: q = 2, B = 0, Z = 1, R = 0, y = (0,1), u = (2,0):
all hypotheses hold with F(u) = q and det(y,u) = -2 ≠ 0. -/
example : InGamma 2 0 ((0, 1) : ℤ × ℤ) ∧ InBox 1 0 ((0, 1) : ℤ × ℤ) ∧ InGamma 2 0 ((2, 0) : ℤ × ℤ) ∧
    Fw 1 0 ((2, 0) : ℤ × ℤ) ≤ (2 : ℤ) ∧ det ((0, 1) : ℤ × ℤ) (2, 0) ≠ 0 := by
  refine ⟨by unfold InGamma; norm_num, by unfold InBox; norm_num, by unfold InGamma; norm_num,
    by unfold Fw; norm_num, by unfold det; norm_num⟩

/-- Hexagonal lattice span((2,0),(1,1)) with Z = 1, R = √3: every nonzero combination has
Qw ≥ 4, and the Hermite bound (2/√3)·Z·R·Δ equals 4. So M10 (constant 1) and M11 (strict) are false. -/
theorem hex_min (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) : 4 ≤ (2 * a + b) ^ 2 + 3 * b ^ 2 := by
  by_contra h
  push_neg at h
  have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a + b)]
  have hb1 : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg (b + 1), sq_nonneg (b - 1)]
  obtain ⟨hb1, hb2⟩ := hb1
  interval_cases b
  · have : (2 * a - 1) ^ 2 < 1 := by nlinarith
    have h1 : -1 < 2 * a - 1 ∧ 2 * a - 1 < 1 := by constructor <;> nlinarith [sq_nonneg (2 * a - 1)]
    omega
  · have ha : a ≠ 0 := by rcases hab with h | h <;> simp_all
    have : a ^ 2 < 1 := by nlinarith
    have h1 : -1 < a ∧ a < 1 := by constructor <;> nlinarith [sq_nonneg a]
    omega
  · have : (2 * a + 1) ^ 2 < 1 := by nlinarith
    have h1 : -1 < 2 * a + 1 ∧ 2 * a + 1 < 1 := by constructor <;> nlinarith [sq_nonneg (2 * a + 1)]
    omega

theorem hex_Qw (a b : ℤ) : Qw 1 (Real.sqrt 3) (a • ((2, 0) : ℤ × ℤ) + b • (1, 1)) =
    (((2 * a + b) ^ 2 + 3 * b ^ 2 : ℤ) : ℝ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Qw, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  linear_combination (((a : ℝ) * 0 + (b : ℝ) * 1) ^ 2) * h3

theorem hex_bound : (2 / Real.sqrt 3) * (1 * Real.sqrt 3 * |((det ((2, 0) : ℤ × ℤ) (1, 1) : ℤ) : ℝ)|) = 4 := by
  have h : Real.sqrt 3 ≠ 0 := by positivity
  unfold det; norm_num; field_simp; ring

/-- M11 is false: no coprime combination is strictly below the bound. -/
example : ¬ ∃ c0 c1 : ℤ, IsCoprime c0 c1 ∧ Qw 1 (Real.sqrt 3) (c0 • ((2, 0) : ℤ × ℤ) + c1 • (1, 1)) <
    (2 / Real.sqrt 3) * (1 * Real.sqrt 3 * |((det ((2, 0) : ℤ × ℤ) (1, 1) : ℤ) : ℝ)|) := by
  rintro ⟨a, b, hc, hlt⟩
  rw [hex_Qw, hex_bound] at hlt
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push_neg at h; obtain ⟨rfl, rfl⟩ := h
    exact not_isCoprime_zero_zero hc
  have := hex_min a b hab
  have h' : (4 : ℝ) ≤ (((2 * a + b) ^ 2 + 3 * b ^ 2 : ℤ) : ℝ) := by exact_mod_cast this
  linarith

/-- M14 is false: v = (1,1), Z = R = 1: F² = 4 > 1·Qw = 2. -/
example : ¬ (Fw 1 1 ((1, 1) : ℤ × ℤ) ^ 2 ≤ 1 * Qw 1 1 ((1, 1) : ℤ × ℤ)) := by
  unfold Fw Qw; norm_num

/-- M17 is false: equality case of Theorem JB. V0 = (1,-1), V1 = (-1,-1), det = -2 = -(q·I),
q = 2, I = 1, F' = 1, (c0,c1) = (0,1), g = 1, e = (z,r) = (1,-1), Z = R = 1:
|c1|·F'·q = 2 = F(V0). -/
example : |det ((1, -1) : ℤ × ℤ) (-1, -1)| = 2 * 1 ∧
    (1 : ℤ) • ((-1, -1) : ℤ × ℤ) - (0 : ℤ) • ((1, -1) : ℤ × ℤ) = (1 : ℤ) • (((-1 : ℤ), -(1 : ℤ)) : ℤ × ℤ) ∧
    ((|(1 : ℤ)| * (1 : ℤ) * (2 : ℤ) : ℤ) : ℝ) = Fw 1 1 ((1, -1) : ℤ × ℤ) := by
  refine ⟨by unfold det; norm_num, by ext <;> norm_num, by unfold Fw; norm_num⟩

/-- M12 is false (constant 3^{1/4} → 3^{1/2}): diamond lattice span((1,1),(1,-1)), Z = R = 1,
Δ = 2, q = 3√2 (so ZRΔ = q²/9); every nonzero combination has F ≥ 2 > (2/(3√3))·3√2. -/
theorem diamond_min (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) : 2 ≤ |a + b| + |a - b| := by
  rcases abs_cases (a + b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (a - b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    omega

example : ¬ ∃ c0 c1 : ℤ, IsCoprime c0 c1 ∧ Fw 1 1 (c0 • ((1, 1) : ℤ × ℤ) + c1 • (1, -1)) ≤
    2 / (3 * (3 : ℝ) ^ ((1 : ℝ) / 2)) * (3 * Real.sqrt 2) := by
  rintro ⟨a, b, hc, hle⟩
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push_neg at h; obtain ⟨rfl, rfl⟩ := h
    exact not_isCoprime_zero_zero hc
  have hF : Fw 1 1 (a • ((1, 1) : ℤ × ℤ) + b • (1, -1)) = ((|a + b| + |a - b| : ℤ) : ℝ) := by
    simp only [Fw, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast; ring_nf
  rw [hF, ← Real.sqrt_eq_rpow] at hle
  have h2 : (2 : ℝ) ≤ ((|a + b| + |a - b| : ℤ) : ℝ) := by exact_mod_cast diamond_min a b hab
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hlt : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have e : 2 / (3 * Real.sqrt 3) * (3 * Real.sqrt 2) = 2 * Real.sqrt 2 / Real.sqrt 3 := by
    field_simp
  rw [e, le_div_iff₀ hs3] at hle
  nlinarith

/-- The diamond lattice also shows the original 0.5066·q is NOT sharp but the true optimum √2/3·q
≈ 0.4714·q is attained: F = 2 = (√2/3)·(3√2). (Note only; not a defect.) -/
example : Real.sqrt 2 / 3 * (3 * Real.sqrt 2) = 2 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); nlinarith

/-- M20 is false: U1 (a), (b) both tight ⇒ (c) tight at (1+ε)/(9j²): q = I = g = j = 1, Qb = 3,
R = 1, P0 = 9, Z = 1/9, ε = 0, ip = 1, c1 = 1, c0 = 0, θ = 1/9, vP = 1. -/
example : |(1 : ℝ)| * |1 * (1 / 9) - 0| = (1 + 0) / (9 * 1 ^ 2) ∧
    ¬ (|(1 : ℝ)| * |1 * (1 / 9) - 0| ≤ (1 + 0) / (10 * 1 ^ 2)) := by
  constructor <;> norm_num [abs_of_pos]
example := theoremU1_size (q := 1) (I := 1) (g := 1) (j := 1) (Qb := 3) (P0 := 9) (Z := 1 / 9)
  (R := 1) (ε := 0) (θ := 1 / 9) (ip := 1) (vP := 1) (c0 := 0) (c1 := 1) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end CollatzVerify.EffectiveAudit.Semantics

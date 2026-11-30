import CollatzVerify.Effective.Hermite
import CollatzVerify.Effective.TheoremC
import CollatzVerify.Effective.TheoremU
import CollatzVerify.Effective.U2

/-!
# Independent audit: vacuity witnesses for `CollatzVerify.Effective` (2026-11-30)

Imports the original library only. Every main theorem is applied to concrete data, so its
hypotheses are jointly satisfiable.

Main genuine instance ("row W"), found by exact search (a search script), S-side shape:
* `q = 3^8 = 6561`, `B = 2^5 = 32`, `R = 1`, index `I = 2`, `Z = q/(9RI) = 729/2`
  (so `Z·R·Δ = q²/9` exactly, `Δ = qI = 13122`).
* `V0 = (64, -2)`, `V1 = (31, -206)`, both in `Γ'(6561, 32)`, `det(V0,V1) = -13122`.
* Event `e = (z, r) = (205, -1)`, `e^⊥ = (-1, -205)`: `-1 ≡ 32·205 (mod 6561)`, `|r| ≤ R`, `|z| ≤ Z`.
* `v = 2•V1 - 1•V0 = (-2, -410) = 2•e^⊥`, so `(c0, c1) = (1, 2)`, `g = 2`, `j = I/g = 1`.
* `θ = 31/64 = [0; 2, 15, 2]`, `c0/c1 = 1/2` is convergent #1, next partial quotient `A = 15`,
  complete quotient `α = 31/2`, previous denominator `t' = 1`.
* `Qb = P0/(3RI) = 32/3`, `ε = R|V0_Q|/(Z·P0) = 1/11664`, `X = Qb/c1 = 16/3`, `L = 16`,
  `η = Q0·P_i/(t_i·D) = -1/6561`, `T_i = -2`, `H_i = gcd(T_i,Q_i) = 2 = g`, `s = I/H_i = 1`.
-/

namespace CollatzVerify.EffectiveAudit.Witness
open CollatzVerify.Effective

/-! ## Row W: integer data -/

def V0 : ℤ × ℤ := (64, -2)
def V1 : ℤ × ℤ := (31, -206)
def eP : ℤ × ℤ := (-1, -205)

theorem V0_mem : InGamma 6561 32 V0 := by unfold InGamma V0; norm_num
theorem V1_mem : InGamma 6561 32 V1 := by unfold InGamma V1; norm_num
theorem eP_mem : InGamma 6561 32 eP := by unfold InGamma eP; norm_num
theorem det_V : det V0 V1 = -13122 := by unfold det V0 V1; norm_num
theorem v_eq : (2 : ℤ) • V1 - (1 : ℤ) • V0 = (2 : ℤ) • (((-1 : ℤ), -(205 : ℤ)) : ℤ × ℤ) := by
  unfold V0 V1; ext <;> norm_num
theorem eP_box : InBox (729 / 2) 1 eP := by unfold InBox eP; norm_num [abs_of_nonneg]
theorem eP_prim : Primitive eP := ⟨-1, 0, by unfold eP; norm_num⟩
theorem eP_event : IsEvent 6561 32 (729 / 2) 1 eP :=
  ⟨by unfold eP; decide, eP_mem, eP_box⟩
theorem rowW_ZRDelta : (729 / 2 : ℝ) * 1 * |((det V0 V1 : ℤ) : ℝ)| = (6561 : ℝ) ^ 2 / 9 := by
  rw [det_V]; norm_num

/-! ## (L1) Lemma T family -/

-- Lemma T on row W: the event vector against its own primitive generator `u = e^⊥` (F(u) = 569.5 < q).
theorem w_Fw_u : Fw (729 / 2) 1 eP < (6561 : ℤ) := by unfold Fw eP; norm_num
example : det eP eP = 0 := lemmaT eP_mem eP_box eP_mem w_Fw_u
example : ∃ c : ℤ, eP = c • eP := lemmaT_parallel eP_mem eP_box eP_mem eP_prim w_Fw_u
example : eP = eP ∨ eP = -eP := primitive_event_eq_pm eP_mem eP_prim w_Fw_u eP_event eP_prim
-- the Lemma T conclusion is not trivial: the event against V0 (F(V0) = 23330 ≥ q) has det ≠ 0
example : det eP V0 ≠ 0 := by unfold det eP V0; norm_num
-- lemmaT_of_dvd: precision 27 ∣ 6561 with u = (5,-1) ∈ Γ'(27, 32), Z = 1, R = 4: F(u) = 9 < 27
example {y : ℤ × ℤ} (hy : InGamma 6561 32 y) (hb : InBox 1 4 y) : det y (5, -1) = 0 :=
  lemmaT_of_dvd (q' := 27) (by norm_num) hy hb (by unfold InGamma; norm_num) (by unfold Fw; norm_num)
example : ∃ c : ℤ, ((10, -2) : ℤ × ℤ) = c • ((5, -1) : ℤ × ℤ) :=
  eq_smul_of_det_eq_zero ⟨0, -1, by norm_num⟩ (by unfold det; norm_num)

-- Side-condition corollary, q = 27, B = 32, Z = 1, R = 4, u = (5,-1): F(u) = 9 < 27, |u_P| = 5 > R.
theorem side_hyps : InGamma 27 32 ((5, -1) : ℤ × ℤ) ∧ Primitive ((5, -1) : ℤ × ℤ) ∧
    Fw 1 4 ((5, -1) : ℤ × ℤ) < (27 : ℤ) ∧ ((4 : ℝ) < |(((5, -1) : ℤ × ℤ).1 : ℝ)| ∨
      (1 : ℝ) < |(((5, -1) : ℤ × ℤ).2 : ℝ)|) := by
  refine ⟨by unfold InGamma; norm_num, ⟨0, -1, by norm_num⟩, by unfold Fw; norm_num, ?_⟩
  left; norm_num
example : ∀ y, ¬ IsEvent 27 32 1 4 y :=
  no_event_of_side side_hyps.1 side_hyps.2.1 side_hyps.2.2.1 side_hyps.2.2.2
-- control: with R = 5 the same u IS an event (so the side condition is what excludes it)
example : IsEvent 27 32 1 5 ((5, -1) : ℤ × ℤ) :=
  ⟨by decide, by unfold InGamma; norm_num, by unfold InBox; norm_num⟩

/-! ## (L2) Lattice -/

example : InGamma 6561 32 ((3 : ℤ) • V0 + (-7 : ℤ) • V1) := inGamma_comb V0_mem V1_mem 3 (-7)
example : det V0 ((2 : ℤ) • V1 - (1 : ℤ) • V0) = 2 * det V0 V1 := det_comb_left V0 V1 1 2
example : det V1 ((2 : ℤ) • V1 - (1 : ℤ) • V0) = 1 * det V0 V1 := det_comb_right V0 V1 1 2
example : InGamma 27 32 V0 := inGamma_of_dvd (by norm_num) V0_mem
-- primitive division: g = 3 = 3^1·1, (g•u) = (-12,-3) ∈ Γ'(27, 32), u = (-4,-1) ∈ Γ'(9) only
theorem div_hyp : InGamma ((3 : ℕ) ^ 3 : ℤ) 32 ((3 : ℤ) • ((-4, -1) : ℤ × ℤ)) := by
  unfold InGamma; norm_num
example : InGamma ((3 : ℕ) ^ (3 - 1) : ℤ) 32 ((-4, -1) : ℤ × ℤ) :=
  inGamma_div Nat.prime_three (e := 1) (g' := 1) (by norm_num) (by norm_num) (by norm_num) div_hyp
example : ¬ InGamma 27 32 ((-4, -1) : ℤ × ℤ) := by unfold InGamma; norm_num
example : Fw 1 1 ((-4, -1) : ℤ × ℤ) < ((3 : ℕ) : ℝ) ^ (3 - 1) :=
  Fw_div_lt Nat.prime_three (g := 3) (e := 1) (g' := 1) (by norm_num) (by norm_num) (by norm_num)
    (by unfold Fw; norm_num)

/-! ## (L3) Hermite / Gauss -/

theorem det_ne : det V0 V1 ≠ 0 := by rw [det_V]; norm_num
example : ∃ c0 c1 : ℤ, IsCoprime c0 c1 ∧ Qw (729 / 2) 1 (c0 • V0 + c1 • V1) ≤
    (2 / Real.sqrt 3) * ((729 / 2) * 1 * |(det V0 V1 : ℝ)|) :=
  hermite_two det_ne (by norm_num) (by norm_num)
example : ∃ c0 c1 : ℤ, IsCoprime c0 c1 ∧ Fw (729 / 2) 1 (c0 • V0 + c1 • V1) ≤
    2 / (3 * (3 : ℝ) ^ ((1 : ℝ) / 4)) * 6561 :=
  gauss_row_bound det_ne (by norm_num) (by norm_num) (by norm_num) rowW_ZRDelta
-- coeff_bound at M = Qw(V0)
example := coeff_bound det_ne (Z := 729 / 2) (R := 1) (M := Qw (729 / 2) 1 V0) (by norm_num) (by norm_num)
  (Qw_nonneg _ _ V0) ((1 : ℤ), (0 : ℤ)) (by simp [wv])
-- Hermite tightness probe: the hexagonal lattice span((2,0),(1,1)) with Z = 1, R = √3 has every
-- primitive vector of Qw ≥ 4 = (2/√3)·(Z·R·Δ) (Δ = 2): constant 2/√3 cannot be lowered.
example : (2 / Real.sqrt 3) * (1 * Real.sqrt 3 * |((det ((2, 0) : ℤ × ℤ) (1, 1) : ℤ) : ℝ)|) = 4 := by
  have h : Real.sqrt 3 ≠ 0 := by positivity
  unfold det; norm_num; field_simp; ring

/-! ## (L4) Theorem C / JB on row W -/

example : |(2 : ℤ)| * |ipe V0 205 (-1)| = |(2 : ℤ)| * |det V0 V1| ∧
    |(2 : ℤ)| * |ipe V1 205 (-1)| = |(1 : ℤ)| * |det V0 V1| :=
  theoremC_identity V0 V1 1 2 2 205 (-1) v_eq
example : ipe V0 205 (-1) = 13122 ∧ ipe V1 205 (-1) = 6561 := by unfold ipe V0 V1; norm_num
example : |((ipe V0 205 (-1) : ℤ) : ℝ)| ≤ Fw (729 / 2) 1 V0 :=
  abs_ipe_le_Fw V0 (by norm_num) (by norm_num)
-- content_mul_dvd_index on row W (F' = 1) ...
example : (2 : ℤ) * 1 ∣ -2 :=
  content_mul_dvd_index (q := 6561) (B := 32) (V0 := V0) (V1 := V1) (c0 := 1) (c1 := 2) (z := 205)
    (r := -1) (by norm_num) V0_mem V1_mem eP_mem (by rw [det_V]; norm_num)
    isCoprime_one_left v_eq (by unfold V0; norm_num) (by unfold V0; norm_num)
    (by unfold V1; norm_num) (by unfold V1; norm_num) isCoprime_one_left
-- ... and on row W' (q = 81, B = 2, I = 4, g = 2, F' = 2: the F' factor is genuinely used)
-- V0' = (792,-234), V1' = (398,-118), e^⊥ = (2,-1), v = 2V1' - V0' = (4,-2)
example : (2 : ℤ) * 2 ∣ -4 :=
  content_mul_dvd_index (q := 81) (B := 2) (V0 := ((792, -234) : ℤ × ℤ))
    (V1 := ((398, -118) : ℤ × ℤ)) (c0 := 1) (c1 := 2) (z := 1) (r := 2) (by norm_num)
    (by unfold InGamma; norm_num) (by unfold InGamma; norm_num) (by unfold InGamma; norm_num)
    (by unfold det; norm_num) isCoprime_one_left (by ext <;> norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)
example := theoremJB (q := 6561) (I := 2) (Fp := 1) (V0 := V0) (V1 := V1) (c0 := 1) (c1 := 2)
    (g := 2) (z := 205) (r := -1) (Z := 729 / 2) (R := 1) (by norm_num) (by norm_num)
    (by rw [det_V]; norm_num) v_eq (by norm_num) (by norm_num) (by norm_num)
-- the JB inequality is not trivial on row W: F(V0) = 23330 vs |c1|F'q = 13122
example : Fw (729 / 2) 1 V0 = 23330 := by unfold Fw V0; norm_num
example := theoremJB_rside (I := 2) (Fp := 1) (v := ((-2, -410) : ℤ × ℤ)) (g := 2) (z := 205)
  (r := -1) (Z := 729 / 2) (R := 1) (by norm_num) (by ext <;> norm_num) (by norm_num)
  (by norm_num) (by norm_num)

/-! ## (L5) Theorem U on row W -/

-- U1 (a)-(c): q=6561, I=2, g=2, j=1, Qb=32/3, R=1, Z=729/2, P0=64, ε=1/11664, θ=31/64,
-- ip = ⟨V0,e⟩ = 13122, v_P = -2, (c0,c1) = (1,2). All seven hypotheses are the row's identities.
example := theoremU1_size (q := 6561) (I := 2) (g := 2) (j := 1) (Qb := 32 / 3) (P0 := 64)
  (Z := 729 / 2) (R := 1) (ε := 1 / 11664) (θ := 31 / 64) (ip := 13122) (vP := -2) (c0 := 1)
  (c1 := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
-- U1 (d): 1/2 is a convergent of 31/64 (1 + ε < 9/2)
example : ∃ n, ((1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) = (31 / 64 : ℝ).convergent n :=
  theoremU1_convergent (31 / 64) (ε := 1 / 11664) (j := 1) isCoprime_one_left (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
example : ∃ n, ((1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) = (31 / 64 : ℝ).convergent n :=
  legendre_step (31 / 64) isCoprime_one_left (by norm_num) (by norm_num)
-- partial-quotient bound with the row's CF data: t = 2, p = 1, t' = 1, α = 31/2, A = 15:
-- |2θ - 1| = 1/32 = 1/(α·2 + 1)  (the CF identity holds exactly)
example := pq_bound (θ := 31 / 64) (t := 2) (p := 1) (t' := 1) (α := 31 / 2) (A := 15)
  (ε := 1 / 11664) (j := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
-- quadratic U1 with the row's (3): s = 1, X = 16/3, L = 16, η = -1/6561, |η| = εX²/L exactly,
-- 3sX/L = 1 (tight: |r| = R), (3s/X)|1+η| = (9/16)(6560/6561) < 1, L = 16 < A + 2 = 17.
example : |(-1 / 6561 : ℝ)| = (1 / 11664) * (16 / 3) ^ 2 / 16 := by norm_num [abs_of_neg]
example := quadratic_U1 (s := 1) (X := 16 / 3) (L := 16) (ε := 1 / 11664)
  (η := -1 / 6561) (A := 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num [abs_of_neg]) (by norm_num) (by norm_num [abs_of_pos]) (by norm_num)

/-! ## (L6) U2 -/

-- two-vector exclusion: q = 27, B = 32, Z = R = 1, v = (5,-1), w = (2,5): F = 6, 7 < 27, det = 27
example : ∀ y, ¬ IsEvent 27 32 1 1 y :=
  two_vector_no_event (v := ((5, -1) : ℤ × ℤ)) (w := ((2, 5) : ℤ × ℤ))
    (by unfold InGamma; norm_num) (by unfold InGamma; norm_num) (by unfold det; norm_num)
    (by unfold Fw; norm_num) (by unfold Fw; norm_num)
example : (3 / 2 + (1 + 0) / (3 / 2)) / 3 < (1 : ℝ) :=
  adjacent_bound (y := 3 / 2) (ε := 0) le_rfl (by norm_num) (by norm_num)
    (by norm_num; have := Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num); linarith)
-- y = 2.5 needs the sharp threshold (3+√5)/2 ≈ 2.618 (outside adjacent_bound_two's y ≤ 2)
example : (5 / 2 + (1 + 0) / (5 / 2)) / 3 < (1 : ℝ) :=
  adjacent_bound (y := 5 / 2) (ε := 0) le_rfl (by norm_num) (by norm_num) (by
    have h : (2 : ℝ) < Real.sqrt 5 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    norm_num; linarith)
example : (2 + (1 + 1 / 2) / 2) / 3 < (1 : ℝ) :=
  adjacent_bound_two (y := 2) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num) le_rfl
example := band_edge_short (X := 16 / 3) (L := 16) (ε := 1 / 11664) (η := -1 / 6561)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_of_neg])
-- h-lemmas on row W: T0 = 0, T1 = -1, Q0 = -2, Q1 = -206, det C = -2 = -I
example : det V0 V1 = 6561 * (0 * V1.2 - (-1) * V0.2) :=
  det_eq_q_mul_detC (B := 32) (by unfold V0; norm_num) (by unfold V1; norm_num)
example : (3 : ℤ) ^ 2 ∣ 3 * 12 - 6 * (-9) := sq_dvd_detC (by norm_num) (by norm_num) (by norm_num)
  (by norm_num)
example : (1 : ℤ) * (Int.gcd (2 * (-1) - 1 * 0) (2 * (-206) - 1 * (-2)) : ℤ) ∣ 0 * (-206) - (-1) * (-2) :=
  h_mul_H_dvd_detC (p := 1) (t := 2) (one_dvd _) (one_dvd _) (one_dvd _) (one_dvd _) isCoprime_one_left
example : Int.gcd (2 * (-1) - 1 * 0) (2 * (-206) - 1 * (-2)) = 2 := by decide
-- H ∣ g ∣ q·H for v = (-2,-410): P = qT - BQ with T = -2
example := H_dvd_g_dvd_qH (q := 6561) (B := 32) (T := -2) (Q := -410) (P := -2) (by norm_num)
example : InGamma 6561 32 eP ↔ (2 : ℤ) ∣ -2 :=
  inGamma_div_iff (u := eP) (v := ((-2, -410) : ℤ × ℤ)) (by norm_num) (by norm_num)
    (by unfold eP; ext <;> norm_num) (by norm_num)
example : ((Int.gcd (-2) (-410) : ℕ) : ℤ) ∣ -2 ↔ Int.gcd (-2) (-410) = Int.gcd (-2) (-410) :=
  g_dvd_T_iff (q := 6561) (B := 32) (by norm_num) (by decide)

-- U2 exact test on row W (positive case): u = e^⊥, v = 2u, T = -2; every event is ∥ u by Lemma T.
theorem rowW_U2 : (∃ y, IsEvent 6561 32 (729 / 2) 1 y ∧ Primitive y) ↔
    ((2 : ℤ) ∣ -2 ∧ |((((-2, -410) : ℤ × ℤ)).1 : ℝ)| ≤ (2 : ℤ) * (1 : ℝ) ∧
      |((((-2, -410) : ℤ × ℤ)).2 : ℝ)| ≤ (2 : ℤ) * (729 / 2 : ℝ)) :=
  U2_exact_test (u := eP) (by norm_num) (by norm_num) (by unfold eP; ext <;> norm_num)
    (by norm_num) (by unfold eP; decide)
    (fun y hy => lemmaT_parallel hy.2.1 hy.2.2 eP_mem eP_prim w_Fw_u) eP_prim
example : ∃ y, IsEvent 6561 32 (729 / 2) 1 y ∧ Primitive y :=
  rowW_U2.mpr ⟨by norm_num, by norm_num, by norm_num⟩

-- U2 exact test (negative, precision-loss case): q = 27, B = 32, Z = 1, R = 4, v = (-12,-3) ∈ Γ'(27),
-- g = 3, u = (-4,-1) ∉ Γ'(27), T = -4, 3 ∤ -4.  `hpar` holds via Lemma T at precision 9
-- (u ∈ Γ'(9, 32), F(u) = 8 < 9).
theorem neg_U2 : (∃ y, IsEvent 27 32 1 4 y ∧ Primitive y) ↔
    ((3 : ℤ) ∣ -4 ∧ |((((-12, -3) : ℤ × ℤ)).1 : ℝ)| ≤ (3 : ℤ) * (4 : ℝ) ∧
      |((((-12, -3) : ℤ × ℤ)).2 : ℝ)| ≤ (3 : ℤ) * (1 : ℝ)) :=
  U2_exact_test (u := ((-4, -1) : ℤ × ℤ)) (by norm_num) (by norm_num) (by ext <;> norm_num)
    (by norm_num) (by decide)
    (fun y hy => eq_smul_of_det_eq_zero ⟨0, -1, by norm_num⟩
      (lemmaT_of_dvd (q' := 9) (by norm_num) hy.2.1 hy.2.2 (by unfold InGamma; norm_num)
        (by unfold Fw; norm_num)))
    ⟨0, -1, by norm_num⟩
example : ¬ ∃ y, IsEvent 27 32 1 4 y ∧ Primitive y := by
  rw [neg_U2]; rintro ⟨h, -, -⟩; norm_num at h

-- U2-red on row W: F' = 1, J' = 1, Qb = 32/3, |c1| = 2, δ = |c1θ - c0| = 1/32 (hb tight)
example := U2_red (Fp := 1) (J := 1) (Qb := 32 / 3) (ε := 1 / 11664) (c1 := 2)
  (δ := 1 / 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num)

end CollatzVerify.EffectiveAudit.Witness

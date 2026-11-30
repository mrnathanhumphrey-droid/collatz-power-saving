import Mathlib.Tactic

/-!
# Level-2 ("effective side") lemmas: common definitions

Integer vectors are pairs `v = (v.1, v.2) = (v_P, v_Q)` in `ℤ × ℤ`.
The event congruence lattice is `Γ'(q, B) = {v | q ∣ v_P + B·v_Q}`
(S side: `q = 3^a`, `B = 2^k`; E side: `q = 2^b`, `B = 3^{A3}`).
An event vector is `y = e^⊥ = (r, -z)` with `|r| ≤ R`, `|z| ≤ Z`.
The weighted ℓ¹ size is `F(v) = Z·|v_P| + R·|v_Q|`.

Sources: L2_CONSOLIDATED_STATE_2026_11_29.md §2–3, REDTEAM_C5_2026_11_29.md §2.3/§4,
L2_LEMMA_B_EV_S2_2026_11_29.md §1, external review, round 1, §1/§4/§5, L2_THEOREM_U_S1_2026_11_30.md §1,
external review, round 2, §1–§5.
-/

namespace CollatzVerify.Effective

/-- `det(x, y) = x_P y_Q − x_Q y_P`. -/
def det (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

/-- Membership in the congruence lattice `Γ'(q, B)`: `q ∣ v_P + B·v_Q`. -/
def InGamma (q B : ℤ) (v : ℤ × ℤ) : Prop := q ∣ v.1 + B * v.2

/-- Weighted ℓ¹ size `F(v) = Z|v_P| + R|v_Q|`. -/
def Fw (Z R : ℝ) (v : ℤ × ℤ) : ℝ := Z * |(v.1 : ℝ)| + R * |(v.2 : ℝ)|

/-- The event box: `|y_P| ≤ R` and `|y_Q| ≤ Z` (for `y = (r, -z)`). -/
def InBox (Z R : ℝ) (y : ℤ × ℤ) : Prop := |(y.1 : ℝ)| ≤ R ∧ |(y.2 : ℝ)| ≤ Z

/-- An event (in `ℤ²` coordinates `y = e^⊥`): a nonzero vector of `Γ'(q, B)` in the box. -/
def IsEvent (q B : ℤ) (Z R : ℝ) (y : ℤ × ℤ) : Prop := y ≠ 0 ∧ InGamma q B y ∧ InBox Z R y

/-- Primitive integer vector. -/
def Primitive (u : ℤ × ℤ) : Prop := IsCoprime u.1 u.2

end CollatzVerify.Effective

import Mathlib.Logic.Equiv.Fin.Basic
import CollatzVerify.Effective3.RatePassages

/-!
# The concrete binary law ν₂,ₙ and the rate D₂(n) ≤ 3·2^{.00000233 n}

Source definition matched: R104 §5.1 ("Binary law"), with p = p₀ = 1/L from R104 §2
(`CollatzVerify.Stopping.pStar = logb 3 2 = 1/log₂3`, see `Effective3.pStar_eq_inv`).
* A word is ω = (ω₀, …, ω_{n−1}) : `Fin n → Bool`; the bit ω_a = `true` is an odd step, of
  probability p, independently, so the weight is π(ω) = ∏_a (p if ω_a, else 1 − p).
  The index a = 0 is the first step.
* s_j = Σ_{a<j} ω_a (`sPre ω j`, ω_a read as 0/1), and
  A(ω) = Σ_{a=0}^{n−1} ω_a·2^a·3^{s_n − s_{a+1}} (`Aw`), a natural number.
* X = −3^{−s_n}·A(ω) mod 2ⁿ (`X2`), where 3^{−s} is the ZMod inverse of 3^s (3 is a unit
  mod 2ⁿ); ν₂,ₙ (`nu2 n`) is the law of X, i.e. the push-forward of π along X.

Results:
* `Aw_append`: A(ωω′) = 3^{s(ω′)}·A(ω) + 2^{|ω|}·A(ω′) (the concatenation identity of §5.1).
* `X2_append`: X(ωω′) = −3^{−s}A(ω) + 2^{|ω|}·(3^{−s}·X(ω′) mod 2^{|ω′|}) in ZMod 2^{|ωω′|},
  s = s(ω); here the product 3^{−s}·X(ω′) is formed in ZMod 2^{|ω′|} and lifted by `.val`.
* `nu2_compat`, `nu2_gen`, `nu2_pre`, `isUnit_Bw`: the hypotheses `hcompat`, `hgen` (with a
  unit B = 3^{−s}) and `hpre` of `Moment.moment_step_a` / `Moment.moment_step_b` for ν = ν₂,
  with Ω = words of length m + 1 − w (the prefix) and the suffix of length w.
* `D4_nu2_mono`: D₂(n) ≤ D₂(n+1) (from `moment_step_a` and J ≥ 0).
* `D2_concrete`: from the two certificate values J₂(27) < 1.61510205289e-6 and D₂(26) ≤ 3,
  D₂(n) ≤ 3·2^{.00000233 n} for every n (`Effective3.D2_rate`).
The certificate values themselves are not formalised.
-/

namespace CollatzVerify.Effective4.Binary

open Finset CollatzVerify.Stopping CollatzVerify.Effective3 CollatzVerify.Effective3.Moment

/-! ### Words, weights, A(ω) and X(ω) -/

/-- Parity words of length n; `true` = odd step. -/
abbrev Word (n : ℕ) : Type := Fin n → Bool

/-- s_j = Σ_{a<j} ω_a. -/
def sPre {n : ℕ} (ω : Word n) (j : ℕ) : ℕ :=
  ∑ a : Fin n, if (a : ℕ) < j then (ω a).toNat else 0

/-- A(ω) = Σ_a ω_a·2^a·3^{s_n − s_{a+1}} (R104 §5.1). -/
def Aw {n : ℕ} (ω : Word n) : ℕ :=
  ∑ a : Fin n, (ω a).toNat * 2 ^ (a : ℕ) * 3 ^ (sPre ω n - sPre ω ((a : ℕ) + 1))

/-- π(ω) = ∏_a (p if ω_a is odd, else 1 − p), p = p* = 1/log₂3. -/
noncomputable def piW {n : ℕ} (ω : Word n) : ℝ :=
  ∏ a : Fin n, if ω a then pStar else 1 - pStar

/-- 3^{−s} in ZMod 2ⁿ: the inverse of 3^s. -/
def inv3 (n s : ℕ) : ZMod (2 ^ n) := ((3 : ZMod (2 ^ n)) ^ s)⁻¹

/-- The initial residue X = −3^{−s_n}·A(ω) mod 2ⁿ of the word ω (R104 §5.1). -/
def X2 {n : ℕ} (ω : Word n) : ZMod (2 ^ n) := -inv3 n (sPre ω n) * (Aw ω : ZMod (2 ^ n))

/-- ν₂,ₙ: the law of X, the push-forward of π along X. -/
noncomputable def nu2 (n : ℕ) (x : ZMod (2 ^ n)) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω : Word n => X2 ω = x), piW ω

/-- The prefix part −3^{−s(ω)}·A(ω), read in ZMod 2^N. -/
def Apre (N : ℕ) {k : ℕ} (ω : Word k) : ZMod (2 ^ N) :=
  -inv3 N (sPre ω k) * (Aw ω : ZMod (2 ^ N))

/-- The multiplier B = 3^{−s(ω)} in ZMod 2^w. -/
def Bw (w : ℕ) {k : ℕ} (ω : Word k) : ZMod (2 ^ w) := inv3 w (sPre ω k)

theorem nu2_isPush (n : ℕ) : IsPush (nu2 n) piW (X2 (n := n)) := fun _ => rfl

theorem nu2_eq (n : ℕ) (x : ZMod (2 ^ n)) :
    nu2 n x = ∑ ω : Word n, if X2 ω = x then piW ω else 0 := by
  unfold nu2; rw [Finset.sum_filter]

/-! ### Prefix sums and the concatenation identity -/

theorem sPre_le {n : ℕ} (ω : Word n) (j : ℕ) : sPre ω j ≤ sPre ω n := by
  unfold sPre
  refine Finset.sum_le_sum fun a _ => ?_
  rw [if_pos a.isLt]
  split_ifs <;> omega

theorem sPre_append_le {k w : ℕ} (ω : Word k) (ω' : Word w) {j : ℕ} (hj : j ≤ k) :
    sPre (Fin.append ω ω') j = sPre ω j := by
  unfold sPre
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  have h0 : (∑ t : Fin w, if k + (t : ℕ) < j then (ω' t).toNat else 0) = 0 :=
    Finset.sum_eq_zero fun t _ => if_neg (by omega)
  rw [h0, add_zero]

theorem sPre_append_add {k w : ℕ} (ω : Word k) (ω' : Word w) (t : ℕ) :
    sPre (Fin.append ω ω') (k + t) = sPre ω k + sPre ω' t := by
  unfold sPre
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd,
    Nat.add_lt_add_iff_left]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  rw [if_pos (show (i : ℕ) < k + t by omega), if_pos hi]

/-- **Concatenation (R104 §5.1).** A(ωω′) = 3^{s(ω′)}·A(ω) + 2^{|ω|}·A(ω′). -/
theorem Aw_append {k w : ℕ} (ω : Word k) (ω' : Word w) :
    Aw (Fin.append ω ω') = 3 ^ sPre ω' w * Aw ω + 2 ^ k * Aw ω' := by
  unfold Aw
  rw [Fin.sum_univ_add, sPre_append_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.append_left, Fin.val_castAdd]
    have hi := i.isLt
    have hle := sPre_le ω ((i : ℕ) + 1)
    rw [sPre_append_le ω ω' (show (i : ℕ) + 1 ≤ k by omega),
      show sPre ω k + sPre ω' w - sPre ω ((i : ℕ) + 1) =
        sPre ω' w + (sPre ω k - sPre ω ((i : ℕ) + 1)) by omega, pow_add]
    ring
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Fin.append_right, Fin.val_natAdd]
    have hle := sPre_le ω' ((t : ℕ) + 1)
    rw [show k + (t : ℕ) + 1 = k + ((t : ℕ) + 1) by ring, sPre_append_add,
      show sPre ω k + sPre ω' w - (sPre ω k + sPre ω' ((t : ℕ) + 1)) =
        sPre ω' w - sPre ω' ((t : ℕ) + 1) by omega, pow_add]
    ring

/-! ### Weights -/

theorem pStar_mem01 : 0 ≤ pStar ∧ pStar ≤ 1 := by
  have h := pStar_mem
  constructor <;> linarith [h.1, h.2]

theorem piW_nonneg {n : ℕ} (ω : Word n) : 0 ≤ piW ω :=
  Finset.prod_nonneg fun a _ => by
    have h := pStar_mem01
    split_ifs <;> linarith [h.1, h.2]

theorem piW_append {k w : ℕ} (ω : Word k) (ω' : Word w) :
    piW (Fin.append ω ω') = piW ω * piW ω' := by
  unfold piW
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Total mass: Σ_ω π(ω) = (p + (1 − p))ⁿ = 1. -/
theorem piW_sum (n : ℕ) : ∑ ω : Word n, piW ω = 1 := by
  unfold piW
  calc ∑ ω : Word n, ∏ a : Fin n, (if ω a then pStar else 1 - pStar)
      = ∏ _a : Fin n, ∑ b : Bool, (if b then pStar else 1 - pStar) :=
        (Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then pStar else 1 - pStar)).symm
    _ = 1 := by simp

/-- Words of length k + w are pairs (prefix of length k, suffix of length w). -/
theorem sum_word_append {k w : ℕ} (g : Word (k + w) → ℝ) :
    ∑ ω'' : Word (k + w), g ω'' = ∑ ω : Word k, ∑ ω' : Word w, g (Fin.append ω ω') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv (α := Bool) k w)
    (fun p => g (Fin.append p.1 p.2)) g (fun _ => rfl)).symm

/-! ### The inverse of 3 mod 2ⁿ -/

theorem isUnit_three (n : ℕ) : IsUnit (3 : ZMod (2 ^ n)) := by
  have h := (ZMod.isUnit_iff_coprime 3 (2 ^ n)).mpr (Nat.Coprime.pow_right n (by norm_num))
  exact_mod_cast h

theorem three_pow_mul_inv3 (n s : ℕ) : (3 : ZMod (2 ^ n)) ^ s * inv3 n s = 1 :=
  ZMod.mul_inv_of_unit _ ((isUnit_three n).pow s)

theorem right_inv_unique {R : Type*} [CommMonoid R] {a y z : R} (hy : a * y = 1)
    (hz : a * z = 1) : y = z :=
  left_inv_eq_right_inv (by rw [mul_comm]; exact hy) hz

theorem inv3_add (n s t : ℕ) : inv3 n (s + t) = inv3 n s * inv3 n t := by
  refine right_inv_unique (three_pow_mul_inv3 n (s + t)) ?_
  rw [pow_add, show (3 : ZMod (2 ^ n)) ^ s * 3 ^ t * (inv3 n s * inv3 n t) =
      (3 ^ s * inv3 n s) * (3 ^ t * inv3 n t) by ring, three_pow_mul_inv3, three_pow_mul_inv3,
    one_mul]

theorem castHom_inv3 {N w : ℕ} (h : 2 ^ w ∣ 2 ^ N) (s : ℕ) :
    ZMod.castHom h (ZMod (2 ^ w)) (inv3 N s) = inv3 w s := by
  refine right_inv_unique (a := (3 : ZMod (2 ^ w)) ^ s) ?_ (three_pow_mul_inv3 w s)
  have := congrArg (ZMod.castHom h (ZMod (2 ^ w))) (three_pow_mul_inv3 N s)
  rw [map_mul, map_pow, map_ofNat, map_one] at this
  exact this

/-- B = 3^{−s} is a unit mod 2^w. -/
theorem isUnit_Bw (w : ℕ) {k : ℕ} (ω : Word k) : IsUnit (Bw w ω) :=
  isUnit_iff_exists_inv.mpr ⟨(3 : ZMod (2 ^ w)) ^ sPre ω k, by
    unfold Bw; rw [mul_comm]; exact three_pow_mul_inv3 w _⟩

theorem castHom_Apre {N k : ℕ} (h : 2 ^ k ∣ 2 ^ N) (ω : Word k) :
    ZMod.castHom h (ZMod (2 ^ k)) (Apre N ω) = X2 ω := by
  unfold Apre X2
  rw [map_mul, map_neg, map_natCast, castHom_inv3]

/-! ### Lifting across moduli and the split of X -/

/-- 2^k·y depends only on y mod 2^w in ZMod 2^{k+w}. -/
theorem two_pow_mul_val (k w : ℕ) (y : ZMod (2 ^ (k + w))) :
    ((2 ^ k : ℕ) : ZMod (2 ^ (k + w))) * y =
      ((2 ^ k : ℕ) : ZMod (2 ^ (k + w))) *
        ((ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_left w k)) (ZMod (2 ^ w)) y).val :
          ZMod (2 ^ (k + w))) := by
  have h0 : ((2 ^ (k + w) : ℕ) : ZMod (2 ^ (k + w))) = 0 := ZMod.natCast_self _
  rw [← val_cast_eq_castHom, ZMod.val_natCast]
  conv_lhs => rw [← ZMod.natCast_zmod_val y]
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  have e : ∀ v : ℕ, 2 ^ k * v = 2 ^ k * (v % 2 ^ w) + 2 ^ (k + w) * (v / 2 ^ w) := fun v => by
    rw [pow_add]; nth_rewrite 1 [← Nat.mod_add_div v (2 ^ w)]; ring
  rw [e y.val, Nat.cast_add, Nat.cast_mul (2 ^ (k + w)), h0, zero_mul, add_zero]

/-- **The split of R104 §5.1.** X(ωω′) = −3^{−s}A(ω) + 2^{|ω|}·(B·X(ω′)), B = 3^{−s(ω)}. -/
theorem X2_append {k w : ℕ} (ω : Word k) (ω' : Word w) :
    X2 (Fin.append ω ω') = Apre (k + w) ω + ((2 ^ k : ℕ) : ZMod (2 ^ (k + w))) *
      ((Bw w ω * X2 ω').val : ZMod (2 ^ (k + w))) := by
  have hc : ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_left w k)) (ZMod (2 ^ w))
      (-(inv3 (k + w) (sPre ω k) * inv3 (k + w) (sPre ω' w) *
        (Aw ω' : ZMod (2 ^ (k + w))))) = Bw w ω * X2 ω' := by
    simp only [map_neg, map_mul, map_natCast, castHom_inv3]
    unfold Bw X2; ring
  rw [← hc, ← two_pow_mul_val]
  unfold X2 Apre
  rw [sPre_append_add, Aw_append, inv3_add]
  have h3 := three_pow_mul_inv3 (k + w) (sPre ω' w)
  push_cast
  linear_combination (-(inv3 (k + w) (sPre ω k)) * (Aw ω : ZMod (2 ^ (k + w)))) * h3

/-- X(ωω′) mod 2^{|ω|} = X(ω). -/
theorem cast_X2_append {k w : ℕ} (ω : Word k) (ω' : Word w) :
    (((X2 (Fin.append ω ω')).val : ℕ) : ZMod (2 ^ k)) = X2 ω := by
  rw [val_cast_eq_castHom (pow_dvd_pow 2 (Nat.le_add_right k w)), X2_append, map_add,
    map_mul, castHom_Apre, map_natCast, ZMod.natCast_self, zero_mul, add_zero]

/-! ### The three hypotheses of the moment recurrence -/

/-- Σ_z [G z = x]·c·ν_w(z) = Σ_{ω′} [G(X ω′) = x]·c·π(ω′). -/
theorem sum_push_comp {w : ℕ} {M : Type*} [DecidableEq M] (G : ZMod (2 ^ w) → M) (x : M)
    (c : ℝ) :
    ∑ z : ZMod (2 ^ w), (if G z = x then c * nu2 w z else 0) =
      ∑ ω' : Word w, if G (X2 ω') = x then c * piW ω' else 0 := by
  have h1 : ∀ z : ZMod (2 ^ w), (if G z = x then c * nu2 w z else 0) =
      ∑ ω' : Word w, if X2 ω' = z then (if G z = x then c * piW ω' else 0) else 0 := by
    intro z
    rw [nu2_eq, Finset.mul_sum]
    by_cases hz : G z = x
    · rw [if_pos hz]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      rw [if_pos hz]
      split_ifs <;> simp
    · rw [if_neg hz]
      symm
      exact Finset.sum_eq_zero fun ω' _ => by rw [if_neg hz, ite_self]
  rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- Compatibility at a general split N = k + w: ν_k is the reduction of ν_{k+w} mod 2^k. -/
theorem nu2_compat_aux (k w : ℕ) :
    IsPush (nu2 k) (nu2 (k + w)) (fun x => ((x.val : ℕ) : ZMod (2 ^ k))) := by
  intro y
  rw [Finset.sum_filter]
  have h1 : ∀ x : ZMod (2 ^ (k + w)),
      (if ((x.val : ℕ) : ZMod (2 ^ k)) = y then nu2 (k + w) x else 0) =
        ∑ ω'' : Word (k + w), if X2 ω'' = x then
          (if ((x.val : ℕ) : ZMod (2 ^ k)) = y then piW ω'' else 0) else 0 := by
    intro x
    rw [nu2_eq]
    by_cases hx : ((x.val : ℕ) : ZMod (2 ^ k)) = y
    · rw [if_pos hx]
      exact Finset.sum_congr rfl fun ω'' _ => by rw [if_pos hx]
    · rw [if_neg hx]
      symm
      exact Finset.sum_eq_zero fun ω'' _ => by rw [if_neg hx, ite_self]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sum_word_append, nu2_eq]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [cast_X2_append, piW_append]
  by_cases hω : X2 ω = y
  · simp only [if_pos hω]
    rw [← Finset.mul_sum, piW_sum, mul_one]
  · simp only [if_neg hω, Finset.sum_const_zero]

/-- Generation at a general split N = k + w. -/
theorem nu2_gen_aux (k w : ℕ) :
    IsPush (nu2 (k + w)) (fun p : Word k × ZMod (2 ^ w) => piW p.1 * nu2 w p.2)
      (fun p => Apre (k + w) p.1 + ((2 ^ k : ℕ) : ZMod (2 ^ (k + w))) *
        ((Bw w p.1 * p.2).val : ZMod (2 ^ (k + w)))) := by
  intro x
  rw [nu2_eq, sum_word_append, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [X2_append, piW_append]
  exact (sum_push_comp (fun z : ZMod (2 ^ w) => Apre (k + w) ω +
    ((2 ^ k : ℕ) : ZMod (2 ^ (k + w))) * ((Bw w ω * z).val : ZMod (2 ^ (k + w)))) x
    (piW ω)).symm

/-- **`hcompat`** of `Moment.moment_step_a` / `moment_step_b` for ν₂. -/
theorem nu2_compat (m : ℕ) :
    IsPush (nu2 m) (nu2 (m + 1)) (fun x => ((x.val : ℕ) : ZMod (2 ^ m))) :=
  nu2_compat_aux m 1

/-- **`hgen`** of `Moment.moment_step_b` for ν₂: Ω = words of length m + 1 − w,
A = −3^{−s}A(ω) in ZMod 2^{m+1}, B = 3^{−s} (a unit by `isUnit_Bw`). -/
theorem nu2_gen (m w : ℕ) (hwm : w ≤ m + 1) :
    IsPush (nu2 (m + 1)) (fun p : Word (m + 1 - w) × ZMod (2 ^ w) => piW p.1 * nu2 w p.2)
      (fun p => Apre (m + 1) p.1 + ((2 ^ (m + 1 - w) : ℕ) : ZMod (2 ^ (m + 1))) *
        ((Bw w p.1 * p.2).val : ZMod (2 ^ (m + 1)))) := by
  have key : ∀ N k : ℕ, N = k + w →
      IsPush (nu2 N) (fun p : Word k × ZMod (2 ^ w) => piW p.1 * nu2 w p.2)
        (fun p => Apre N p.1 + ((2 ^ k : ℕ) : ZMod (2 ^ N)) *
          ((Bw w p.1 * p.2).val : ZMod (2 ^ N))) := by
    intro N k hN
    subst hN
    exact nu2_gen_aux k w
  exact key (m + 1) (m + 1 - w) (by omega)

/-- **`hpre`** of `Moment.moment_step_b` for ν₂: A mod 2^k has law ν_k. -/
theorem nu2_pre (N k : ℕ) (h : k ≤ N) :
    IsPush (nu2 k) piW (fun ω : Word k => (((Apre N ω).val : ℕ) : ZMod (2 ^ k))) := by
  have e : ∀ ω : Word k, (((Apre N ω).val : ℕ) : ZMod (2 ^ k)) = X2 ω := fun ω => by
    rw [val_cast_eq_castHom (pow_dvd_pow 2 h), castHom_Apre]
  intro y
  simp only [e]
  rfl

/-! ### Monotonicity and the rate -/

theorem J4_nonneg {N : ℕ} [NeZero N] (q : ℕ) (ν : ZMod N → ℝ) : 0 ≤ J4 q ν :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem D4_nonneg {N : ℕ} [NeZero N] (ν : ZMod N → ℝ) : 0 ≤ D4 ν :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- D₂(n) ≤ D₂(n+1): J₂(n+1) = D₂(n+1) − D₂(n) ≥ 0. -/
theorem D4_nu2_le_succ (n : ℕ) : D4 (nu2 n) ≤ D4 (nu2 (n + 1)) := by
  have h := moment_step_a 2 nu2 n (nu2_compat n)
  have h0 := J4_nonneg 2 (nu2 (n + 1))
  linarith

theorem D4_nu2_mono : Monotone (fun n => D4 (nu2 n)) :=
  monotone_nat_of_le_succ D4_nu2_le_succ

/-- **The recurrence for ν₂ (R104 Lemma 1, w = 27).**
D₂(n) ≤ D₂(n−1) + J₂(27)·D₂(n−27) for n ≥ 27. -/
theorem D4_nu2_rec (n : ℕ) (hn : 27 ≤ n) :
    D4 (nu2 n) ≤ D4 (nu2 (n - 1)) + J4 2 (nu2 27) * D4 (nu2 (n - 27)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := moment_step_b 2 nu2 m 27 (by norm_num) (by omega) (nu2_compat m) piW piW_nonneg
    (Apre (m + 1)) (Bw 27) (isUnit_Bw 27) (nu2_gen m 27 (by omega))
    (nu2_pre (m + 1) (m + 1 - 27) (by omega))
  rwa [Nat.add_sub_cancel]

/-- **D₂ rate for the concrete binary law (R104 §§4–5).** Given only the two certificate
values J₂(27) < 1.61510205289e-6 and D₂(26) ≤ 3, D₂(n) ≤ 3·2^{.00000233 n} for every n. -/
theorem D2_concrete (hJ : J4 2 (nu2 27) < 1.61510205289e-6) (hb : D4 (nu2 26) ≤ 3) :
    ∀ n : ℕ, D4 (nu2 n) ≤ 3 * (2 : ℝ) ^ (0.00000233 * (n : ℝ)) :=
  D2_rate (fun n => D4 (nu2 n)) (J4 2 (nu2 27)) (J4_nonneg _ _) hJ (fun _ => D4_nonneg _)
    (fun n hn => (D4_nu2_mono (show n ≤ 26 by omega)).trans hb) D4_nu2_rec

end CollatzVerify.Effective4.Binary

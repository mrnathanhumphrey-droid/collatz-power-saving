import CollatzVerify.Effective4.TernaryLaw
import CollatzVerify.Stopping.Terras

/-!
# The recurrences of the binary and ternary laws

Source: R104 §5.1 (4) and R104 §5.2 (5). The certificate code computes J₂(27) and J₃(25) from
these recurrences, not from the push-forward definitions; this file proves that the Lean laws
`Binary.nu2` and `Ternary.nu3` satisfy them, with p = p* = 1/log₂3 (`Stopping.pStar`).

Binary law, R104 §5.1 (4). For every n and every a (no bound a < 2ⁿ is needed),
* `Binary.nu2_rec_even`: ν₂,ₙ₊₁(2a) = (1 − p)·ν₂,ₙ(a);
* `Binary.nu2_rec_odd`: ν₂,ₙ₊₁(2a+1) = p·ν₂,ₙ((3a+2) mod 2ⁿ).
The first bit of a word fixes X mod 2 (`X2_cons_false`, `X2_cons_true`): an even start 2a has
next value a, an odd start 2a + 1 has next value 3a + 2.

Binary closed form. `oddSteps n x` = o_n(x.val), the number of odd steps among the first n
iterates of the shortcut map T (`Stopping.T`, `Stopping.o`) from the representative x.val. It is
the same for every natural representative r of x (`oddSteps_rep`, from the parity shift).
* `Binary.nu2_closed`: ν₂,ₙ(x) = p^{oddSteps n x}·(1 − p)^{n − oddSteps n x}.

Ternary law, R104 §5.2 (5). With b_j(x) = ν₃,ⱼ₋₁((x − 1)/3) if x ≡ 1 mod 3 and 0 otherwise
(`bj`; (x − 1)/3 is (x.val − 1)/3 read mod 3^{j−1}),
* `Ternary.nu3_rec`: ν₃,ⱼ(y) = p·b_j(2y) + (1 − p)·ν₃,ⱼ(2y) for j ≥ 1.
The proof conditions on the first unit u₀ = 2^{−G₁}: its law μ satisfies
μ(u) = p·[u = 2⁻¹] + (1 − p)·μ(2u) (`mu1_step`, the geometric waiting time restarts), and
X = u₀·(1 + 3X′) (`Xu_cons`).

Fourier form of (5). With φₙ = ν̂₃,ₙ in the normalisation of `Moment.fhat`,
* `Ternary.fhat_nu3_two_mul`: φₙ(2t) = (1 − p)·φₙ(t) + p·e(t/3ⁿ)·φₙ₋₁(t mod 3ⁿ⁻¹) (n ≥ 1);
* `Ternary.fhat_nu3_pow`: fₙ(i) = (1 − p)·fₙ(i−1) + p·e(2^{i−1}/3ⁿ)·fₙ₋₁(i−1) for n, i ≥ 1,
  where fₙ(i) = φₙ(2^i).
-/

/-! ## The binary law -/

namespace CollatzVerify.Effective4.Binary

open Finset CollatzVerify.Stopping CollatzVerify.Effective3 CollatzVerify.Effective3.Moment

/-- The word of length one with letter b. -/
def w1 (b : Bool) : Word 1 := fun _ => b

theorem sum_word_one (f : Word 1 → ℝ) : ∑ ω : Word 1, f ω = f (w1 false) + f (w1 true) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (w1 b))
    (fun ω => congrArg f (funext fun i => show ω i = ω default from
      congrArg ω (Subsingleton.elim i default))), Fintype.sum_bool, add_comm]

theorem sPre_w1 (b : Bool) : sPre (w1 b) 1 = b.toNat := by
  simp [sPre, w1]

theorem Aw_w1 (b : Bool) : Aw (w1 b) = b.toNat := by
  simp [Aw, w1]

theorem piW_w1_false : piW (w1 false) = 1 - pStar := by
  simp [piW, w1]

theorem piW_w1_true : piW (w1 true) = pStar := by
  simp [piW, w1]

/-- An even first step: X(0ω′) = 2·X(ω′) in ZMod 2^{1+n}. -/
theorem X2_cons_false {n : ℕ} (ω' : Word n) :
    X2 (Fin.append (w1 false) ω') = ((2 * (X2 ω').val : ℕ) : ZMod (2 ^ (1 + n))) := by
  have hb : Bw n (w1 false) = 1 := by
    unfold Bw
    rw [sPre_w1]
    exact right_inv_unique (three_pow_mul_inv3 n 0) (by simp)
  rw [X2_append, hb, one_mul]
  unfold Apre
  rw [Aw_w1, Bool.toNat_false]
  push_cast
  ring

/-- An odd first step: 3·X(1ω′) = 2·(3·(3⁻¹X(ω′))) − 1 in ZMod 2^{1+n}. -/
theorem X2_cons_true {n : ℕ} (ω' : Word n) :
    3 * X2 (Fin.append (w1 true) ω') =
      ((2 * (3 * (Bw n (w1 true) * X2 ω').val) : ℕ) : ZMod (2 ^ (1 + n))) - 1 := by
  rw [X2_append]
  unfold Apre
  rw [Aw_w1, sPre_w1, Bool.toNat_true]
  have h3 := three_pow_mul_inv3 (1 + n) 1
  rw [pow_one] at h3
  push_cast
  linear_combination (-1 : ZMod (2 ^ (1 + n))) * h3

theorem cast_two_mul_iff (n u v : ℕ) :
    ((2 * u : ℕ) : ZMod (2 ^ (1 + n))) = ((2 * v : ℕ) : ZMod (2 ^ (1 + n))) ↔
      (u : ZMod (2 ^ n)) = v := by
  rw [ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff', pow_add, pow_one,
    Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (by norm_num) h, fun h => by rw [h]⟩

theorem mod_two_of_cast_eq {N : ℕ} (hN : 1 ≤ N) {c d : ℕ}
    (h : (c : ZMod (2 ^ N)) = d) : c % 2 = d % 2 := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have h2 : 2 ∣ 2 ^ N := dvd_pow_self 2 (by omega)
  rw [← Nat.mod_mod_of_dvd c h2, h, Nat.mod_mod_of_dvd d h2]

/-- Splitting off the first letter: ν₂,₁₊ₙ(x) = (1 − p)·Σ[X(0ω′) = x]π(ω′) +
p·Σ[X(1ω′) = x]π(ω′). -/
theorem nu2_one_add (n : ℕ) (x : ZMod (2 ^ (1 + n))) :
    nu2 (1 + n) x =
      (1 - pStar) * ∑ ω' : Word n, (if X2 (Fin.append (w1 false) ω') = x then piW ω' else 0) +
      pStar * ∑ ω' : Word n, (if X2 (Fin.append (w1 true) ω') = x then piW ω' else 0) := by
  rw [nu2_eq, sum_word_append, sum_word_one]
  simp only [piW_append, piW_w1_false, piW_w1_true, Finset.mul_sum, mul_ite, mul_zero]

theorem nu2_even_core (n a : ℕ) :
    nu2 (1 + n) ((2 * a : ℕ) : ZMod (2 ^ (1 + n))) = (1 - pStar) * nu2 n (a : ZMod (2 ^ n)) := by
  have h1 : ∀ ω' : Word n,
      ¬ X2 (Fin.append (w1 true) ω') = ((2 * a : ℕ) : ZMod (2 ^ (1 + n))) := by
    intro ω' h
    have h3 : 3 * X2 (Fin.append (w1 true) ω') = 3 * ((2 * a : ℕ) : ZMod (2 ^ (1 + n))) := by
      rw [h]
    rw [X2_cons_true, sub_eq_iff_eq_add] at h3
    have h4 : ((2 * (3 * (Bw n (w1 true) * X2 ω').val) : ℕ) : ZMod (2 ^ (1 + n))) =
        ((6 * a + 1 : ℕ) : ZMod (2 ^ (1 + n))) := by
      rw [h3]; push_cast; ring
    have := mod_two_of_cast_eq (by omega) h4
    omega
  have h0 : ∀ ω' : Word n,
      X2 (Fin.append (w1 false) ω') = ((2 * a : ℕ) : ZMod (2 ^ (1 + n))) ↔
        X2 ω' = (a : ZMod (2 ^ n)) := by
    intro ω'
    rw [X2_cons_false, cast_two_mul_iff, ZMod.natCast_zmod_val]
  rw [nu2_one_add, nu2_eq]
  simp only [h0, h1, if_false, Finset.sum_const_zero, mul_zero, add_zero]

theorem nu2_odd_core (n a : ℕ) :
    nu2 (1 + n) ((2 * a + 1 : ℕ) : ZMod (2 ^ (1 + n))) =
      pStar * nu2 n ((3 * a + 2 : ℕ) : ZMod (2 ^ n)) := by
  have h0 : ∀ ω' : Word n,
      ¬ X2 (Fin.append (w1 false) ω') = ((2 * a + 1 : ℕ) : ZMod (2 ^ (1 + n))) := by
    intro ω' h
    rw [X2_cons_false] at h
    have := mod_two_of_cast_eq (by omega) h
    omega
  have h31 : (3 : ZMod (2 ^ n)) * inv3 n 1 = 1 := by
    have h := three_pow_mul_inv3 n 1; rwa [pow_one] at h
  have h1 : ∀ ω' : Word n,
      X2 (Fin.append (w1 true) ω') = ((2 * a + 1 : ℕ) : ZMod (2 ^ (1 + n))) ↔
        X2 ω' = ((3 * a + 2 : ℕ) : ZMod (2 ^ n)) := by
    intro ω'
    have e1 : X2 (Fin.append (w1 true) ω') = ((2 * a + 1 : ℕ) : ZMod (2 ^ (1 + n))) ↔
        3 * X2 (Fin.append (w1 true) ω') = 3 * ((2 * a + 1 : ℕ) : ZMod (2 ^ (1 + n))) :=
      ⟨fun h => by rw [h], fun h => (isUnit_three (1 + n)).mul_left_cancel h⟩
    have e2 : 3 * ((2 * a + 1 : ℕ) : ZMod (2 ^ (1 + n))) + 1 =
        ((2 * (3 * a + 2) : ℕ) : ZMod (2 ^ (1 + n))) := by
      push_cast; ring
    rw [e1, X2_cons_true, sub_eq_iff_eq_add, e2, cast_two_mul_iff, Nat.cast_mul,
      ZMod.natCast_zmod_val, Nat.cast_ofNat]
    unfold Bw
    rw [sPre_w1, Bool.toNat_true, ← mul_assoc]
    rw [h31, one_mul]
  rw [nu2_one_add, nu2_eq]
  simp only [h0, h1, if_false, Finset.sum_const_zero, mul_zero, zero_add]

/-- **Binary recurrence, even start (R104 §5.1 (4)).** ν₂,ₙ₊₁(2a) = (1 − p)·ν₂,ₙ(a). -/
theorem nu2_rec_even (n a : ℕ) :
    nu2 (n + 1) ((2 * a : ℕ) : ZMod (2 ^ (n + 1))) = (1 - pStar) * nu2 n (a : ZMod (2 ^ n)) := by
  have h := nu2_even_core n a
  rwa [Nat.add_comm 1 n] at h

/-- **Binary recurrence, odd start (R104 §5.1 (4)).**
ν₂,ₙ₊₁(2a + 1) = p·ν₂,ₙ((3a + 2) mod 2ⁿ). -/
theorem nu2_rec_odd (n a : ℕ) :
    nu2 (n + 1) ((2 * a + 1 : ℕ) : ZMod (2 ^ (n + 1))) =
      pStar * nu2 n (((3 * a + 2) % 2 ^ n : ℕ) : ZMod (2 ^ n)) := by
  rw [ZMod.natCast_mod]
  have h := nu2_odd_core n a
  rwa [Nat.add_comm 1 n] at h

/-! ### The closed form -/

/-- o_{t+1}(r) = (r mod 2) + o_t(T r): the first step, then the rest. -/
theorem o_succ_head (t r : ℕ) : o (t + 1) r = r % 2 + o t (T r) := by
  unfold o
  rw [Finset.sum_range_succ', add_comm]
  congr 1

/-- o_n(r) depends only on r mod 2ⁿ (the parity shift of `Stopping`). -/
theorem o_mod (n r : ℕ) : o n r = o n (r % 2 ^ n) := by
  unfold o
  refine Finset.sum_congr rfl fun i hi => ?_
  conv_lhs => rw [← Nat.mod_add_div r (2 ^ n)]
  exact terras_shift_parity n (r % 2 ^ n) (r / 2 ^ n) i (Finset.mem_range.mp hi)

/-- The number of odd steps among the first n shortcut steps from x (any representative). -/
def oddSteps (n : ℕ) (x : ZMod (2 ^ n)) : ℕ := o n x.val

/-- `oddSteps` is well defined mod 2ⁿ: every natural representative gives the same count. -/
theorem oddSteps_rep (n r : ℕ) (x : ZMod (2 ^ n)) (h : (r : ZMod (2 ^ n)) = x) :
    o n r = oddSteps n x := by
  unfold oddSteps
  rw [← h, ZMod.val_natCast, ← o_mod]

theorem nu2_closed_nat (n r : ℕ) :
    nu2 n (r : ZMod (2 ^ n)) = pStar ^ o n r * (1 - pStar) ^ (n - o n r) := by
  induction n generalizing r with
  | zero =>
    have hall : ∀ ω : Word 0, X2 ω = (r : ZMod (2 ^ 0)) := fun ω =>
      ZMod.val_injective _ (by
        have h1 := ZMod.val_lt (X2 ω)
        have h2 := ZMod.val_lt (r : ZMod (2 ^ 0))
        simp only [pow_zero] at h1 h2
        omega)
    rw [nu2_eq]
    simp only [hall, if_true]
    rw [piW_sum]
    simp [o]
  | succ n ih =>
    rcases Nat.even_or_odd' r with ⟨a, rfl | rfl⟩
    · have hT : T (2 * a) = a := by unfold T; split_ifs <;> omega
      have hle := o_le n a
      rw [nu2_rec_even, ih, o_succ_head, hT, show 2 * a % 2 = 0 by omega, zero_add,
        show n + 1 - o n a = (n - o n a) + 1 by omega, pow_succ]
      ring
    · have hT : T (2 * a + 1) = 3 * a + 2 := by unfold T; split_ifs <;> omega
      have hle := o_le n (3 * a + 2)
      rw [nu2_rec_odd, ZMod.natCast_mod, ih, o_succ_head, hT, show (2 * a + 1) % 2 = 1 by omega,
        show n + 1 - (1 + o n (3 * a + 2)) = n - o n (3 * a + 2) by omega, pow_add, pow_one]
      ring

/-- **Binary closed form (R104 §5.1 (4), iterated).**
ν₂,ₙ(x) = p^{oddSteps n x}·(1 − p)^{n − oddSteps n x}. -/
theorem nu2_closed (n : ℕ) (x : ZMod (2 ^ n)) :
    nu2 n x = pStar ^ oddSteps n x * (1 - pStar) ^ (n - oddSteps n x) := by
  have h := nu2_closed_nat n x.val
  rwa [ZMod.natCast_zmod_val] at h

end CollatzVerify.Effective4.Binary

/-! ## The ternary law -/

namespace CollatzVerify.Effective4.Ternary

open Finset CollatzVerify.Stopping CollatzVerify.Effective3 CollatzVerify.Effective3.Moment

theorem twoU_val (n : ℕ) : ((twoU n : Un n) : ZMod (3 ^ n)) = 2 := by
  rw [twoU, ZMod.coe_unitOfCoprime]
  norm_num

theorem inv2_one_inv (n : ℕ) : (((inv2 n 1)⁻¹ : Un n) : ZMod (3 ^ n)) = 2 := by
  rw [inv2, pow_one, inv_inv, twoU_val]

/-- **Memorylessness.** μ(u) = p·[u = 2⁻¹] + (1 − p)·μ(2u): either G = 1, or G − 1 is again
geometric. -/
theorem mu1_step (n : ℕ) (u : Un n) :
    mu1 n u = pStar * (if inv2 n 1 = u then 1 else 0) + (1 - pStar) * mu1 n (twoU n * u) := by
  have hs : Summable (fun g : ℕ => if inv2 n (g + 1) = u then geomW g else 0) :=
    summable_ind _
  have e : ∀ g : ℕ, (if inv2 n (g + 1 + 1) = u then geomW (g + 1) else 0) =
      (1 - pStar) * (if inv2 n (g + 1) = twoU n * u then geomW g else 0) := by
    intro g
    have hiff : inv2 n (g + 1 + 1) = u ↔ inv2 n (g + 1) = twoU n * u := by
      unfold inv2
      rw [pow_succ _ (g + 1), mul_inv_eq_iff_eq_mul, mul_comm u]
    rw [if_congr hiff rfl rfl]
    unfold geomW
    split_ifs <;> ring
  unfold mu1
  rw [hs.tsum_eq_zero_add]
  rw [tsum_congr e, tsum_mul_left]
  congr 1
  simp only [zero_add, geomW, pow_zero, mul_one]
  split_ifs <;> simp

/-- The tuple of length one with entry u₀. -/
def t1 {N : ℕ} (u0 : Un N) : Fin 1 → Un N := fun _ => u0

theorem sum_tuple_one {N : ℕ} (f : (Fin 1 → Un N) → ℝ) :
    ∑ a : Fin 1 → Un N, f a = ∑ u0 : Un N, f (t1 u0) :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Un N)) f (fun u0 => f (t1 u0))
    (fun a => congrArg f (funext fun i => show a i = a default from
      congrArg a (Subsingleton.elim i default)))

theorem piU_t1 {N : ℕ} (u0 : Un N) : piU (t1 u0) = mu1 N u0 := by
  simp [piU, t1]

/-- X(u₀u′) = u₀·(1 + 3·X(u′)). -/
theorem Xu_cons {N m : ℕ} (u0 : Un N) (b : Fin m → Un N) :
    Xu (vals (Fin.append (t1 u0) b)) = (u0 : ZMod (3 ^ N)) * (1 + 3 * Xu (vals b)) := by
  have hx : Xu (vals (t1 u0)) = (u0 : ZMod (3 ^ N)) := by simp [Xu, pPre, vals, t1]
  have hp : pPre (vals (t1 u0)) 1 = (u0 : ZMod (3 ^ N)) := by simp [pPre, vals, t1]
  rw [vals_append, Xu_append, hx, hp]
  ring

/-- R(z) = Pr(1 + 3·X′ = z), X′ built from the remaining m units at level 1 + m. -/
noncomputable def Rm (m : ℕ) (z : ZMod (3 ^ (1 + m))) : ℝ :=
  ∑ b : Fin m → Un (1 + m), if 1 + 3 * Xu (vals b) = z then piU b else 0

/-- ν₃,₁₊ₘ(x) = Σ_{u₀} μ(u₀)·R(u₀⁻¹x). -/
theorem nu3_split (m : ℕ) (x : ZMod (3 ^ (1 + m))) :
    nu3 (1 + m) x = ∑ u0 : Un (1 + m), mu1 (1 + m) u0 * Rm m (((u0⁻¹ : Un (1 + m)) :
      ZMod (3 ^ (1 + m))) * x) := by
  rw [nu3_eq, sum_tuple_append, sum_tuple_one]
  refine Finset.sum_congr rfl fun u0 _ => ?_
  unfold Rm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Xu_cons, piU_append, piU_t1]
  by_cases h : (u0 : ZMod (3 ^ (1 + m))) * (1 + 3 * Xu (vals b)) = x
  · have h' : 1 + 3 * Xu (vals b) = ((u0⁻¹ : Un (1 + m)) : ZMod (3 ^ (1 + m))) * x := by
      rw [← h, Units.inv_mul_cancel_left]
    rw [if_pos h, if_pos h']
  · have h' : ¬ 1 + 3 * Xu (vals b) = ((u0⁻¹ : Un (1 + m)) : ZMod (3 ^ (1 + m))) * x := by
      intro h'; exact h (by rw [h', Units.mul_inv_cancel_left])
    rw [if_neg h, if_neg h', mul_zero]

/-- (5) before b_j is evaluated: ν₃,₁₊ₘ(x) = p·R(2x) + (1 − p)·ν₃,₁₊ₘ(2x). -/
theorem nu3_twoStep (m : ℕ) (x : ZMod (3 ^ (1 + m))) :
    nu3 (1 + m) x = pStar * Rm m (2 * x) + (1 - pStar) * nu3 (1 + m) (2 * x) := by
  have h1 : ∀ u0 : Un (1 + m), mu1 (1 + m) u0 * Rm m (((u0⁻¹ : Un (1 + m)) :
      ZMod (3 ^ (1 + m))) * x) =
      pStar * (if inv2 (1 + m) 1 = u0 then Rm m (((u0⁻¹ : Un (1 + m)) :
        ZMod (3 ^ (1 + m))) * x) else 0) +
      (1 - pStar) * (mu1 (1 + m) (twoU (1 + m) * u0) * Rm m (((u0⁻¹ : Un (1 + m)) :
        ZMod (3 ^ (1 + m))) * x)) := by
    intro u0
    rw [mu1_step (1 + m) u0]
    split_ifs <;> ring
  rw [nu3_split m x, nu3_split m (2 * x), Finset.sum_congr rfl fun u0 _ => h1 u0,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ _), inv2_one_inv]
  congr 2
  refine Fintype.sum_equiv (Equiv.mulLeft (twoU (1 + m))) _ _ fun u0 => ?_
  simp only [Equiv.coe_mulLeft]
  congr 2
  rw [← twoU_val (1 + m), mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

/-- Reduction ZMod 3^{1+m} → ZMod 3^m. -/
def red1 (m : ℕ) : ZMod (3 ^ (1 + m)) →+* ZMod (3 ^ m) :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.le_add_left m 1)) (ZMod (3 ^ m))

/-- 1 + 3W = z in ZMod 3^{1+m} iff z ≡ 1 mod 3 and W ≡ (z − 1)/3 mod 3^m. -/
theorem one_add_three_mul_iff (m : ℕ) (W z : ZMod (3 ^ (1 + m))) :
    1 + 3 * W = z ↔ z.val % 3 = 1 ∧ red1 m W = (((z.val - 1) / 3 : ℕ) : ZMod (3 ^ m)) := by
  have e := three_pow_mul_val 1 m W
  have hz : z.val < 3 * 3 ^ m := (ZMod.val_lt z).trans_eq (by rw [pow_add, pow_one])
  have hv := ZMod.val_lt (red1 m W)
  have h1 : 1 + 3 * W = ((1 + 3 * (red1 m W).val : ℕ) : ZMod (3 ^ (1 + m))) := by
    unfold red1
    push_cast at e ⊢
    linear_combination e
  have hlt : 1 + 3 * (red1 m W).val < 3 ^ (1 + m) :=
    lt_of_lt_of_eq (by omega : 1 + 3 * (red1 m W).val < 3 * 3 ^ m) (by rw [pow_add, pow_one])
  rw [h1]
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt] at hval
    refine ⟨by omega, ?_⟩
    rw [← ZMod.natCast_zmod_val (red1 m W)]
    congr 1
    omega
  · rintro ⟨h3, h4⟩
    have h5 : (red1 m W).val = (z.val - 1) / 3 := by
      rw [h4, ZMod.val_natCast_of_lt (by omega)]
    rw [← ZMod.natCast_zmod_val z]
    congr 1
    omega

/-- b_j(x) = ν₃,ⱼ₋₁((x − 1)/3) if x ≡ 1 mod 3, else 0 (R104 §5.2 (5)). -/
noncomputable def bj (j : ℕ) (x : ZMod (3 ^ j)) : ℝ :=
  if x.val % 3 = 1 then nu3 (j - 1) (((x.val - 1) / 3 : ℕ) : ZMod (3 ^ (j - 1))) else 0

theorem nu3_natCast_congr {k k' : ℕ} (h : k = k') (c : ℕ) :
    nu3 k (c : ZMod (3 ^ k)) = nu3 k' (c : ZMod (3 ^ k')) := by
  subst h; rfl

theorem Rm_eq (m : ℕ) (z : ZMod (3 ^ (1 + m))) : Rm m z = bj (1 + m) z := by
  have hm : m ≤ 1 + m := Nat.le_add_left m 1
  unfold Rm bj
  by_cases h : z.val % 3 = 1
  · have e1 : ∀ b : Fin m → Un (1 + m), (if 1 + 3 * Xu (vals b) = z then piU b else 0) =
        (if Xu (vals (fun j => redU m hm (b j))) =
          (((z.val - 1) / 3 : ℕ) : ZMod (3 ^ m)) then (1 : ℝ) else 0) * piU b := by
      intro b
      have hr : red1 m (Xu (vals b)) = Xu (vals (fun j => redU m hm (b j))) := by
        rw [red1, map_Xu]; rfl
      by_cases h2 : Xu (vals (fun j => redU m hm (b j))) = (((z.val - 1) / 3 : ℕ) :
        ZMod (3 ^ m)) <;> simp [one_add_three_mul_iff, hr, h, h2]
    rw [Finset.sum_congr rfl fun b _ => e1 b, if_pos h,
      sum_redU hm (fun b' : Fin m → Un m => if Xu (vals b') =
        (((z.val - 1) / 3 : ℕ) : ZMod (3 ^ m)) then (1 : ℝ) else 0), ← nu3_eq']
    exact nu3_natCast_congr (by omega) _
  · have e0 : ∀ b : Fin m → Un (1 + m), (if 1 + 3 * Xu (vals b) = z then piU b else 0) = 0 := by
      intro b
      simp [one_add_three_mul_iff, h]
    rw [Finset.sum_congr rfl fun b _ => e0 b, if_neg h, Finset.sum_const_zero]

/-- **Ternary recurrence (R104 §5.2 (5)).** For j ≥ 1 and y mod 3^j,
ν₃,ⱼ(y) = p·b_j(2y) + (1 − p)·ν₃,ⱼ(2y). -/
theorem nu3_rec (j : ℕ) (hj : 1 ≤ j) (y : ZMod (3 ^ j)) :
    nu3 j y = pStar * bj j (2 * y) + (1 - pStar) * nu3 j (2 * y) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = 1 + m := ⟨j - 1, by omega⟩
  rw [nu3_twoStep, Rm_eq]

/-! ### The Fourier form of (5) -/

/-- e(3Wt / 3^{1+m}) = e((W mod 3^m)(t mod 3^m) / 3^m). -/
theorem psi_three_mul (m : ℕ) (W t : ZMod (3 ^ (1 + m))) :
    (ZMod.stdAddChar (3 * W * t) : ℂ) =
      ZMod.stdAddChar (((W.val : ℕ) : ZMod (3 ^ m)) * ((t.val : ℕ) : ZMod (3 ^ m))) := by
  have h : 3 * W * t = ((3 * (W.val * t.val) : ℕ) : ZMod (3 ^ (1 + m))) := by
    rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      Nat.cast_ofNat]
    ring
  rw [h, ← Nat.cast_mul, psi_scale (N := 3 ^ (1 + m)) (M := 3 ^ m) 3 (by norm_num)
    (by rw [pow_add, pow_one])]

/-- Σ_y g(2y) = Σ_z g(z) on ZMod 3ⁿ (2 is a unit). -/
theorem sum_two_mul {n : ℕ} (g : ZMod (3 ^ n) → ℂ) :
    ∑ y : ZMod (3 ^ n), g (2 * y) = ∑ z : ZMod (3 ^ n), g z :=
  Fintype.sum_equiv (Units.mulLeft (twoU n)) _ _ fun y => by
    simp only [Units.mulLeft_apply, twoU_val]

theorem fhat_Rm (m : ℕ) (t : ZMod (3 ^ (1 + m))) :
    ∑ z : ZMod (3 ^ (1 + m)), ((Rm m z : ℝ) : ℂ) * ZMod.stdAddChar (z * t) =
      ZMod.stdAddChar t * fhat (nu3 m) ((t.val : ℕ) : ZMod (3 ^ m)) := by
  have hm : m ≤ 1 + m := Nat.le_add_left m 1
  rw [fhat_push (nu3_pre (1 + m) m hm), Finset.mul_sum]
  unfold Rm
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ z : ZMod (3 ^ (1 + m)),
      ((if 1 + 3 * Xu (vals b) = z then piU b else 0 : ℝ) : ℂ) * ZMod.stdAddChar (z * t) =
        if 1 + 3 * Xu (vals b) = z then (piU b : ℂ) * ZMod.stdAddChar (z * t) else 0 := by
    intro z
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
    add_mul, one_mul, AddChar.map_add_eq_mul, psi_three_mul]
  ring

/-- **Fourier form of (5).** φₙ(2t) = (1 − p)·φₙ(t) + p·e(t/3ⁿ)·φₙ₋₁(t mod 3ⁿ⁻¹),
n = 1 + m, φₙ = `fhat (nu3 n)`. -/
theorem fhat_nu3_two_mul (m : ℕ) (t : ZMod (3 ^ (1 + m))) :
    fhat (nu3 (1 + m)) (2 * t) = (1 - (pStar : ℂ)) * fhat (nu3 (1 + m)) t +
      (pStar : ℂ) * ZMod.stdAddChar t * fhat (nu3 m) ((t.val : ℕ) : ZMod (3 ^ m)) := by
  have e : ∀ y : ZMod (3 ^ (1 + m)), ((nu3 (1 + m) y : ℝ) : ℂ) * ZMod.stdAddChar (y * (2 * t)) =
      (pStar : ℂ) * (((Rm m (2 * y) : ℝ) : ℂ) * ZMod.stdAddChar (2 * y * t)) +
        (1 - (pStar : ℂ)) * (((nu3 (1 + m) (2 * y) : ℝ) : ℂ) * ZMod.stdAddChar (2 * y * t)) := by
    intro y
    rw [nu3_twoStep m y, show y * (2 * t) = 2 * y * t by ring]
    push_cast
    ring
  unfold fhat
  rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum,
    sum_two_mul (fun z => ((Rm m z : ℝ) : ℂ) * ZMod.stdAddChar (z * t)),
    sum_two_mul (fun z => ((nu3 (1 + m) z : ℝ) : ℂ) * ZMod.stdAddChar (z * t)), fhat_Rm]
  unfold fhat
  ring

/-- **The scalar Fourier recursion of the ternary certificate.** With fₙ(i) = φₙ(2^i),
fₙ(i + 1) = (1 − p)·fₙ(i) + p·e(2^i/3ⁿ)·fₙ₋₁(i), for n = 1 + m. -/
theorem fhat_nu3_pow (m i : ℕ) :
    fhat (nu3 (1 + m)) ((2 : ZMod (3 ^ (1 + m))) ^ (i + 1)) =
      (1 - (pStar : ℂ)) * fhat (nu3 (1 + m)) ((2 : ZMod (3 ^ (1 + m))) ^ i) +
        (pStar : ℂ) * ZMod.stdAddChar ((2 : ZMod (3 ^ (1 + m))) ^ i) *
          fhat (nu3 m) ((2 : ZMod (3 ^ m)) ^ i) := by
  rw [pow_succ', fhat_nu3_two_mul, val_cast_eq_castHom (pow_dvd_pow 3 (Nat.le_add_left m 1)),
    map_pow (ZMod.castHom (pow_dvd_pow 3 (Nat.le_add_left m 1)) (ZMod (3 ^ m))), map_ofNat]

/-- fₙ(i) = φₙ(2^i) = ν̂₃,ₙ(2^i), the coefficients the ternary certificate iterates. -/
noncomputable def fT (n i : ℕ) : ℂ := fhat (nu3 n) ((2 : ZMod (3 ^ n)) ^ i)

/-- **The scalar Fourier recursion, certificate form.** For n ≥ 1 and i ≥ 1,
fₙ(i) = (1 − p)·fₙ(i−1) + p·e(2^{i−1}/3ⁿ)·fₙ₋₁(i−1). -/
theorem fT_rec (n i : ℕ) (hn : 1 ≤ n) (hi : 1 ≤ i) :
    fT n i = (1 - (pStar : ℂ)) * fT n (i - 1) +
      (pStar : ℂ) * ZMod.stdAddChar ((2 : ZMod (3 ^ n)) ^ (i - 1)) * fT (n - 1) (i - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel, show 1 + m - 1 = m by omega]
  exact fhat_nu3_pow m k

end CollatzVerify.Effective4.Ternary

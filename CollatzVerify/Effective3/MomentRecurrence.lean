import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.RCLike.Basic

/-!
# The fourth-moment recurrence (R104 Lemma 1)

Source: REAUDIT_FOUNDATIONS_2026_12_29.md §1 ("Lemma 1, D_q(n) ≤ D_q(n−1) + J_q(w)·D_q(n−w)")
and §3 ((18), the same argument for the ternary law).

Setting. A law on ZMod N is any function ν : ZMod N → ℝ (nonnegativity and total mass 1 are
not needed for the statements below). Its Fourier coefficient is
  ν̂(t) = Σ_x ν(x)·e(x t / N),   e = `ZMod.stdAddChar`,
and
  D(ν) = Σ_t |ν̂(t)|⁴,   J_q(ν) = Σ_{t : q ∤ t.val} |ν̂(t)|⁴.
Push-forwards are written `IsPush ν w X`: ν(x) = Σ_{i : X i = x} w i.

* (a) `D4_eq_D4_add_J4` / `moment_step_a`: if μ on ZMod M is the reduction of ν on
  ZMod (qM), then D(ν) = D(μ) + J_q(ν), i.e. J(n) = D(n) − D(n−1).
* (b) `J4_gen_le` / `moment_step_b`: if X = A + q^{n−w}·B·Z in ZMod q^n, with (A, B) drawn
  from weights π ≥ 0, B a unit mod q^w, Z independent of law ν_w, and A mod q^{n−w} of law
  ν_{n−w}, then J(n) ≤ J(w)·D(n−w); hence D(n) ≤ D(n−1) + J(w)·D(n−w).
  The Hölder step of the source is replaced by 4-term AM–GM (|abcd| ≤ (a⁴+b⁴+c⁴+d⁴)/4),
  which gives the same bound because the units B_j permute the primitive frequencies.
* (c) `rate_lemma`: D(n) ≤ D(n−1) + J·D(n−w) for n ≥ w, (r−1)·r^{w−1} ≥ J, and D(n) ≤ C for
  n < w give D(n) ≤ C·rⁿ for all n.
-/

namespace CollatzVerify.Effective3.Moment

open Finset ZMod
open scoped ComplexConjugate

/-! ### Definitions -/

section Defs

variable {N : ℕ} [NeZero N]

/-- ν̂(t) = Σ_x ν(x)·e(x t / N). -/
noncomputable def fhat (ν : ZMod N → ℝ) (t : ZMod N) : ℂ :=
  ∑ x, (ν x : ℂ) * stdAddChar (x * t)

/-- D(ν) = Σ_t |ν̂(t)|⁴. -/
noncomputable def D4 (ν : ZMod N → ℝ) : ℝ := ∑ t, ‖fhat ν t‖ ^ 4

/-- J_q(ν) = Σ over frequencies t with q ∤ t (t read in [0, N)) of |ν̂(t)|⁴. -/
noncomputable def J4 (q : ℕ) (ν : ZMod N → ℝ) : ℝ :=
  ∑ t ∈ univ.filter (fun t : ZMod N => ¬ q ∣ t.val), ‖fhat ν t‖ ^ 4

/-- ν is the push-forward of the weights w along X. -/
def IsPush {I : Type*} [Fintype I] (ν : ZMod N → ℝ) (w : I → ℝ) (X : I → ZMod N) : Prop :=
  ∀ x, ν x = ∑ i ∈ univ.filter (fun i => X i = x), w i

theorem fhat_push {I : Type*} [Fintype I] {ν : ZMod N → ℝ} {w : I → ℝ} {X : I → ZMod N}
    (h : IsPush ν w X) (t : ZMod N) :
    fhat ν t = ∑ i, (w i : ℂ) * stdAddChar (X i * t) := by
  rw [← Finset.sum_fiberwise univ X (fun i => (w i : ℂ) * stdAddChar (X i * t))]
  unfold fhat
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h x, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

end Defs

/-! ### Character facts -/

section Chars

theorem psi_natCast {N : ℕ} [NeZero N] (j : ℕ) :
    (stdAddChar (j : ZMod N) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * j / N) := by
  have := ZMod.stdAddChar_coe (N := N) (j : ℤ)
  simpa using this

/-- e(a k / (a M)) = e(k / M). -/
theorem psi_scale {N M : ℕ} [NeZero N] [NeZero M] (a : ℕ) (ha : a ≠ 0) (hN : N = a * M)
    (k : ℕ) : (stdAddChar ((a * k : ℕ) : ZMod N) : ℂ) = stdAddChar ((k : ℕ) : ZMod M) := by
  rw [psi_natCast, psi_natCast]
  congr 1
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [hN, Nat.cast_mul, Nat.cast_mul,
    show (2 : ℂ) * Real.pi * Complex.I * (a * k) = a * (2 * Real.pi * Complex.I * k) by ring,
    mul_div_mul_left _ _ ha']

/-- Orthogonality: Σ_j e(j s / N) = N·[s = 0]. -/
theorem sum_psi_mul {N : ℕ} [NeZero N] (s : ZMod N) :
    ∑ j : ZMod N, (stdAddChar (j * s) : ℂ) = if s = 0 then (N : ℂ) else 0 := by
  rw [AddChar.sum_mulShift s (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

theorem psi_four {N : ℕ} [NeZero N] (x y u v : ZMod N) :
    (stdAddChar x : ℂ) * stdAddChar y * conj (stdAddChar u) * conj (stdAddChar v) =
      stdAddChar (x + y - u - v) := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj, sub_eq_add_neg, sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]

/-- Reduction x ↦ x.val mod M is additive when M ∣ N. -/
theorem val_cast_eq_castHom {N M : ℕ} [NeZero N] (h : M ∣ N) (x : ZMod N) :
    ((x.val : ℕ) : ZMod M) = ZMod.castHom h (ZMod M) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

end Chars

/-! ### Finite-sum lemmas -/

section Sums

theorem ofReal_norm_sum_pow_four {Ω : Type*} [Fintype Ω] (f : Ω → ℂ) :
    ((‖∑ ω, f ω‖ ^ 4 : ℝ) : ℂ) =
      ∑ a, ∑ b, ∑ c, ∑ d, f a * f b * conj (f c) * conj (f d) := by
  have e1 : ∀ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) = z * z * conj z * conj z := by
    intro z
    have h0 : z * conj z = ((‖z‖ : ℂ)) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    push_cast
    calc (‖z‖ : ℂ) ^ 4 = ((‖z‖ : ℂ) ^ 2) ^ 2 := by ring
      _ = (z * conj z) ^ 2 := by rw [h0]
      _ = z * z * conj z * conj z := by ring
  have h1 : (∑ a, f a) * (∑ b, f b) = ∑ a, ∑ b, f a * f b := Finset.sum_mul_sum _ _ _ _
  have h2 : (∑ a, ∑ b, f a * f b) * (∑ c, conj (f c)) =
      ∑ a, ∑ b, ∑ c, f a * f b * conj (f c) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_mul_sum]
  have h3 : (∑ a, ∑ b, ∑ c, f a * f b * conj (f c)) * (∑ d, conj (f d)) =
      ∑ a, ∑ b, ∑ c, ∑ d, f a * f b * conj (f c) * conj (f d) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul_sum]
  rw [e1, map_sum (starRingEnd ℂ), h1, h2, h3]

theorem sum_comm4 {Ω T M : Type*} [AddCommMonoid M] [Fintype Ω] (s : Finset T)
    (g : T → Ω → Ω → Ω → Ω → M) :
    ∑ t ∈ s, ∑ a, ∑ b, ∑ c, ∑ d, g t a b c d = ∑ a, ∑ b, ∑ c, ∑ d, ∑ t ∈ s, g t a b c d :=
  calc ∑ t ∈ s, ∑ a, ∑ b, ∑ c, ∑ d, g t a b c d
      = ∑ a, ∑ t ∈ s, ∑ b, ∑ c, ∑ d, g t a b c d := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ t ∈ s, ∑ c, ∑ d, g t a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ t ∈ s, ∑ d, g t a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ t ∈ s, g t a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem norm_sum4_le {Ω : Type*} [Fintype Ω] (g : Ω → Ω → Ω → Ω → ℂ) :
    ‖∑ a, ∑ b, ∑ c, ∑ d, g a b c d‖ ≤ ∑ a, ∑ b, ∑ c, ∑ d, ‖g a b c d‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)))

/-- 4-term AM–GM (replaces the four-fold Hölder inequality of the source). -/
theorem amgm4 (a b c d : ℝ) : a * b * c * d ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2), sq_nonneg (a * b - c * d)]

/-- A unit permutes the frequencies not divisible by q (q ∣ W). -/
theorem sum_prim_unit {W : ℕ} [NeZero W] {q : ℕ} (hq : q ∣ W) {b : ZMod W} (hb : IsUnit b)
    (g : ZMod W → ℝ) :
    ∑ r ∈ univ.filter (fun r : ZMod W => ¬ q ∣ r.val), g (b * r) =
      ∑ r ∈ univ.filter (fun r : ZMod W => ¬ q ∣ r.val), g r := by
  obtain ⟨u, rfl⟩ := hb
  have hdir : ∀ c s : ZMod W, q ∣ s.val → q ∣ (c * s).val := by
    intro c s h
    rw [ZMod.val_mul, Nat.dvd_mod_iff hq]
    exact Dvd.dvd.mul_left h _
  have key : ∀ r : ZMod W, (q ∣ ((u : ZMod W) * r).val ↔ q ∣ r.val) := by
    intro r
    refine ⟨fun h => ?_, hdir _ _⟩
    have := hdir ((u⁻¹ : (ZMod W)ˣ) : ZMod W) _ h
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (Units.mulLeft u) _ _ (fun r => ?_)
  change (if ¬ q ∣ r.val then g (↑u * r) else 0) =
    if ¬ q ∣ ((u : ZMod W) * r).val then g (↑u * r) else 0
  simp only [key]

end Sums

/-! ### (a) J(n) = D(n) − D(n−1) -/

section PartA

variable {N M : ℕ} [NeZero N] [NeZero M]

/-- If μ on ZMod M is the reduction of ν on ZMod (q·M): ν̂(q·s) = μ̂(s). -/
theorem fhat_mul_q {q : ℕ} (hN : N = q * M) {ν : ZMod N → ℝ} {μ : ZMod M → ℝ}
    (hμ : IsPush μ ν (fun x => ((x.val : ℕ) : ZMod M))) (s : ZMod M) :
    fhat ν (((q * s.val : ℕ)) : ZMod N) = fhat μ s := by
  have hq : q ≠ 0 := by
    rintro rfl; exact NeZero.ne N (by rw [hN, zero_mul])
  rw [fhat_push hμ]
  unfold fhat
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [show x * (((q * s.val : ℕ)) : ZMod N) = ((q * (x.val * s.val) : ℕ) : ZMod N) by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val x]; ring,
    psi_scale q hq hN, Nat.cast_mul, ZMod.natCast_zmod_val s]

/-- **R104 Lemma 1, first half.** D(ν) = D(μ) + J_q(ν) for μ the reduction of ν mod M,
N = q·M: the frequencies divisible by q carry exactly D(μ). -/
theorem D4_eq_D4_add_J4 {q : ℕ} (hN : N = q * M) {ν : ZMod N → ℝ} {μ : ZMod M → ℝ}
    (hμ : IsPush μ ν (fun x => ((x.val : ℕ) : ZMod M))) :
    D4 ν = D4 μ + J4 q ν := by
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact absurd (by rw [hN, h, zero_mul]) (NeZero.ne N)
    · exact h
  have hlt : ∀ s : ZMod M, q * s.val < N := by
    intro s; rw [hN]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt s) hq0
  have hvalφ : ∀ s : ZMod M, (((q * s.val : ℕ)) : ZMod N).val = q * s.val := by
    intro s; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt s)]
  unfold D4 J4
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun t : ZMod N => q ∣ t.val)]
  congr 1
  symm
  refine Finset.sum_nbij' (fun s : ZMod M => (((q * s.val : ℕ)) : ZMod N))
    (fun t : ZMod N => (((t.val / q : ℕ)) : ZMod M)) ?_ ?_ ?_ ?_ ?_
  · intro s _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hvalφ]; exact dvd_mul_right q _
  · intro t _; exact Finset.mem_univ _
  · intro s _
    simp only
    rw [hvalφ, Nat.mul_div_cancel_left _ hq0, ZMod.natCast_zmod_val]
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only
    have hdiv : t.val / q < M := by
      rw [Nat.div_lt_iff_lt_mul hq0, mul_comm, ← hN]; exact ZMod.val_lt t
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv, Nat.mul_div_cancel' ht, ZMod.natCast_zmod_val]
  · intro s _
    rw [fhat_mul_q hN hμ]

end PartA

/-! ### (b) the generation bound J(n) ≤ J(w)·D(n−w) -/

section PartB

variable {N Q W : ℕ} [NeZero N] [NeZero Q] [NeZero W]

/-- The decomposition t = r + W·j of ZMod (Q·W). -/
def decomp (N W Q : ℕ) (p : ZMod W × ZMod Q) : ZMod N := ((p.1.val + W * p.2.val : ℕ) : ZMod N)

omit [NeZero N] in
theorem decomp_val (hN : N = Q * W) (p : ZMod W × ZMod Q) :
    (decomp N W Q p).val = p.1.val + W * p.2.val := by
  unfold decomp
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hr := ZMod.val_lt p.1
  have hj : p.2.val + 1 ≤ Q := ZMod.val_lt p.2
  calc p.1.val + W * p.2.val < W + W * p.2.val := by omega
    _ = W * (p.2.val + 1) := by ring
    _ ≤ W * Q := Nat.mul_le_mul_left _ hj
    _ = N := by rw [hN, mul_comm]

theorem decomp_bijective (hN : N = Q * W) : Function.Bijective (decomp N W Q) := by
  have hW0 : 0 < W := Nat.pos_of_ne_zero (NeZero.ne W)
  have hinj : Function.Injective (decomp N W Q) := by
    intro p p' h
    have h' := congrArg ZMod.val h
    rw [decomp_val hN, decomp_val hN] at h'
    have h1 : p.1.val = p'.1.val := by
      have := congrArg (· % W) h'
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt p.1),
        Nat.mod_eq_of_lt (ZMod.val_lt p'.1)] at this
      exact this
    have h2 : p.2.val = p'.2.val := by
      have := congrArg (· / W) h'
      simp only [Nat.add_mul_div_left _ _ hW0, Nat.div_eq_of_lt (ZMod.val_lt p.1),
        Nat.div_eq_of_lt (ZMod.val_lt p'.1), zero_add] at this
      exact this
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hinj, ?_⟩
  rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, hN, mul_comm]

/-- e(Q·ỹ·t / N) = e(y·t̄ / W) for N = Q·W. -/
theorem psi_emb (hN : N = Q * W) (y : ZMod W) (t : ZMod N) :
    (stdAddChar ((Q : ZMod N) * (y.val : ZMod N) * t) : ℂ) =
      stdAddChar (y * ((t.val : ℕ) : ZMod W)) := by
  rw [show (Q : ZMod N) * (y.val : ZMod N) * t = ((Q * (y.val * t.val) : ℕ) : ZMod N) by
      rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val t]; ring,
    psi_scale Q (NeZero.ne Q) hN, Nat.cast_mul, ZMod.natCast_zmod_val y]

/-- The inner sum over primitive frequencies:
|Σ_{q∤t} e(S t / N)·G(t mod W)| ≤ Q·[S ≡ 0 mod Q]·Σ_{q∤r} |G(r)|. -/
theorem inner_sum_bound (hN : N = Q * W) {q : ℕ} (hq : q ∣ W) (S : ZMod N)
    (G : ZMod W → ℂ) :
    ‖∑ t ∈ univ.filter (fun t : ZMod N => ¬ q ∣ t.val),
        (stdAddChar (S * t) : ℂ) * G ((t.val : ℕ) : ZMod W)‖ ≤
      (if ((S.val : ℕ) : ZMod Q) = 0 then (Q : ℝ) else 0) *
        ∑ r ∈ univ.filter (fun r : ZMod W => ¬ q ∣ r.val), ‖G r‖ := by
  have hbij := decomp_bijective hN
  have hN' : N = W * Q := by rw [hN, mul_comm]
  have hprim : ∀ p : ZMod W × ZMod Q, (q ∣ (decomp N W Q p).val ↔ q ∣ p.1.val) := by
    intro p
    rw [decomp_val hN, add_comm, Nat.dvd_add_right (Dvd.dvd.mul_right hq _)]
  have hred : ∀ p : ZMod W × ZMod Q, (((decomp N W Q p).val : ℕ) : ZMod W) = p.1 := by
    intro p
    rw [decomp_val hN, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  have hpsi : ∀ p : ZMod W × ZMod Q, (stdAddChar (S * decomp N W Q p) : ℂ) =
      stdAddChar (S * ((p.1.val : ℕ) : ZMod N)) * stdAddChar (((S.val : ℕ) : ZMod Q) * p.2) := by
    intro p
    unfold decomp
    rw [Nat.cast_add, mul_add, AddChar.map_add_eq_mul]
    congr 1
    rw [show S * (((W * p.2.val : ℕ)) : ZMod N) = ((W * (S.val * p.2.val) : ℕ) : ZMod N) by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val S]; ring,
      psi_scale W (NeZero.ne W) hN', Nat.cast_mul, ZMod.natCast_zmod_val p.2]
  have hsum : ∑ t ∈ univ.filter (fun t : ZMod N => ¬ q ∣ t.val),
        (stdAddChar (S * t) : ℂ) * G ((t.val : ℕ) : ZMod W) =
      (∑ r : ZMod W, if ¬ q ∣ r.val then
        (stdAddChar (S * ((r.val : ℕ) : ZMod N)) : ℂ) * G r else 0) *
        ∑ j : ZMod Q, (stdAddChar (((S.val : ℕ) : ZMod Q) * j) : ℂ) := by
    rw [Finset.sum_filter, ← hbij.sum_comp (fun t : ZMod N =>
      if ¬ q ∣ t.val then (stdAddChar (S * t) : ℂ) * G ((t.val : ℕ) : ZMod W) else 0),
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hprim, hred, hpsi]
    by_cases h : q ∣ r.val
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, Finset.mul_sum, ZMod.natCast_val]
      exact Finset.sum_congr rfl fun j _ => by ring
  have hψQ' : ∑ j : ZMod Q, (stdAddChar (((S.val : ℕ) : ZMod Q) * j) : ℂ) =
      if ((S.val : ℕ) : ZMod Q) = 0 then (Q : ℂ) else 0 := by
    rw [← sum_psi_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hnψ : ‖∑ j : ZMod Q, (stdAddChar (((S.val : ℕ) : ZMod Q) * j) : ℂ)‖ =
      if ((S.val : ℕ) : ZMod Q) = 0 then (Q : ℝ) else 0 := by
    rw [hψQ']; split_ifs <;> simp
  have hA : ‖∑ r : ZMod W, if ¬ q ∣ r.val then
        (stdAddChar (S * ((r.val : ℕ) : ZMod N)) : ℂ) * G r else 0‖ ≤
      ∑ r ∈ univ.filter (fun r : ZMod W => ¬ q ∣ r.val), ‖G r‖ := by
    rw [Finset.sum_filter]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    by_cases h : q ∣ r.val
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, norm_mul, AddChar.norm_apply, one_mul,
        le_refl]
  rw [hsum, norm_mul, hnψ, mul_comm]
  exact mul_le_mul_of_nonneg_left hA (by split_ifs <;> positivity)

/-- Step 1: the Fourier coefficient of the generated law. -/
theorem fhat_gen (hN : N = Q * W) {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (A : Ω → ZMod N)
    (B : Ω → ZMod W) (νN : ZMod N → ℝ) (νW : ZMod W → ℝ)
    (hgen : IsPush νN (fun p : Ω × ZMod W => π p.1 * νW p.2)
      (fun p => A p.1 + (Q : ZMod N) * ((B p.1 * p.2).val : ZMod N))) (t : ZMod N) :
    fhat νN t = ∑ ω, (π ω : ℂ) * stdAddChar (A ω * t) *
      fhat νW (B ω * ((t.val : ℕ) : ZMod W)) := by
  rw [fhat_push hgen t, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold fhat
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [add_mul, AddChar.map_add_eq_mul, psi_emb hN, Complex.ofReal_mul,
    show B ω * z * ((t.val : ℕ) : ZMod W) = z * (B ω * ((t.val : ℕ) : ZMod W)) by ring]
  ring

/-- **R104 Lemma 1, second half (general moduli).** N = Q·W, q ∣ W. If the law νN is that of
A + Q·(B·Z) with (A, B) of weights π ≥ 0, B a unit, Z ~ νW independent, and A mod Q has law
νQ, then J_q(νN) ≤ J_q(νW)·D(νQ). -/
theorem J4_gen_le (hN : N = Q * W) {q : ℕ} (hq : q ∣ W)
    {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω)
    (A : Ω → ZMod N) (B : Ω → ZMod W) (hB : ∀ ω, IsUnit (B ω))
    (νN : ZMod N → ℝ) (νW : ZMod W → ℝ) (νQ : ZMod Q → ℝ)
    (hgen : IsPush νN (fun p : Ω × ZMod W => π p.1 * νW p.2)
      (fun p => A p.1 + (Q : ZMod N) * ((B p.1 * p.2).val : ZMod N)))
    (hpre : IsPush νQ π (fun ω => (((A ω).val : ℕ) : ZMod Q))) :
    J4 q νN ≤ J4 q νW * D4 νQ := by
  have hQN : Q ∣ N := ⟨W, hN⟩
  set f : ZMod W → ℂ := fhat νW with hf
  -- quadruple data
  set primN := univ.filter (fun t : ZMod N => ¬ q ∣ t.val) with hprimN
  set primW := univ.filter (fun r : ZMod W => ¬ q ∣ r.val) with hprimW
  let S : Ω → Ω → Ω → Ω → ZMod N := fun a b c d => A a + A b - A c - A d
  let G : Ω → Ω → Ω → Ω → ZMod W → ℂ := fun a b c d r =>
    f (B a * r) * f (B b * r) * conj (f (B c * r)) * conj (f (B d * r))
  let P : Ω → Ω → Ω → Ω → ℝ := fun a b c d => π a * π b * π c * π d
  let E : Ω → Ω → Ω → Ω → ℝ := fun a b c d =>
    if (((S a b c d).val : ℕ) : ZMod Q) = 0 then (Q : ℝ) else 0
  have hP : ∀ a b c d, 0 ≤ P a b c d := fun a b c d =>
    mul_nonneg (mul_nonneg (mul_nonneg (hπ a) (hπ b)) (hπ c)) (hπ d)
  have hE : ∀ a b c d, 0 ≤ E a b c d := fun a b c d => by
    simp only [E]; split_ifs <;> positivity
  -- the quadruple term at frequency t
  have hterm : ∀ (a b c d : Ω) (t : ZMod N),
      (π a : ℂ) * stdAddChar (A a * t) * f (B a * ((t.val : ℕ) : ZMod W)) *
        ((π b : ℂ) * stdAddChar (A b * t) * f (B b * ((t.val : ℕ) : ZMod W))) *
        conj ((π c : ℂ) * stdAddChar (A c * t) * f (B c * ((t.val : ℕ) : ZMod W))) *
        conj ((π d : ℂ) * stdAddChar (A d * t) * f (B d * ((t.val : ℕ) : ZMod W))) =
      (P a b c d : ℂ) * ((stdAddChar (S a b c d * t) : ℂ) *
        G a b c d ((t.val : ℕ) : ZMod W)) := by
    intro a b c d t
    have h4 := psi_four (A a * t) (A b * t) (A c * t) (A d * t)
    simp only [S, G, P]
    rw [show (A a + A b - A c - A d) * t = A a * t + A b * t - A c * t - A d * t by ring, ← h4]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  -- (J : ℂ) as a quadruple sum
  have hJc : ((J4 q νN : ℝ) : ℂ) = ∑ a, ∑ b, ∑ c, ∑ d, (P a b c d : ℂ) *
      ∑ t ∈ primN, (stdAddChar (S a b c d * t) : ℂ) * G a b c d ((t.val : ℕ) : ZMod W) := by
    unfold J4
    rw [Complex.ofReal_sum]
    simp_rw [fhat_gen hN π A B νN νW hgen, ofReal_norm_sum_pow_four]
    rw [← hprimN, ← hf]
    simp_rw [hterm]
    rw [sum_comm4]
    simp_rw [Finset.mul_sum]
  -- primitive sums of |G|
  have hG : ∀ a b c d, ∑ r ∈ primW, ‖G a b c d r‖ ≤ J4 q νW := by
    intro a b c d
    have hpt : ∀ r, ‖G a b c d r‖ ≤ (‖f (B a * r)‖ ^ 4 + ‖f (B b * r)‖ ^ 4 +
        ‖f (B c * r)‖ ^ 4 + ‖f (B d * r)‖ ^ 4) / 4 := by
      intro r
      simp only [G, norm_mul, RCLike.norm_conj]
      exact amgm4 _ _ _ _
    refine (Finset.sum_le_sum fun r _ => hpt r).trans (le_of_eq ?_)
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hu : ∀ ω, ∑ r ∈ primW, ‖f (B ω * r)‖ ^ 4 = J4 q νW := fun ω =>
      sum_prim_unit hq (hB ω) (fun r => ‖f r‖ ^ 4)
    rw [hu, hu, hu, hu]
    ring
  -- D(νQ) as a quadruple sum
  have hDQ : D4 νQ = ∑ a, ∑ b, ∑ c, ∑ d, P a b c d * E a b c d := by
    apply Complex.ofReal_injective
    unfold D4
    rw [Complex.ofReal_sum]
    simp_rw [fhat_push hpre, ofReal_norm_sum_pow_four]
    have hq4 : ∀ (a b c d : Ω) (s : ZMod Q),
        (π a : ℂ) * stdAddChar ((((A a).val : ℕ) : ZMod Q) * s) *
          ((π b : ℂ) * stdAddChar ((((A b).val : ℕ) : ZMod Q) * s)) *
          conj ((π c : ℂ) * stdAddChar ((((A c).val : ℕ) : ZMod Q) * s)) *
          conj ((π d : ℂ) * stdAddChar ((((A d).val : ℕ) : ZMod Q) * s)) =
        (P a b c d : ℂ) * stdAddChar (s * (((S a b c d).val : ℕ) : ZMod Q)) := by
      intro a b c d s
      have h4 := psi_four ((((A a).val : ℕ) : ZMod Q) * s) ((((A b).val : ℕ) : ZMod Q) * s)
        ((((A c).val : ℕ) : ZMod Q) * s) ((((A d).val : ℕ) : ZMod Q) * s)
      have hS : (((S a b c d).val : ℕ) : ZMod Q) = (((A a).val : ℕ) : ZMod Q) +
          (((A b).val : ℕ) : ZMod Q) - (((A c).val : ℕ) : ZMod Q) -
          (((A d).val : ℕ) : ZMod Q) := by
        simp only [S, val_cast_eq_castHom hQN, map_add, map_sub]
      rw [hS, show s * ((((A a).val : ℕ) : ZMod Q) + (((A b).val : ℕ) : ZMod Q) -
          (((A c).val : ℕ) : ZMod Q) - (((A d).val : ℕ) : ZMod Q)) =
          (((A a).val : ℕ) : ZMod Q) * s + (((A b).val : ℕ) : ZMod Q) * s -
          (((A c).val : ℕ) : ZMod Q) * s - (((A d).val : ℕ) : ZMod Q) * s by ring, ← h4]
      simp only [P, map_mul, Complex.conj_ofReal]
      push_cast
      ring
    simp_rw [hq4]
    rw [sum_comm4]
    simp_rw [← Finset.mul_sum, sum_psi_mul]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [E]
    split_ifs <;> simp
  -- conclude
  have hJ0 : 0 ≤ J4 q νN := Finset.sum_nonneg fun _ _ => by positivity
  calc J4 q νN = ‖((J4 q νN : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hJ0]
    _ ≤ ∑ a, ∑ b, ∑ c, ∑ d, ‖(P a b c d : ℂ) *
        ∑ t ∈ primN, (stdAddChar (S a b c d * t) : ℂ) * G a b c d ((t.val : ℕ) : ZMod W)‖ := by
        rw [hJc]; exact norm_sum4_le _
    _ ≤ ∑ a, ∑ b, ∑ c, ∑ d, P a b c d * (E a b c d * J4 q νW) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP a b c d)]
        refine mul_le_mul_of_nonneg_left ?_ (hP a b c d)
        exact (inner_sum_bound hN hq (S a b c d) (G a b c d)).trans
          (mul_le_mul_of_nonneg_left (hG a b c d) (hE a b c d))
    _ = J4 q νW * D4 νQ := by
        rw [hDQ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
        ring

end PartB

/-! ### The q-adic family form of (a) and (b) -/

section Family

variable (q : ℕ) [NeZero q]

/-- **(a) J(n+1) = D(n+1) − D(n)** for compatible laws on ZMod qⁿ⁺¹ and ZMod qⁿ. -/
theorem moment_step_a (ν : ∀ n : ℕ, ZMod (q ^ n) → ℝ) (n : ℕ)
    (hcompat : IsPush (ν n) (ν (n + 1)) (fun x => ((x.val : ℕ) : ZMod (q ^ n)))) :
    J4 q (ν (n + 1)) = D4 (ν (n + 1)) - D4 (ν n) := by
  have := D4_eq_D4_add_J4 (q := q) (pow_succ' q n) hcompat
  linarith

/-- **(b) D(m+1) ≤ D(m) + J(w)·D(m+1−w)** (1 ≤ w ≤ m+1), under compatibility of levels m, m+1
and the generation hypothesis X = A + q^{m+1−w}·B·Z at level m+1. -/
theorem moment_step_b (ν : ∀ n : ℕ, ZMod (q ^ n) → ℝ) (m w : ℕ) (hw : 1 ≤ w)
    (hwm : w ≤ m + 1)
    (hcompat : IsPush (ν m) (ν (m + 1)) (fun x => ((x.val : ℕ) : ZMod (q ^ m))))
    {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω)
    (A : Ω → ZMod (q ^ (m + 1))) (B : Ω → ZMod (q ^ w)) (hB : ∀ ω, IsUnit (B ω))
    (hgen : IsPush (ν (m + 1)) (fun p : Ω × ZMod (q ^ w) => π p.1 * ν w p.2)
      (fun p => A p.1 + ((q ^ (m + 1 - w) : ℕ) : ZMod (q ^ (m + 1))) *
        ((B p.1 * p.2).val : ZMod (q ^ (m + 1)))))
    (hpre : IsPush (ν (m + 1 - w)) π (fun ω => (((A ω).val : ℕ) : ZMod (q ^ (m + 1 - w))))) :
    D4 (ν (m + 1)) ≤ D4 (ν m) + J4 q (ν w) * D4 (ν (m + 1 - w)) := by
  have hN : q ^ (m + 1) = q ^ (m + 1 - w) * q ^ w := by
    rw [← pow_add, Nat.sub_add_cancel hwm]
  have hq : q ∣ q ^ w := dvd_pow_self q (by omega)
  have ha := D4_eq_D4_add_J4 (q := q) (pow_succ' q m) hcompat
  have hb := J4_gen_le hN hq π hπ A B hB (ν (m + 1)) (ν w) (ν (m + 1 - w)) hgen hpre
  linarith

end Family

/-! ### (c) the rate lemma -/

/-- **R104 rate lemma.** If D(n) ≤ D(n−1) + J·D(n−w) for n ≥ w ≥ 1, J ≤ (r−1)·r^{w−1},
J ≥ 0, r ≥ 1, D ≥ 0, and D(n) ≤ C for n < w, then D(n) ≤ C·rⁿ for every n. -/
theorem rate_lemma (D : ℕ → ℝ) (J C r : ℝ) (w : ℕ) (hw : 1 ≤ w) (hr : 1 ≤ r) (hJ0 : 0 ≤ J)
    (hD0 : ∀ n, 0 ≤ D n) (hrate : J ≤ (r - 1) * r ^ (w - 1))
    (hbase : ∀ n, n < w → D n ≤ C)
    (hrec : ∀ n, w ≤ n → D n ≤ D (n - 1) + J * D (n - w)) :
    ∀ n, D n ≤ C * r ^ n := by
  have hC : 0 ≤ C := (hD0 0).trans (hbase 0 (by omega))
  have hr0 : 0 ≤ r := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n w with hn | hn
    · calc D n ≤ C := hbase n hn
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * r ^ n := mul_le_mul_of_nonneg_left (one_le_pow₀ hr) hC
    · have h1 := ih (n - 1) (by omega)
      have h2 := ih (n - w) (by omega)
      have hpow : r ^ (w - 1) * r ^ (n - w) = r ^ (n - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpow' : r ^ n = r * r ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hCr : 0 ≤ C * r ^ (n - w) := mul_nonneg hC (pow_nonneg hr0 _)
      calc D n ≤ D (n - 1) + J * D (n - w) := hrec n hn
        _ ≤ C * r ^ (n - 1) + J * (C * r ^ (n - w)) := by
            gcongr
        _ ≤ C * r ^ (n - 1) + (r - 1) * r ^ (w - 1) * (C * r ^ (n - w)) := by
            gcongr
        _ = C * r ^ n := by
            rw [hpow']
            have : (r - 1) * r ^ (w - 1) * (C * r ^ (n - w)) =
                (r - 1) * C * (r ^ (w - 1) * r ^ (n - w)) := by ring
            rw [this, hpow]; ring

end CollatzVerify.Effective3.Moment

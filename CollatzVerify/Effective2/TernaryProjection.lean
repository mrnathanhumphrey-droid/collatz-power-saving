import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Initial words and ternary residues (R109 Lemma 2, parts 1–3, and the waiting-time identity)

Sources: R109 §4, Lemma 2 (statements 1–4 and the proof); R104 §6.3 (15) "the waiting-time
identity"; REAUDIT_FOUNDATIONS_2026_12_29.md §1 ("(15), the waiting-time identity, re-derived")
and §4 ("Lemma 2").

Encoding (restatement for Lean).
* A word of length u is `w : List Bool` with `w.length = u`, written in increasing time order:
  `w.getD i false` is the bit at position i (0-based, as in the paper's 0 ≤ k₁ < … < k_b < u).
  `true` = one (odd step).
* `ones w` = b, the number of ones. `ones (w.take j)` = s_j, the number of ones among the first j
  bits.
* `Aval w` = A_I = Σ_{j=1}^b 2^{k_j}·3^{b−j}. It is defined by head recursion
  A(0·w) = 2A(w), A(1·w) = 3^{ones w} + 2A(w), and `Aval_eq_sum` proves the closed form
  A = Σ_{i<u, bit i = 1} 2^i·3^{(number of ones after i)}, which is the paper's sum because
  b − j is the number of ones after k_j.
* `Retained w` is the integer retained condition: for every prefix length j ≤ u,
  2^j ≤ 2·3^{s_j} (j = 0 is trivially true). This is the form the paper uses
  ("j − 1 = s_{k_j} ≥ p(k_j − 1)", i.e. 2^{k_j} ≤ 2·3^{s_{k_j}}).
* Gaps from the right: G₁ = u − k_b, G_i = k_{b−i+2} − k_{b−i+1}. `gaps w` is defined by a scan of
  the reversed word; `gaps_append_one_zeros` and `gaps_replicate_false` show it satisfies
  exactly the paper's formula (the last one at position k_b = |v| of v ++ 1 ++ 0^z has
  G₁ = u − k_b = z + 1, and the remaining gaps are those of v, whose length is k_b).
* `waitSum u g` = Σ_{j<|g|} 3^j·2^{u − (g₁+…+g_{j+1})} (in ℕ). The ZMod identity (iv) is
  derived from `Aval_eq_waitSum`.

Part 2 is proved in the sharper form 3·A_I ≤ 2b·3^b (the proof gives each term ≤ 2·3^{b−1}).
-/

namespace CollatzVerify.Effective2

open Finset

/-! ### Definitions -/

/-- Number of ones of a word. -/
def ones : List Bool → ℕ
  | [] => 0
  | x :: w => (if x then 1 else 0) + ones w

/-- A_I by head recursion (positions counted from the head, time order). -/
def Aval : List Bool → ℕ
  | [] => 0
  | x :: w => (if x then 3 ^ ones w else 0) + 2 * Aval w

/-- Integer retained condition: 2^j ≤ 2·3^{s_j} for every prefix length j ≤ u. -/
def Retained (w : List Bool) : Prop := ∀ j ≤ w.length, 2 ^ j ≤ 2 * 3 ^ ones (w.take j)

instance : DecidablePred Retained := fun w => by unfold Retained; infer_instance

/-- Gap scan of the reversed word: `c` counts the zeros read since the last one. -/
def gapsAux : ℕ → List Bool → List ℕ
  | _, [] => []
  | c, false :: r => gapsAux (c + 1) r
  | c, true :: r => (c + 1) :: gapsAux 0 r

/-- Gaps from the right: G₁ = u − k_b, G₂ = k_b − k_{b−1}, …, G_b = k₂ − k₁. -/
def gaps (w : List Bool) : List ℕ := gapsAux 0 w.reverse

/-- waitSum u (G :: g) = 2^{u−G} + 3·waitSum (u−G) g, i.e.
waitSum u g = Σ_j 3^j·2^{u − (g₁+…+g_{j+1})}. -/
def waitSum : ℕ → List ℕ → ℕ
  | _, [] => 0
  | u, G :: g => 2 ^ (u - G) + 3 * waitSum (u - G) g

/-! ### Basic facts -/

theorem ones_append (v w : List Bool) : ones (v ++ w) = ones v + ones w := by
  induction v with
  | nil => simp [ones]
  | cons x v ih => simp only [List.cons_append, ones, ih]; omega

theorem ones_reverse (w : List Bool) : ones w.reverse = ones w := by
  induction w with
  | nil => simp [ones]
  | cons x w ih =>
    rw [List.reverse_cons, ones_append, ih]
    cases x <;> simp [ones]; omega

theorem ones_le_length (w : List Bool) : ones w ≤ w.length := by
  induction w with
  | nil => simp [ones]
  | cons x w ih => cases x <;> simp [ones] <;> omega

theorem Aval_append_true (w : List Bool) : Aval (w ++ [true]) = 3 * Aval w + 2 ^ w.length := by
  induction w with
  | nil => simp [Aval, ones]
  | cons x w ih =>
    simp only [List.cons_append, Aval, ih, ones_append, List.length_cons]
    cases x <;> simp [ones, pow_succ] <;> ring

theorem Aval_append_false (w : List Bool) : Aval (w ++ [false]) = Aval w := by
  induction w with
  | nil => simp [Aval]
  | cons x w ih =>
    simp only [List.cons_append, Aval, ih, ones_append]
    simp [ones]

/-- The closed form: A_I = Σ_{i<u, bit i = 1} 2^i·3^{(ones after position i)}. -/
theorem Aval_eq_sum (w : List Bool) :
    Aval w = ∑ i ∈ range w.length,
      if w.getD i false = true then 2 ^ i * 3 ^ ones (w.drop (i + 1)) else 0 := by
  induction w with
  | nil => simp [Aval]
  | cons x w ih =>
    rw [List.length_cons, Finset.sum_range_succ', Aval, ih, Finset.mul_sum]
    have hterm : ∀ i ∈ range w.length,
        (2 * if w.getD i false = true then 2 ^ i * 3 ^ ones (w.drop (i + 1)) else 0) =
        (if (x :: w).getD (i + 1) false = true then
          2 ^ (i + 1) * 3 ^ ones ((x :: w).drop (i + 1 + 1)) else 0) := by
      intro i _
      simp only [List.getD_cons_succ, List.drop_succ_cons]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm]
    cases x <;> simp [add_comm]

/-! ### Part 1: A_I determines the word (fixed u, b) -/

theorem three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  rw [Nat.pow_mod]; norm_num

/-- **R109 Lemma 2.1.** For words of equal length with equal numbers of ones, equal A_I forces
equal words. -/
theorem Aval_injective : ∀ {w w' : List Bool}, w.length = w'.length → ones w = ones w' →
    Aval w = Aval w' → w = w'
  | [], [], _, _, _ => rfl
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | x :: w, y :: w', hl, hb, hA => by
    have hl' : w.length = w'.length := by simpa using hl
    have h3 := three_pow_mod_two (ones w)
    have h3' := three_pow_mod_two (ones w')
    cases x <;> cases y <;> simp only [Aval, ones] at hA hb <;> simp at hA hb
    · rw [Aval_injective hl' hb (by omega)]
    · omega
    · omega
    · have hA' : Aval w = Aval w' := by rw [hb] at hA; omega
      rw [Aval_injective hl' hb hA']

/-! ### Part 2: the range bound under the retained condition -/

theorem retained_of_append {w : List Bool} {x : Bool} (h : Retained (w ++ [x])) :
    Retained w ∧ 2 ^ w.length ≤ 2 * 3 ^ ones w := by
  have htake : ∀ j ≤ w.length, (w ++ [x]).take j = w.take j :=
    fun j hj => List.take_append_of_le_length hj
  refine ⟨fun j hj => ?_, ?_⟩
  · have := h j (by simp; omega)
    rwa [htake j hj] at this
  · have := h w.length (by simp)
    rwa [htake _ le_rfl, List.take_length] at this

/-- **R109 Lemma 2.2, sharp form.** For a retained word, 3·A_I ≤ 2b·3^b. -/
theorem three_mul_Aval_le_of_retained (w : List Bool) (hR : Retained w) :
    3 * Aval w ≤ 2 * ones w * 3 ^ ones w := by
  induction w using List.reverseRecOn with
  | nil => simp [Aval]
  | append_singleton w x ih =>
    obtain ⟨hR', hlast⟩ := retained_of_append hR
    have ih' := ih hR'
    cases x
    · rw [Aval_append_false, ones_append]
      simpa [ones] using ih'
    · rw [Aval_append_true, ones_append]
      simp only [ones, if_true, Nat.add_zero]
      rw [pow_succ]
      nlinarith [ih', hlast]

/-- **R109 Lemma 2.2.** For a retained word of length u with b ones, 0 ≤ A_I ≤ 2u·3^b. -/
theorem Aval_le_of_retained (w : List Bool) (hR : Retained w) :
    Aval w ≤ 2 * w.length * 3 ^ ones w := by
  have h := three_mul_Aval_le_of_retained w hR
  have hb := ones_le_length w
  have : 2 * ones w * 3 ^ ones w ≤ 2 * w.length * 3 ^ ones w := by gcongr
  omega

/-! ### Part 3: fibres of the residue map -/

/-- **R109 Lemma 2.3.** A set of retained words, all of length u with b ones and all with the
same A_I mod 3^b, has at most 2u + 1 elements. -/
theorem fibre_card_le (u b r : ℕ) (S : Finset (List Bool))
    (hS : ∀ w ∈ S, w.length = u ∧ ones w = b ∧ Retained w ∧ Aval w % 3 ^ b = r) :
    S.card ≤ 2 * u + 1 := by
  have hcard := Finset.card_le_card_of_injOn (s := S) (t := range (2 * u + 1))
    (fun w => Aval w / 3 ^ b) ?_ ?_
  · simpa using hcard
  · intro w hw
    obtain ⟨hl, hb, hR, -⟩ := hS w hw
    have h := Aval_le_of_retained w hR
    rw [hl, hb] at h
    simp only [coe_range, Set.mem_Iio]
    have : Aval w / 3 ^ b ≤ 2 * u := Nat.div_le_of_le_mul (by rw [mul_comm]; exact h)
    omega
  · intro w hw w' hw' heq
    obtain ⟨hl, hb, -, hr⟩ := hS w hw
    obtain ⟨hl', hb', -, hr'⟩ := hS w' hw'
    simp only at heq
    have hA : Aval w = Aval w' := by
      rw [← Nat.div_add_mod (Aval w) (3 ^ b), ← Nat.div_add_mod (Aval w') (3 ^ b), heq, hr, hr']
    exact Aval_injective (hl.trans hl'.symm) (hb.trans hb'.symm) hA

/-! ### Gaps from the right -/

theorem gapsAux_replicate (c z : ℕ) (r : List Bool) :
    gapsAux c (List.replicate z false ++ r) = gapsAux (c + z) r := by
  induction z generalizing c with
  | zero => simp
  | succ z ih =>
    rw [List.replicate_succ, List.cons_append, gapsAux, ih]
    congr 1; omega

/-- G₁ = u − k_b = z + 1 for the word v ++ 1 ++ 0^z, and the other gaps are those of v. -/
theorem gaps_append_one_zeros (v : List Bool) (z : ℕ) :
    gaps (v ++ true :: List.replicate z false) = (z + 1) :: gaps v := by
  unfold gaps
  rw [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
    gapsAux_replicate]
  simp [gapsAux]

theorem gaps_replicate_false (z : ℕ) : gaps (List.replicate z false) = [] := by
  unfold gaps
  rw [List.reverse_replicate, ← List.append_nil (List.replicate z false), gapsAux_replicate]
  simp [gapsAux]

theorem gapsAux_length (c : ℕ) (r : List Bool) : (gapsAux c r).length = ones r := by
  induction r generalizing c with
  | nil => simp [gapsAux, ones]
  | cons x r ih => cases x <;> simp [gapsAux, ones, ih]; omega

theorem gaps_length (w : List Bool) : (gaps w).length = ones w := by
  rw [gaps, gapsAux_length, ones_reverse]

theorem gapsAux_sum_le (c : ℕ) (r : List Bool) : (gapsAux c r).sum ≤ c + r.length := by
  induction r generalizing c with
  | nil => simp [gapsAux]
  | cons x r ih =>
    cases x
    · have := ih (c + 1); simp only [gapsAux, List.length_cons]; omega
    · have := ih 0; simp only [gapsAux, List.sum_cons, List.length_cons]; omega

theorem gaps_sum_le (w : List Bool) : (gaps w).sum ≤ w.length := by
  have := gapsAux_sum_le 0 w.reverse
  rw [List.length_reverse] at this
  unfold gaps; omega

theorem gapsAux_head_gt : ∀ (c : ℕ) (r : List Bool) (G : ℕ) (g : List ℕ),
    gapsAux c r = G :: g → c < G
  | _, [], _, _, h => by simp [gapsAux] at h
  | c, false :: r, G, g, h => by
    have := gapsAux_head_gt (c + 1) r G g (by simpa [gapsAux] using h); omega
  | c, true :: r, G, g, h => by
    simp only [gapsAux, List.cons.injEq] at h; omega

theorem gapsAux_injective : ∀ (c : ℕ) (r r' : List Bool), r.length = r'.length →
    gapsAux c r = gapsAux c r' → r = r'
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, hl, _ => by simp at hl
  | _, _ :: _, [], hl, _ => by simp at hl
  | c, x :: r, y :: r', hl, h => by
    have hl' : r.length = r'.length := by simpa using hl
    cases x <;> cases y <;> simp only [gapsAux] at h
    · rw [gapsAux_injective (c + 1) r r' hl' h]
    · have := gapsAux_head_gt (c + 1) r (c + 1) _ h; omega
    · have := gapsAux_head_gt (c + 1) r' (c + 1) _ h.symm; omega
    · simp only [List.cons.injEq, true_and] at h
      rw [gapsAux_injective 0 r r' hl' h]

/-- **The map word ↦ gap list is injective for fixed u.** -/
theorem gaps_injective {w w' : List Bool} (hl : w.length = w'.length) (h : gaps w = gaps w') :
    w = w' := by
  have := gapsAux_injective 0 w.reverse w'.reverse (by simpa using hl) h
  exact List.reverse_injective this

/-! ### The waiting-time identity -/

theorem waitSum_gapsAux (c : ℕ) (r : List Bool) :
    waitSum (r.length + c) (gapsAux c r) = Aval r.reverse := by
  induction r generalizing c with
  | nil => simp [gapsAux, waitSum, Aval]
  | cons x r ih =>
    cases x
    · rw [List.reverse_cons, Aval_append_false, ← ih (c + 1)]
      simp only [gapsAux, List.length_cons]
      congr 1; omega
    · rw [List.reverse_cons, Aval_append_true, ← ih 0, List.length_reverse]
      simp only [gapsAux, waitSum, List.length_cons, Nat.add_zero]
      have : r.length + 1 + c - (c + 1) = r.length := by omega
      rw [this]; ring

/-- **Waiting-time identity, integer form.** A_I = Σ_{j<b} 3^j·2^{u − (G₁+…+G_{j+1})}. -/
theorem Aval_eq_waitSum (w : List Bool) : Aval w = waitSum w.length (gaps w) := by
  have := waitSum_gapsAux 0 w.reverse
  rw [List.reverse_reverse, List.length_reverse, Nat.add_zero] at this
  rw [gaps, this]

theorem inv_two_pow_eq {n : ℕ} (h2 : IsUnit (2 : ZMod n)) (k : ℕ) :
    ((2 : ZMod n) ^ k)⁻¹ = ((h2.unit⁻¹ : (ZMod n)ˣ) : ZMod n) ^ k := by
  have : (2 : ZMod n) ^ k = ((h2.unit ^ k : (ZMod n)ˣ) : ZMod n) := by simp
  rw [this, ZMod.inv_coe_unit, ← inv_pow, Units.val_pow_eq_pow_val]

theorem waitSum_zmod {n : ℕ} (h2 : IsUnit (2 : ZMod n)) :
    ∀ (g : List ℕ) (u : ℕ), g.sum ≤ u →
      ((waitSum u g : ℕ) : ZMod n) * ((2 : ZMod n) ^ u)⁻¹ =
        ∑ j ∈ range g.length, (3 : ZMod n) ^ j * ((2 : ZMod n) ^ ((g.take (j + 1)).sum))⁻¹
  | [], _, _ => by simp [waitSum]
  | G :: g, u, hs => by
    simp only [inv_two_pow_eq h2]
    set ι : ZMod n := ((h2.unit⁻¹ : (ZMod n)ˣ) : ZMod n) with hι
    have h2ι : (2 : ZMod n) * ι = 1 := by
      rw [hι]
      nth_rewrite 1 [← h2.unit_spec]
      exact h2.unit.mul_inv
    have hs' : g.sum ≤ u - G := by simp at hs; omega
    have ih := waitSum_zmod h2 g (u - G) hs'
    simp only [inv_two_pow_eq h2] at ih
    rw [← hι] at ih
    have hu : u = (u - G) + G := by simp at hs; omega
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.take_succ_cons, List.sum_cons, List.take_zero, List.sum_nil, Nat.add_zero,
      pow_add, pow_zero, one_mul]
    rw [waitSum]
    push_cast
    rw [hu, pow_add ι]
    simp only [Nat.add_sub_cancel]
    have hpow : (2 : ZMod n) ^ (u - G) * ι ^ (u - G) = 1 := by rw [← mul_pow, h2ι, one_pow]
    have hsum : ∑ j ∈ range g.length, 3 ^ j * 3 ^ 1 * (ι ^ G * ι ^ (g.take (j + 1)).sum) =
        3 * ι ^ G * ∑ j ∈ range g.length, 3 ^ j * ι ^ (g.take (j + 1)).sum := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hsum, ← ih]
    linear_combination (ι ^ G) * hpow

/-- **Waiting-time identity in ZMod (3^b)** (R104 (15), R109 Lemma 2 proof):
A_I·(2^u)⁻¹ = Σ_{j<b} 3^j·(2^{G₁+…+G_{j+1}})⁻¹, with u = |w|, b = ones w. -/
theorem Aval_mul_inv_two_pow (w : List Bool) {b : ℕ} (hb : ones w = b) :
    ((Aval w : ℕ) : ZMod (3 ^ b)) * ((2 : ZMod (3 ^ b)) ^ w.length)⁻¹ =
      ∑ j ∈ range b,
        (3 : ZMod (3 ^ b)) ^ j * ((2 : ZMod (3 ^ b)) ^ (((gaps w).take (j + 1)).sum))⁻¹ := by
  have hcop : Nat.Coprime 2 (3 ^ b) := Nat.Coprime.pow_right b (by decide)
  have h2 : IsUnit (2 : ZMod (3 ^ b)) := by
    have := (ZMod.unitOfCoprime 2 hcop).isUnit
    rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at this
  rw [Aval_eq_waitSum, waitSum_zmod h2 (gaps w) w.length (gaps_sum_le w), gaps_length, hb]

/-! ### The paper's example (R109 §4): 011011 and 111001 give 170 and 89, both ≡ 8 mod 81 -/

example : Aval [false, true, true, false, true, true] = 170 := by decide
example : Aval [true, true, true, false, false, true] = 89 := by decide
example : Retained [false, true, true, false, true, true] ∧
    Retained [true, true, true, false, false, true] := by decide
example : 170 % 81 = 8 ∧ 89 % 81 = 8 := by decide
example : gaps [false, true, true, false, true, true] = [1, 1, 2, 1] := by decide

end CollatzVerify.Effective2

#print axioms CollatzVerify.Effective2.Aval_eq_sum
#print axioms CollatzVerify.Effective2.Aval_injective
#print axioms CollatzVerify.Effective2.three_mul_Aval_le_of_retained
#print axioms CollatzVerify.Effective2.Aval_le_of_retained
#print axioms CollatzVerify.Effective2.fibre_card_le
#print axioms CollatzVerify.Effective2.gaps_append_one_zeros
#print axioms CollatzVerify.Effective2.gaps_replicate_false
#print axioms CollatzVerify.Effective2.gaps_injective
#print axioms CollatzVerify.Effective2.Aval_eq_waitSum
#print axioms CollatzVerify.Effective2.Aval_mul_inv_two_pow

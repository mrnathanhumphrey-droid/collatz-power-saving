import CollatzVerify.Effective4.BinaryLaw

/-!
# The concrete ternary law ν₃,ₙ and the rate D₃(n) ≤ 4·3^{.00055 n}

Source definition matched: R104 §5.2 ("Ternary law"), with p = p₀ = 1/L from R104 §2
(`CollatzVerify.Stopping.pStar = logb 3 2 = 1/log₂3`, see `Effective3.pStar_eq_inv`).
* G₁, G₂, … are independent positive geometric variables, Pr(G = g) = p(1−p)^{g−1} (g ≥ 1).
  Here G_{j+1} = g_j + 1 with g_j ∈ ℕ, of weight p(1−p)^{g_j} (`geomW`); indices start at 0.
* X_n = Σ_{j=0}^{n−1} 3^j·2^{−(G₁+⋯+G_{j+1})} mod 3ⁿ (`Xsrc`), where 2^{−s} = (2⁻¹)^s is
  formed in the units of ZMod 3ⁿ (`inv2`). ν₃,ₙ is the law of X_n.

Finite encoding. X_n depends on (G_j) only through the units u_j = 2^{−G_j} mod 3ⁿ, since
X_n = Σ_j 3^j·u₀⋯u_j (`Xsrc_eq`, `Xu`). So the step law is the push-forward μₙ of the geometric
law along G ↦ 2^{−G} mod 3ⁿ (`mu1`, an infinite sum over g), a weight on the finite group
(ZMod 3ⁿ)ˣ, and `nu3 n` is the push-forward of the product weight ∏_j μₙ(u_j) along X. This
replaces the fold of each G modulo a multiple of the order of 2: reducing μ_N mod 3^w gives μ_w
(`mu1_reduce`), which is the property the fold-independence step would supply.

Results:
* `nu3_hasSum` (faithfulness): for every x, the series over g : Fin n → ℕ of
  [X_n(g + 1) = x]·∏_j p(1−p)^{g_j} has sum ν₃,ₙ(x); `nu3_tsum` is the tsum form. So `nu3 n`
  is the law of §5.2, not only a construct.
* `Xu_append`, `Xu_split`: X(uu′) = A(u) + 3^{|u|}·(B·X(u′ mod 3^w)), A(u) = X(u),
  B = u₀⋯u_{|u|−1} mod 3^w, a unit (`isUnit_Bw`).
* `nu3_compat`, `nu3_gen`, `nu3_pre`: the hypotheses `hcompat`, `hgen` and `hpre` of
  `Moment.moment_step_a` / `Moment.moment_step_b` for ν = ν₃, with Ω = (ZMod 3^{m+1})ˣ-tuples of
  length m + 1 − w (the prefix) and the suffix law ν₃,w.
* `D4_nu3_mono`: D₃(n) ≤ D₃(n+1).
* `D3_concrete`: from the two certificate values J₃(25) < 0.000602015 and D₃(24) < 4,
  D₃(n) ≤ 4·3^{.00055 n} for every n (`Effective3.D3_rate`).
The certificate values themselves are not formalised.
-/

namespace CollatzVerify.Effective4.Ternary

open Finset CollatzVerify.Stopping CollatzVerify.Effective3 CollatzVerify.Effective3.Moment

/-! ### Two general sum lemmas -/

/-- Coordinatewise push-forward of a product weight: if μ′ is the push-forward of μ along r,
then Σ_b F(r∘b)·∏_j μ(b_j) = Σ_{b′} F(b′)·∏_j μ′(b′_j). -/
theorem sum_prod_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {n : ℕ}
    (r : α → β) (μ : α → ℝ) (μ' : β → ℝ)
    (h : ∀ y, ∑ x ∈ univ.filter (fun x => r x = y), μ x = μ' y) (F : (Fin n → β) → ℝ) :
    ∑ b : Fin n → α, F (fun j => r (b j)) * ∏ j, μ (b j) =
      ∑ b' : Fin n → β, F b' * ∏ j, μ' (b' j) := by
  have e1 : ∀ b' : Fin n → β, ∏ j, μ' (b' j) =
      ∑ b : Fin n → α, if (fun j => r (b j)) = b' then ∏ j, μ (b j) else 0 := by
    intro b'
    simp_rw [← h, Finset.sum_filter]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.prod_ite_zero]
    by_cases hb : (fun j => r (b j)) = b'
    · rw [if_pos (fun j => congrFun hb j), if_pos hb]
    · rw [if_neg (fun hh => hb (funext hh)), if_neg hb]
  simp_rw [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- Product of nonnegative series over tuples: Σ_{g : Fin n → ℕ} ∏_j f_j(g_j) = ∏_j s_j. -/
theorem hasSum_pi_prod {n : ℕ} (f : Fin n → ℕ → ℝ) (s : Fin n → ℝ)
    (hf0 : ∀ j k, 0 ≤ f j k) (hf : ∀ j, HasSum (f j) (s j)) :
    HasSum (fun g : Fin n → ℕ => ∏ j, f j (g j)) (∏ j, s j) := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero]
    exact hasSum_unique (fun _ : Fin 0 → ℕ => (1 : ℝ))
  | succ n ih =>
    have h1 : HasSum (fun g : Fin n → ℕ => ∏ j : Fin n, f j.succ (g j)) (∏ j : Fin n, s j.succ) :=
      ih (fun j => f j.succ) (fun j => s j.succ) (fun j k => hf0 _ k) (fun j => hf _)
    have ha : Summable fun k : ℕ => ‖f 0 k‖ := by
      refine (hf 0).summable.congr fun k => ?_
      exact (Real.norm_of_nonneg (hf0 0 k)).symm
    have hb : Summable fun g : Fin n → ℕ => ‖∏ j : Fin n, f j.succ (g j)‖ := by
      refine h1.summable.congr fun g => ?_
      exact (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => hf0 j.succ (g j))).symm
    have hs : Summable fun x : ℕ × (Fin n → ℕ) => f 0 x.1 * ∏ j, f j.succ (x.2 j) := by
      exact summable_mul_of_summable_norm (f := f 0)
        (g := fun g : Fin n → ℕ => ∏ j : Fin n, f j.succ (g j)) ha hb
    have hmul := HasSum.mul (hf 0) h1 hs
    rw [Fin.prod_univ_succ, ← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).hasSum_iff]
    convert hmul using 1
    funext p
    simp [Function.comp, Fin.prod_univ_succ, Fin.consEquiv]

/-! ### Units of ZMod 3ⁿ, the unit 2⁻¹ and reduction -/

/-- The units of ZMod 3ⁿ. -/
abbrev Un (n : ℕ) : Type := (ZMod (3 ^ n))ˣ

theorem coprime_two (n : ℕ) : Nat.Coprime 2 (3 ^ n) := Nat.Coprime.pow_right n (by norm_num)

/-- 2 as a unit of ZMod 3ⁿ. -/
def twoU (n : ℕ) : Un n := ZMod.unitOfCoprime 2 (coprime_two n)

/-- 2^{−G} = (2⁻¹)^G in the units of ZMod 3ⁿ. -/
def inv2 (n G : ℕ) : Un n := (twoU n)⁻¹ ^ G

/-- Reduction mod 3^w of the units of ZMod 3^N (w ≤ N). -/
def redU (w : ℕ) {N : ℕ} (h : w ≤ N) : Un N →* Un w :=
  Units.map (ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ w))).toMonoidHom

theorem redU_val (w : ℕ) {N : ℕ} (h : w ≤ N) (u : Un N) :
    ((redU w h u : Un w) : ZMod (3 ^ w)) =
      ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ w)) (u : ZMod (3 ^ N)) := rfl

theorem redU_inv2 (w : ℕ) {N : ℕ} (h : w ≤ N) (G : ℕ) : redU w h (inv2 N G) = inv2 w G := by
  have h2 : redU w h (twoU N) = twoU w := Units.ext (by
    rw [redU_val, twoU, twoU, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, map_natCast])
  unfold inv2
  rw [map_pow, map_inv, h2]

/-! ### Geometric weights and the step law μₙ -/

/-- The weight p(1−p)^g of G = g + 1. -/
noncomputable def geomW (g : ℕ) : ℝ := pStar * (1 - pStar) ^ g

theorem pStar_pos_lt : 0 < pStar ∧ pStar < 1 := by
  have h := pStar_mem
  constructor <;> linarith [h.1, h.2]

theorem geomW_nonneg (g : ℕ) : 0 ≤ geomW g :=
  mul_nonneg pStar_pos_lt.1.le (pow_nonneg (by linarith [pStar_pos_lt.2]) g)

/-- Σ_{g≥0} p(1−p)^g = 1. -/
theorem hasSum_geomW : HasSum geomW 1 := by
  have hp := pStar_pos_lt
  have h := (hasSum_geometric_of_lt_one (r := 1 - pStar) (by linarith) (by linarith)).mul_left
    pStar
  rwa [sub_sub_cancel, mul_inv_cancel₀ hp.1.ne'] at h

theorem ind_nonneg (c : Prop) [Decidable c] (g : ℕ) : 0 ≤ if c then geomW g else 0 := by
  split_ifs
  · exact geomW_nonneg g
  · exact le_rfl

theorem summable_ind (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun g => if P g then geomW g else 0) :=
  Summable.of_nonneg_of_le (fun g => ind_nonneg (P g) g)
    (fun g => by split_ifs; exacts [le_rfl, geomW_nonneg g]) hasSum_geomW.summable

/-- μₙ(u) = Pr(2^{−G} = u mod 3ⁿ) = Σ_{g ≥ 0, 2^{−(g+1)} = u} p(1−p)^g. -/
noncomputable def mu1 (n : ℕ) (u : Un n) : ℝ :=
  ∑' g : ℕ, if inv2 n (g + 1) = u then geomW g else 0

theorem hasSum_mu1 (n : ℕ) (u : Un n) :
    HasSum (fun g : ℕ => if inv2 n (g + 1) = u then geomW g else 0) (mu1 n u) :=
  (summable_ind (fun g => inv2 n (g + 1) = u)).hasSum

theorem mu1_nonneg (n : ℕ) (u : Un n) : 0 ≤ mu1 n u :=
  tsum_nonneg fun g => ind_nonneg _ g

/-- A finite sum of μₙ is one series. -/
theorem sum_mu1 {n : ℕ} (s : Finset (Un n)) :
    ∑ x ∈ s, mu1 n x = ∑' g : ℕ, if inv2 n (g + 1) ∈ s then geomW g else 0 := by
  unfold mu1
  rw [← Summable.tsum_finsetSum (fun x _ => summable_ind (fun g => inv2 n (g + 1) = x))]
  congr 1
  funext g
  rw [Finset.sum_ite_eq]

theorem mu1_sum (n : ℕ) : ∑ x : Un n, mu1 n x = 1 := by
  rw [sum_mu1]
  simp only [Finset.mem_univ, if_true]
  exact hasSum_geomW.tsum_eq

/-- μ_N reduced mod 3^w is μ_w (the step law does not depend on the level). -/
theorem mu1_reduce (w : ℕ) {N : ℕ} (h : w ≤ N) (y : Un w) :
    ∑ x ∈ univ.filter (fun x : Un N => redU w h x = y), mu1 N x = mu1 w y := by
  rw [sum_mu1]
  unfold mu1
  congr 1
  funext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, redU_inv2]

/-! ### Prefix products and X -/

/-- p_j(u) = ∏_{i<j} u_i. -/
def pPre {N n : ℕ} (u : Fin n → ZMod (3 ^ N)) (j : ℕ) : ZMod (3 ^ N) :=
  ∏ i : Fin n, if (i : ℕ) < j then u i else 1

/-- X(u) = Σ_j 3^j·u₀⋯u_j = Σ_j 3^j·p_{j+1}(u). -/
def Xu {N n : ℕ} (u : Fin n → ZMod (3 ^ N)) : ZMod (3 ^ N) :=
  ∑ j : Fin n, 3 ^ (j : ℕ) * pPre u ((j : ℕ) + 1)

/-- The values of a tuple of units. -/
def vals {N n : ℕ} (u : Fin n → Un N) : Fin n → ZMod (3 ^ N) := fun j => (u j : ZMod (3 ^ N))

/-- The residue of R104 §5.2: X_n(G) = Σ_{j<n} 3^j·2^{−(G₀+⋯+G_j)} mod 3ⁿ
(0-based indices; the source writes G₁+⋯+G_{j+1}). -/
def Xsrc (n : ℕ) (G : Fin n → ℕ) : ZMod (3 ^ n) :=
  ∑ j : Fin n, 3 ^ (j : ℕ) *
    ((inv2 n (∑ i : Fin n, if (i : ℕ) ≤ (j : ℕ) then G i else 0) : Un n) : ZMod (3 ^ n))

/-- X_n depends on G only through the units 2^{−G_j}. -/
theorem Xsrc_eq (n : ℕ) (G : Fin n → ℕ) : Xsrc n G = Xu (vals (fun j => inv2 n (G j))) := by
  unfold Xsrc Xu pPre vals
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold inv2
  rw [← Finset.prod_pow_eq_pow_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : (i : ℕ) ≤ (j : ℕ)
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), pow_zero, Units.val_one]

/-- The product weight ∏_j μ_N(u_j). -/
noncomputable def piU {N n : ℕ} (u : Fin n → Un N) : ℝ := ∏ j, mu1 N (u j)

/-- ν₃,ₙ: the push-forward of ∏_j μₙ(u_j) along X (R104 §5.2). -/
noncomputable def nu3 (n : ℕ) (x : ZMod (3 ^ n)) : ℝ :=
  ∑ u ∈ univ.filter (fun u : Fin n → Un n => Xu (vals u) = x), piU u

theorem nu3_isPush (n : ℕ) : IsPush (nu3 n) piU (fun u : Fin n → Un n => Xu (vals u)) :=
  fun _ => rfl

theorem nu3_eq (n : ℕ) (x : ZMod (3 ^ n)) :
    nu3 n x = ∑ u : Fin n → Un n, if Xu (vals u) = x then piU u else 0 := by
  unfold nu3; rw [Finset.sum_filter]

theorem nu3_eq' (n : ℕ) (x : ZMod (3 ^ n)) :
    nu3 n x = ∑ u : Fin n → Un n, (if Xu (vals u) = x then (1 : ℝ) else 0) * piU u := by
  rw [nu3_eq]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

/-! ### Faithfulness: ν₃,ₙ is the law of X_n under the geometric variables -/

theorem nu3_hasSum_aux (n : ℕ) (x : ZMod (3 ^ n)) :
    HasSum (fun g : Fin n → ℕ => if Xsrc n (fun j => g j + 1) = x then ∏ j, geomW (g j) else 0)
      (nu3 n x) := by
  have hu : ∀ u : Fin n → Un n, HasSum (fun g : Fin n → ℕ =>
      ∏ j, if inv2 n (g j + 1) = u j then geomW (g j) else 0) (piU u) := fun u =>
    hasSum_pi_prod (fun j k => if inv2 n (k + 1) = u j then geomW k else 0)
      (fun j => mu1 n (u j)) (fun j k => ind_nonneg _ k) (fun j => hasSum_mu1 n (u j))
  have hs := hasSum_sum (s := univ.filter (fun u : Fin n → Un n => Xu (vals u) = x))
    (fun u _ => hu u)
  have e : (fun g : Fin n → ℕ =>
      if Xsrc n (fun j => g j + 1) = x then ∏ j, geomW (g j) else 0) =
      fun g => ∑ u ∈ univ.filter (fun u : Fin n → Un n => Xu (vals u) = x),
        ∏ j, if inv2 n (g j + 1) = u j then geomW (g j) else 0 := by
    funext g
    have hP : ∀ u : Fin n → Un n,
        (∏ j, if inv2 n (g j + 1) = u j then geomW (g j) else 0) =
          if (fun j => inv2 n (g j + 1)) = u then ∏ j, geomW (g j) else 0 := by
      intro u
      rw [Fintype.prod_ite_zero]
      by_cases hu : (fun j => inv2 n (g j + 1)) = u
      · rw [if_pos (fun j => congrFun hu j), if_pos hu]
      · rw [if_neg (fun hh => hu (funext hh)), if_neg hu]
    simp only [hP]
    rw [Finset.sum_ite_eq, Xsrc_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [e]
  exact hs

/-- **Faithfulness (R104 §5.2).** With G_{j+1} = g_j + 1 of weight p(1−p)^{g_j}
independently, Σ_{g : Fin n → ℕ} [X_n(G) = x]·∏_j p(1−p)^{g_j} = ν₃,ₙ(x). -/
theorem nu3_hasSum (n : ℕ) (x : ZMod (3 ^ n)) :
    HasSum (fun g : Fin n → ℕ => if Xsrc n (fun j => g j + 1) = x then
      ∏ j, pStar * (1 - pStar) ^ (g j) else 0) (nu3 n x) :=
  nu3_hasSum_aux n x

theorem nu3_tsum (n : ℕ) (x : ZMod (3 ^ n)) :
    ∑' g : Fin n → ℕ, (if Xsrc n (fun j => g j + 1) = x then
      ∏ j, pStar * (1 - pStar) ^ (g j) else 0) = nu3 n x :=
  (nu3_hasSum n x).tsum_eq

/-! ### Weights of tuples -/

theorem piU_nonneg {N n : ℕ} (u : Fin n → Un N) : 0 ≤ piU u :=
  Finset.prod_nonneg fun j _ => mu1_nonneg N (u j)

theorem piU_append {N k w : ℕ} (a : Fin k → Un N) (b : Fin w → Un N) :
    piU (Fin.append a b) = piU a * piU b := by
  unfold piU
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem piU_sum (N n : ℕ) : ∑ u : Fin n → Un N, piU u = 1 := by
  unfold piU
  calc ∑ u : Fin n → Un N, ∏ j, mu1 N (u j) = ∏ _j : Fin n, ∑ x : Un N, mu1 N x :=
        (Fintype.prod_sum (fun (_ : Fin n) (x : Un N) => mu1 N x)).symm
    _ = 1 := by rw [mu1_sum, Finset.prod_const_one]

/-- Tuples of length k + w are pairs (prefix of length k, suffix of length w). -/
theorem sum_tuple_append {α : Type*} [Fintype α] {k w : ℕ} (g : (Fin (k + w) → α) → ℝ) :
    ∑ u : Fin (k + w) → α, g u = ∑ a : Fin k → α, ∑ b : Fin w → α, g (Fin.append a b) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv (α := α) k w)
    (fun p => g (Fin.append p.1 p.2)) g (fun _ => rfl)).symm

/-- Reducing every coordinate mod 3^w turns ∏ μ_N into ∏ μ_w. -/
theorem sum_redU {N w n : ℕ} (h : w ≤ N) (F : (Fin n → Un w) → ℝ) :
    ∑ b : Fin n → Un N, F (fun j => redU w h (b j)) * piU b =
      ∑ b' : Fin n → Un w, F b' * piU b' :=
  sum_prod_fiber (redU w h) (mu1 N) (mu1 w) (mu1_reduce w h) F

/-! ### The concatenation identity and the split of X -/

theorem pPre_append_le {N k w : ℕ} (a : Fin k → ZMod (3 ^ N)) (b : Fin w → ZMod (3 ^ N))
    {j : ℕ} (hj : j ≤ k) : pPre (Fin.append a b) j = pPre a j := by
  unfold pPre
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  have h0 : (∏ t : Fin w, if k + (t : ℕ) < j then b t else 1) = 1 :=
    Finset.prod_eq_one fun t _ => if_neg (by omega)
  rw [h0, mul_one]

theorem pPre_append_add {N k w : ℕ} (a : Fin k → ZMod (3 ^ N)) (b : Fin w → ZMod (3 ^ N))
    (t : ℕ) : pPre (Fin.append a b) (k + t) = pPre a k * pPre b t := by
  unfold pPre
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd,
    Nat.add_lt_add_iff_left]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := i.isLt
  rw [if_pos (show (i : ℕ) < k + t by omega), if_pos hi]

/-- **Concatenation.** X(uu′) = X(u) + 3^{|u|}·p_{|u|}(u)·X(u′). -/
theorem Xu_append {N k w : ℕ} (a : Fin k → ZMod (3 ^ N)) (b : Fin w → ZMod (3 ^ N)) :
    Xu (Fin.append a b) = Xu a + 3 ^ k * pPre a k * Xu b := by
  unfold Xu
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    rw [Fin.val_castAdd, pPre_append_le a b (show (i : ℕ) + 1 ≤ k by omega)]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fin.val_natAdd, show k + (t : ℕ) + 1 = k + ((t : ℕ) + 1) by ring, pPre_append_add,
      pow_add]
    ring

theorem map_pPre {N M n : ℕ} (φ : ZMod (3 ^ N) →+* ZMod (3 ^ M)) (u : Fin n → ZMod (3 ^ N))
    (j : ℕ) : φ (pPre u j) = pPre (fun i => φ (u i)) j := by
  unfold pPre
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem map_Xu {N M n : ℕ} (φ : ZMod (3 ^ N) →+* ZMod (3 ^ M)) (u : Fin n → ZMod (3 ^ N)) :
    φ (Xu u) = Xu (fun j => φ (u j)) := by
  unfold Xu
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_pPre, map_ofNat]

theorem vals_append {N k w : ℕ} (a : Fin k → Un N) (b : Fin w → Un N) :
    vals (Fin.append a b) = Fin.append (vals a) (vals b) := by
  funext j
  induction j using Fin.addCases with
  | left i => simp [vals]
  | right i => simp [vals]

theorem pPre_vals {N n : ℕ} (a : Fin n → Un N) (j : ℕ) :
    pPre (vals a) j = ((∏ i : Fin n, if (i : ℕ) < j then a i else 1 : Un N) : ZMod (3 ^ N)) := by
  unfold pPre vals
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The multiplier B = u₀⋯u_{k−1} mod 3^w. -/
def Bw (w : ℕ) {N k : ℕ} (h : w ≤ N) (a : Fin k → Un N) : ZMod (3 ^ w) :=
  ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ w)) (pPre (vals a) k)

/-- B is a unit mod 3^w. -/
theorem isUnit_Bw (w : ℕ) {N k : ℕ} (h : w ≤ N) (a : Fin k → Un N) : IsUnit (Bw w h a) := by
  unfold Bw
  rw [pPre_vals]
  exact (Units.isUnit _).map _

theorem cast_Xu {N k n : ℕ} (h : k ≤ N) (a : Fin n → Un N) :
    (((Xu (vals a)).val : ℕ) : ZMod (3 ^ k)) = Xu (vals (fun j => redU k h (a j))) := by
  rw [val_cast_eq_castHom (pow_dvd_pow 3 h), map_Xu]
  rfl

theorem three_pow_self (k : ℕ) : (3 : ZMod (3 ^ k)) ^ k = 0 := by
  have h : ((3 ^ k : ℕ) : ZMod (3 ^ k)) = 0 := ZMod.natCast_self _
  push_cast at h
  exact h

/-- 3^k·y depends only on y mod 3^w in ZMod 3^{k+w}. -/
theorem three_pow_mul_val (k w : ℕ) (y : ZMod (3 ^ (k + w))) :
    ((3 ^ k : ℕ) : ZMod (3 ^ (k + w))) * y =
      ((3 ^ k : ℕ) : ZMod (3 ^ (k + w))) *
        ((ZMod.castHom (pow_dvd_pow 3 (Nat.le_add_left w k)) (ZMod (3 ^ w)) y).val :
          ZMod (3 ^ (k + w))) := by
  have h0 : ((3 ^ (k + w) : ℕ) : ZMod (3 ^ (k + w))) = 0 := ZMod.natCast_self _
  rw [← val_cast_eq_castHom, ZMod.val_natCast]
  conv_lhs => rw [← ZMod.natCast_zmod_val y]
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  have e : ∀ v : ℕ, 3 ^ k * v = 3 ^ k * (v % 3 ^ w) + 3 ^ (k + w) * (v / 3 ^ w) := fun v => by
    rw [pow_add]; nth_rewrite 1 [← Nat.mod_add_div v (3 ^ w)]; ring
  rw [e y.val, Nat.cast_add, Nat.cast_mul (3 ^ (k + w)), h0, zero_mul, add_zero]

/-- **The split of R104 §5.2.** X(uu′) = A + 3^{|u|}·(B·X(u′ mod 3^w)) in ZMod 3^{|u|+w},
A = X(u), B = u₀⋯u_{|u|−1} mod 3^w. -/
theorem Xu_split {k w : ℕ} (h : w ≤ k + w) (a : Fin k → Un (k + w)) (b : Fin w → Un (k + w)) :
    Xu (vals (Fin.append a b)) = Xu (vals a) + ((3 ^ k : ℕ) : ZMod (3 ^ (k + w))) *
      ((Bw w h a * Xu (vals (fun j => redU w h (b j)))).val : ZMod (3 ^ (k + w))) := by
  have hc : ZMod.castHom (pow_dvd_pow 3 (Nat.le_add_left w k)) (ZMod (3 ^ w))
      (pPre (vals a) k * Xu (vals b)) = Bw w h a * Xu (vals (fun j => redU w h (b j))) := by
    rw [map_mul, map_Xu]
    rfl
  rw [← hc, ← three_pow_mul_val, vals_append, Xu_append]
  push_cast
  ring

/-! ### The three hypotheses of the moment recurrence -/

/-- Σ_z [G z = x]·c·ν_w(z) = Σ_{u} [G(X u) = x]·c·π(u). -/
theorem sum_push_comp {w : ℕ} {M : Type*} [DecidableEq M] (G : ZMod (3 ^ w) → M) (x : M)
    (c : ℝ) :
    ∑ z : ZMod (3 ^ w), (if G z = x then c * nu3 w z else 0) =
      ∑ b : Fin w → Un w, if G (Xu (vals b)) = x then c * piU b else 0 := by
  have h1 : ∀ z : ZMod (3 ^ w), (if G z = x then c * nu3 w z else 0) =
      ∑ b : Fin w → Un w, if Xu (vals b) = z then (if G z = x then c * piU b else 0) else 0 := by
    intro z
    rw [nu3_eq, Finset.mul_sum]
    by_cases hz : G z = x
    · rw [if_pos hz]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [if_pos hz]
      split_ifs <;> simp
    · rw [if_neg hz]
      symm
      exact Finset.sum_eq_zero fun b _ => by rw [if_neg hz, ite_self]
  rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- Compatibility at a general split N = k + w: ν_k is the reduction of ν_{k+w} mod 3^k. -/
theorem nu3_compat_aux (k w : ℕ) :
    IsPush (nu3 k) (nu3 (k + w)) (fun x => ((x.val : ℕ) : ZMod (3 ^ k))) := by
  intro y
  have hk : k ≤ k + w := Nat.le_add_right k w
  rw [Finset.sum_filter]
  have h1 : ∀ x : ZMod (3 ^ (k + w)),
      (if ((x.val : ℕ) : ZMod (3 ^ k)) = y then nu3 (k + w) x else 0) =
        ∑ u : Fin (k + w) → Un (k + w), if Xu (vals u) = x then
          (if ((x.val : ℕ) : ZMod (3 ^ k)) = y then piU u else 0) else 0 := by
    intro x
    rw [nu3_eq]
    by_cases hx : ((x.val : ℕ) : ZMod (3 ^ k)) = y
    · rw [if_pos hx]
      exact Finset.sum_congr rfl fun u _ => by rw [if_pos hx]
    · rw [if_neg hx]
      symm
      exact Finset.sum_eq_zero fun u _ => by rw [if_neg hx, ite_self]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e1 : ∀ u : Fin (k + w) → Un (k + w),
      (if (((Xu (vals u)).val : ℕ) : ZMod (3 ^ k)) = y then piU u else 0) =
        (if Xu (vals (fun j => redU k hk (u j))) = y then (1 : ℝ) else 0) * piU u := by
    intro u
    rw [cast_Xu hk]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun u _ => e1 u,
    sum_redU hk (fun b' : Fin (k + w) → Un k => if Xu (vals b') = y then (1 : ℝ) else 0),
    sum_tuple_append, nu3_eq']
  refine Finset.sum_congr rfl fun a _ => ?_
  have e2 : ∀ b : Fin w → Un k, Xu (vals (Fin.append a b)) = Xu (vals a) := by
    intro b
    rw [vals_append, Xu_append, three_pow_self, zero_mul, zero_mul, add_zero]
  simp only [e2, piU_append]
  simp_rw [← mul_assoc]
  rw [← Finset.mul_sum, piU_sum, mul_one]

/-- Generation at a general split N = k + w. -/
theorem nu3_gen_aux (k w : ℕ) (h : w ≤ k + w) :
    IsPush (nu3 (k + w)) (fun p : (Fin k → Un (k + w)) × ZMod (3 ^ w) => piU p.1 * nu3 w p.2)
      (fun p => Xu (vals p.1) + ((3 ^ k : ℕ) : ZMod (3 ^ (k + w))) *
        ((Bw w h p.1 * p.2).val : ZMod (3 ^ (k + w)))) := by
  intro x
  rw [nu3_eq', sum_tuple_append, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Xu_split h, piU_append]
  rw [sum_push_comp (w := w) (fun z : ZMod (3 ^ w) => Xu (vals a) +
    ((3 ^ k : ℕ) : ZMod (3 ^ (k + w))) * ((Bw w h a * z).val : ZMod (3 ^ (k + w)))) x (piU a)]
  let F : (Fin w → Un w) → ℝ := fun b' => if Xu (vals a) + ((3 ^ k : ℕ) : ZMod (3 ^ (k + w))) *
      ((Bw w h a * Xu (vals b')).val : ZMod (3 ^ (k + w))) = x then piU a else 0
  refine (Finset.sum_congr rfl fun b _ => ?_).trans ((sum_redU h F).trans
    (Finset.sum_congr rfl fun b' _ => ?_))
  · simp only [F]
    split_ifs <;> ring
  · simp only [F]
    split_ifs <;> ring

/-- **`hcompat`** of `Moment.moment_step_a` / `moment_step_b` for ν₃. -/
theorem nu3_compat (m : ℕ) :
    IsPush (nu3 m) (nu3 (m + 1)) (fun x => ((x.val : ℕ) : ZMod (3 ^ m))) :=
  nu3_compat_aux m 1

/-- **`hgen`** of `Moment.moment_step_b` for ν₃: Ω = unit tuples of length m + 1 − w,
A = X(u) in ZMod 3^{m+1}, B = u₀⋯u_{m−w} mod 3^w (a unit by `isUnit_Bw`). -/
theorem nu3_gen (m w : ℕ) (hwm : w ≤ m + 1) :
    IsPush (nu3 (m + 1))
      (fun p : (Fin (m + 1 - w) → Un (m + 1)) × ZMod (3 ^ w) => piU p.1 * nu3 w p.2)
      (fun p => Xu (vals p.1) + ((3 ^ (m + 1 - w) : ℕ) : ZMod (3 ^ (m + 1))) *
        ((Bw w hwm p.1 * p.2).val : ZMod (3 ^ (m + 1)))) := by
  have key : ∀ N k : ℕ, N = k + w → ∀ h : w ≤ N,
      IsPush (nu3 N) (fun p : (Fin k → Un N) × ZMod (3 ^ w) => piU p.1 * nu3 w p.2)
        (fun p => Xu (vals p.1) + ((3 ^ k : ℕ) : ZMod (3 ^ N)) *
          ((Bw w h p.1 * p.2).val : ZMod (3 ^ N))) := by
    intro N k hN h
    subst hN
    exact nu3_gen_aux k w h
  exact key (m + 1) (m + 1 - w) (by omega) hwm

/-- **`hpre`** of `Moment.moment_step_b` for ν₃: A mod 3^k has law ν_k. -/
theorem nu3_pre (N k : ℕ) (h : k ≤ N) :
    IsPush (nu3 k) (piU (N := N) (n := k))
      (fun a : Fin k → Un N => (((Xu (vals a)).val : ℕ) : ZMod (3 ^ k))) := by
  intro y
  simp only [cast_Xu h]
  rw [Finset.sum_filter, nu3_eq',
    ← sum_redU h (fun b' : Fin k → Un k => if Xu (vals b') = y then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  beta_reduce
  split_ifs <;> simp

/-! ### Monotonicity and the rate -/

/-- D₃(n) ≤ D₃(n+1): J₃(n+1) = D₃(n+1) − D₃(n) ≥ 0. -/
theorem D4_nu3_le_succ (n : ℕ) : D4 (nu3 n) ≤ D4 (nu3 (n + 1)) := by
  have h := moment_step_a 3 nu3 n (nu3_compat n)
  have h0 := Binary.J4_nonneg 3 (nu3 (n + 1))
  linarith

theorem D4_nu3_mono : Monotone (fun n => D4 (nu3 n)) :=
  monotone_nat_of_le_succ D4_nu3_le_succ

/-- **The recurrence for ν₃ (R104 Lemma 1, w = 25).**
D₃(n) ≤ D₃(n−1) + J₃(25)·D₃(n−25) for n ≥ 25. -/
theorem D4_nu3_rec (n : ℕ) (hn : 25 ≤ n) :
    D4 (nu3 n) ≤ D4 (nu3 (n - 1)) + J4 3 (nu3 25) * D4 (nu3 (n - 25)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hw : 25 ≤ m + 1 := hn
  have h := moment_step_b 3 nu3 m 25 (by norm_num) hw (nu3_compat m) piU piU_nonneg
    (fun a => Xu (vals a)) (Bw 25 hw) (isUnit_Bw 25 hw) (nu3_gen m 25 hw)
    (nu3_pre (m + 1) (m + 1 - 25) (by omega))
  rwa [Nat.add_sub_cancel]

/-- **D₃ rate for the concrete ternary law (R104 §§4–5).** Given only the two certificate
values J₃(25) < 0.000602015 and D₃(24) < 4, D₃(n) ≤ 4·3^{.00055 n} for every n. -/
theorem D3_concrete (hJ : J4 3 (nu3 25) < 0.000602015) (hb : D4 (nu3 24) < 4) :
    ∀ n : ℕ, D4 (nu3 n) ≤ 4 * (3 : ℝ) ^ (0.00055 * (n : ℝ)) :=
  D3_rate (fun n => D4 (nu3 n)) (J4 3 (nu3 25)) (Binary.J4_nonneg _ _) hJ
    (fun _ => Binary.D4_nonneg _)
    (fun n hn => lt_of_le_of_lt (D4_nu3_mono (show n ≤ 24 by omega)) hb) D4_nu3_rec

end CollatzVerify.Effective4.Ternary

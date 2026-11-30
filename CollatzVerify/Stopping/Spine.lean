import CollatzVerify.Stopping.Hypotheses
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The Baker-free spine: CF_{A'}[c] ⇒ T_c (REDUCTION_LD_2026_11_24 Corollary 9.3b, Option B)

Citation-free: the only hypothesis is `CFA'_c c`. The constant is any C > 3·2^r (the source's
3·2^r is the limit of the Baker-free window factors (1 − k 2^{−L})^{−λ*} → 1).
-/

namespace CollatzVerify.Stopping
open Finset Filter Topology

/-- σ(n) > D for real D: T^s(n) ≥ n for every integer 1 ≤ s ≤ D. -/
def SigmaGT (n : ℕ) (D : ℝ) : Prop := ∀ s : ℕ, 1 ≤ s → (s:ℝ) ≤ D → n ≤ T^[s] n

open Classical in
/-- Window count with constant C: #{n ∈ ℤ∩[N,2N) : σ(n) > (1+c)log₂N} < C·N^{1−r(1+c)} for N ≥ N0. -/
def TcC (c C : ℝ) : Prop :=
  ∃ N0 : ℝ, ∀ N : ℝ, N0 ≤ N →
    (((Finset.range ⌈2 * N⌉₊).filter
        (fun n : ℕ => N ≤ (n:ℝ) ∧ SigmaGT n ((1 + c) * Real.logb 2 N))).card : ℝ)
      < C * N ^ (1 - rStar * (1 + c))

/-! ### Helpers -/

/-- The Baker-free window factor g(L) = (1 − 2L/2^L)^{−λ*}. -/
noncomputable def gF (L : ℕ) : ℝ := (1 - 2 * (L:ℝ) / 2 ^ L) ^ (-lamStar)

theorem two_mul_le_two_pow {L : ℕ} (hL : 4 ≤ L) : 2 * L ≤ 2 ^ (L - 1) := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have h2 : 2 ≤ 2 ^ (L - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 2 ^ (L + 1 - 1) = 2 * 2 ^ (L - 1) := by
      rw [show L + 1 - 1 = (L - 1) + 1 by omega, pow_succ]; ring
    rw [e]; omega

theorem base_bounds {L k : ℕ} (hL : 4 ≤ L) (hk : k ≤ 2 * L) :
    (1 / 2 : ℝ) ≤ 1 - 2 * (L:ℝ) / 2 ^ L ∧ 1 - 2 * (L:ℝ) / 2 ^ L ≤ 1 - (k:ℝ) / 2 ^ L := by
  have h2 := two_mul_le_two_pow hL
  have hp : (0:ℝ) < 2 ^ L := by positivity
  have hpow : (2:ℝ) ^ L = 2 * 2 ^ (L - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h2R : (2 * L : ℝ) ≤ 2 ^ (L - 1) := by exact_mod_cast h2
  have hkR : (k:ℝ) ≤ 2 * L := by exact_mod_cast hk
  constructor
  · have : 2 * (L:ℝ) / 2 ^ L ≤ 1 / 2 := by
      rw [div_le_iff₀ hp, hpow]; linarith
    linarith
  · have : (k:ℝ) / 2 ^ L ≤ 2 * L / 2 ^ L := div_le_div_of_nonneg_right hkR hp.le
    linarith

/-- One window: CF_{A'}(L,k) and Prop 1.5(ii) give #{n ∈ W_L : σ(n) > k} ≤ g(L)·2^{L − r k}. -/
theorem window_bound {L k : ℕ} (hL : 4 ≤ L) (hLk : L < k) (hk : k ≤ 2 * L) (h : CFA' L k) :
    (((W L).filter (Survives k)).card : ℝ) ≤ gF L * (2:ℝ) ^ ((L:ℝ) - rStar * k) := by
  have hk' : k ≤ 2 ^ (L - 1) := le_trans hk (two_mul_le_two_pow hL)
  have hlam := lamStar_mem.1
  have hP := prop_1_5_ii (by omega) hLk hk' hlam
  obtain ⟨hb1, hb2⟩ := base_bounds hL hk
  have hbpos : (0:ℝ) < 1 - 2 * (L:ℝ) / 2 ^ L := by linarith
  have hfac : (1 - (k:ℝ) / 2 ^ L) ^ (-lamStar) ≤ gF L := by
    unfold gF
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hbpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hbpos _) (Real.rpow_le_rpow hbpos.le hb2 hlam.le)
  have hsum := h hLk
  have hX : (0:ℝ) ≤ (2:ℝ) ^ ((L:ℝ) - rStar * k) := Real.rpow_nonneg (by norm_num) _
  calc _ ≤ (1 - (k:ℝ) / 2 ^ L) ^ (-lamStar) * ∑ n ∈ A' L, runMin L k hLk lamStar n := hP
    _ ≤ (1 - (k:ℝ) / 2 ^ L) ^ (-lamStar) * (2:ℝ) ^ ((L:ℝ) - rStar * k) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by linarith) _)
    _ ≤ gF L * (2:ℝ) ^ ((L:ℝ) - rStar * k) := mul_le_mul_of_nonneg_right hfac hX

/-- g(L) → 1. -/
theorem gF_tendsto : Tendsto gF atTop (𝓝 1) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have h2' : Tendsto (fun L : ℕ => 2 * (L:ℝ) / 2 ^ L) atTop (𝓝 (2 * 0)) :=
    (h1.const_mul 2).congr (fun L => by simp only [pow_one]; ring)
  have h2 : Tendsto (fun L : ℕ => 1 - 2 * (L:ℝ) / 2 ^ L) atTop (𝓝 (1 - 2 * 0)) :=
    tendsto_const_nhds.sub h2'
  have h3 := h2.rpow_const (p := -lamStar) (Or.inl (by norm_num))
  simp only [mul_zero, sub_zero, Real.one_rpow] at h3
  exact h3

/-! ### The spine -/

/-- Primary spine (Baker-free, citation-free): CF_{A'}[c] ⇒ T_c with every constant C > 3·2^r. -/
theorem cor_9_3b_bakerfree {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hCF : CFA'_c c) :
    ∀ C : ℝ, 3 * (2:ℝ) ^ rStar < C → TcC c C := by
  intro C hC
  classical
  obtain ⟨l0, hl0⟩ := hCF
  have hr0 := rStar_pos
  have hr1 := rStar_lt_half
  have hK : (0:ℝ) < 2 ^ rStar := Real.rpow_pos_of_pos (by norm_num) _
  have hCpos : 0 < C := by linarith
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = C / (3 * 2 ^ rStar) := ⟨_, rfl⟩
  have hR1 : 1 < R := by rw [hRdef, one_lt_div (by positivity)]; exact hC
  obtain ⟨L2, hL2⟩ := Filter.eventually_atTop.1 (gF_tendsto.eventually (gt_mem_nhds hR1))
  have he0 : 0 ≤ 1 - rStar * (1 + c) := by nlinarith
  obtain ⟨Lmin, hLmin⟩ : ∃ Lmin : ℕ, Lmin = max (max l0 4) (max L2 ⌈2 / c⌉₊) := ⟨_, rfl⟩
  refine ⟨(2:ℝ) ^ Lmin, fun N hN => ?_⟩
  -- the window index l = ⌊log₂ N⌋
  have hNpos : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hfl1 : 2 ^ Lmin ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hN)
  have hfl0 : ⌊N⌋₊ ≠ 0 := by have := Nat.one_le_two_pow (n := Lmin); omega
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = Nat.log 2 ⌊N⌋₊ := ⟨_, rfl⟩
  have hlmin : Lmin ≤ l := by rw [hl]; exact Nat.le_log_of_pow_le (by norm_num) hfl1
  have h2l : 2 ^ l ≤ ⌊N⌋₊ := by rw [hl]; exact Nat.pow_log_le_self 2 hfl0
  have h2l1 : ⌊N⌋₊ < 2 ^ (l + 1) := by rw [hl]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h2lR : (2:ℝ) ^ l ≤ N := le_trans (by exact_mod_cast h2l) (Nat.floor_le hNpos.le)
  have hN2 : N < (2:ℝ) ^ (l + 1) := by
    have h' : ⌊N⌋₊ + 1 ≤ 2 ^ (l + 1) := by omega
    have : (⌊N⌋₊ : ℝ) + 1 ≤ 2 ^ (l + 1) := by exact_mod_cast h'
    linarith [Nat.lt_floor_add_one N]
  have hl0' : l0 ≤ l := by omega
  have hl4 : 4 ≤ l := by omega
  have hlL2 : L2 ≤ l := by omega
  have hlc : (2 / c : ℝ) ≤ l := Nat.ceil_le.1 (by omega)
  have hcl : 2 ≤ c * (l:ℝ) := by
    rw [div_le_iff₀ hc0] at hlc; linarith
  -- the depth k = l + ⌊c l⌋
  have hm2 : 2 ≤ ⌊c * (l:ℝ)⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hml : ⌊c * (l:ℝ)⌋₊ ≤ l := by
    have hle : (⌊c * (l:ℝ)⌋₊ : ℝ) ≤ l :=
      le_trans (Nat.floor_le (by positivity)) (by nlinarith)
    exact_mod_cast hle
  have hmlow : c * l - 1 < (⌊c * (l:ℝ)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (c * (l:ℝ))]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = l + ⌊c * (l:ℝ)⌋₊ := ⟨_, rfl⟩
  have hkR : (k:ℝ) = l + (⌊c * (l:ℝ)⌋₊ : ℝ) := by rw [hk]; push_cast; ring
  -- the two CF_{A'} instances
  have hA : CFA' l k := by rw [hk]; exact (hl0 l hl0').1
  have hB : CFA' (l + 1) k := by
    have hB0 := (hl0 (l + 1) (by omega)).2
    have hfl : ⌊c * (((l + 1 : ℕ) : ℝ) - 1)⌋₊ = ⌊c * (l:ℝ)⌋₊ := by
      congr 1; push_cast; ring
    rw [hfl, show l + 1 + (⌊c * (l:ℝ)⌋₊ - 1) = k by omega] at hB0
    exact hB0
  have hw1 := window_bound (L := l) (k := k) hl4 (by omega) (by omega) hA
  have hw2 := window_bound (L := l + 1) (k := k) (by omega) (by omega) (by omega) hB
  have hg1 : gF l ≤ R := (hL2 l hlL2).le
  have hg2 : gF (l + 1) ≤ R := (hL2 (l + 1) (by omega)).le
  -- exponent bookkeeping
  have hexp : (l:ℝ) - rStar * k < rStar + l * (1 - rStar * (1 + c)) := by
    rw [hkR]; nlinarith [mul_lt_mul_of_pos_left hmlow hr0]
  have hX : (2:ℝ) ^ ((l:ℝ) - rStar * k) < 2 ^ rStar * N ^ (1 - rStar * (1 + c)) := by
    calc (2:ℝ) ^ ((l:ℝ) - rStar * k)
        < (2:ℝ) ^ (rStar + l * (1 - rStar * (1 + c))) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
      _ = 2 ^ rStar * ((2:ℝ) ^ l) ^ (1 - rStar * (1 + c)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ 2 ^ rStar * N ^ (1 - rStar * (1 + c)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2lR he0) hK.le
  have hX2 : (2:ℝ) ^ (((l + 1 : ℕ) : ℝ) - rStar * k) = 2 * (2:ℝ) ^ ((l:ℝ) - rStar * k) := by
    rw [show ((l + 1 : ℕ) : ℝ) - rStar * k = ((l:ℝ) - rStar * k) + 1 by push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_one]
    ring
  have hX0 : (0:ℝ) ≤ (2:ℝ) ^ ((l:ℝ) - rStar * k) := Real.rpow_nonneg (by norm_num) _
  rw [hX2] at hw2
  have hfinal : (((W l).filter (Survives k)).card : ℝ) + (((W (l + 1)).filter (Survives k)).card : ℝ)
      < C * N ^ (1 - rStar * (1 + c)) := by
    have e3 : 3 * R * (2:ℝ) ^ ((l:ℝ) - rStar * k) = C * (2:ℝ) ^ ((l:ℝ) - rStar * k) / 2 ^ rStar := by
      rw [hRdef]; field_simp
    have hlt : C * (2:ℝ) ^ ((l:ℝ) - rStar * k) / 2 ^ rStar < C * N ^ (1 - rStar * (1 + c)) := by
      rw [div_lt_iff₀ hK]
      nlinarith [mul_lt_mul_of_pos_left hX hCpos]
    have h1 := le_trans hw1 (mul_le_mul_of_nonneg_right hg1 hX0)
    have h2 := le_trans hw2 (mul_le_mul_of_nonneg_right hg2 (by positivity))
    nlinarith
  -- every counted n lies in W_l ∪ W_{l+1} and survives to depth k
  have hlogb : (l:ℝ) ≤ Real.logb 2 N := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hNpos, Real.rpow_natCast]; exact h2lR
  have hkD : (k:ℝ) ≤ (1 + c) * Real.logb 2 N := by
    rw [hkR]
    have := Nat.floor_le (show 0 ≤ c * (l:ℝ) by positivity)
    nlinarith
  apply lt_of_le_of_lt _ hfinal
  rw [← Nat.cast_add, Nat.cast_le]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro n hn
  rw [Finset.mem_filter, Finset.mem_range] at hn
  obtain ⟨hn1, hNn, hsig⟩ := hn
  have hn2 : (n:ℝ) < 2 * N := Nat.lt_ceil.1 hn1
  have hS : Survives k n := by
    unfold Survives
    intro s hs
    rcases Nat.eq_zero_or_pos s with h0 | hs0
    · subst h0; simp
    · exact hsig s hs0 (le_trans (by exact_mod_cast hs) hkD)
  have hlo : 2 ^ l ≤ n := by
    have : (2:ℝ) ^ l ≤ n := le_trans h2lR hNn
    exact_mod_cast this
  have hhi : n < 2 ^ (l + 1 + 1) := by
    have : (n:ℝ) < 2 ^ (l + 1 + 1) := by rw [pow_succ]; linarith
    exact_mod_cast this
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  rcases Nat.lt_or_ge n (2 ^ (l + 1)) with h | h
  · exact Or.inl ⟨Finset.mem_Ico.2 ⟨hlo, h⟩, hS⟩
  · exact Or.inr ⟨Finset.mem_Ico.2 ⟨h, hhi⟩, hS⟩

end CollatzVerify.Stopping

#print axioms CollatzVerify.Stopping.two_mul_le_two_pow
#print axioms CollatzVerify.Stopping.base_bounds
#print axioms CollatzVerify.Stopping.window_bound
#print axioms CollatzVerify.Stopping.gF_tendsto
#print axioms CollatzVerify.Stopping.cor_9_3b_bakerfree

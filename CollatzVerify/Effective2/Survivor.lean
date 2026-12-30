import CollatzVerify.Stopping.Survival
import CollatzVerify.Stopping.Constants
import CollatzVerify.Effective2.TernaryProjection

/-!
# The survivor inequality (R104 §6 (10); note Lemma 2.1)

Sources: REAUDIT_FOUNDATIONS_2026_12_29.md §6 ("(10). Each odd step multiplies by
(3/2)(1 + 1/(3x)) with x ≥ n ≥ N. So T^j(n)/n ≤ (3^{s_j}/2^j)(1 + 1/(3N))^j, and
j·lg(1 + 1/(3N)) < 1, giving s_j > p(j − 1)"); 03_KEY_LEMMAS.md Lemma 2.1.

Integer form proved here (s = o j n = number of odd steps among the first j, T the shortcut map
of `CollatzVerify.Stopping`):
* `survivor_pow_bound`: if T^i(n) ≥ n for all i < j, then
  2^j·T^j(n)·(3n)^s ≤ 3^s·n·(3n+1)^s  — the product of the factors (1 + 1/(3x)) ≤ (1 + 1/(3n)).
* `survivor_C_bound`: the same with 2^j·T^j(n) replaced by 3^s·n + C_j(n) (Lemma 1.1).
* `survivor_retained_ineq`: if moreover n ≥ 1, Survives j n and 2j ≤ 3n, then 2^j ≤ 2·3^s.
  The paper's side condition j·lg(1 + 1/(3N)) < 1 is replaced by the cruder 2j ≤ 3n, which is
  what an elementary Bernoulli step gives ((3n+1)^j ≤ 2·(3n)^j); in the application
  n ≥ N ≥ 2^T and j ≤ K ≤ (1 + 1/26)T, so it holds with enormous room.
* `survivor_odd_count_ge`: hence p·(j − 1) ≤ s_j with p = log₃2 = `pStar` (real form).
* `survivor_parityWord_retained`: the parity word of a survivor of length K is `Retained` in the
  sense of `TernaryProjection` (this links (10) to the hypothesis of R109 Lemma 2).
-/

namespace CollatzVerify.Effective2

open CollatzVerify.Stopping

/-- **Survivor product bound.** If T^i(n) ≥ n for every i < j, then
2^j·T^j(n)·(3n)^{s_j} ≤ 3^{s_j}·n·(3n+1)^{s_j}. -/
theorem survivor_pow_bound : ∀ (j n : ℕ), (∀ i < j, n ≤ T^[i] n) →
    2 ^ j * T^[j] n * (3 * n) ^ o j n ≤ 3 ^ o j n * n * (3 * n + 1) ^ o j n
  | 0, n, _ => by simp [o]
  | j + 1, n, h => by
    have ih := survivor_pow_bound j n (fun i hi => h i (by omega))
    have hx := h j (by omega)
    rw [Function.iterate_succ_apply', o_succ]
    rcases Nat.mod_two_eq_zero_or_one (T^[j] n) with hp | hp
    · have he : e j n = 0 := hp
      rw [he, Nat.add_zero, pow_succ (2 : ℕ) j, mul_assoc (2 ^ j) 2, two_mul_T_even hp]
      exact ih
    · have he : e j n = 1 := hp
      rw [he, pow_succ (2 : ℕ) j, mul_assoc (2 ^ j) 2, two_mul_T_odd hp]
      have key : 2 ^ j * (3 * T^[j] n + 1) * (3 * n) ≤ 3 * (3 * n + 1) * (2 ^ j * T^[j] n) := by
        nlinarith [Nat.mul_le_mul_left (3 * 2 ^ j) hx]
      calc 2 ^ j * (3 * T^[j] n + 1) * (3 * n) ^ (o j n + 1)
          = (2 ^ j * (3 * T^[j] n + 1) * (3 * n)) * (3 * n) ^ o j n := by ring
        _ ≤ (3 * (3 * n + 1) * (2 ^ j * T^[j] n)) * (3 * n) ^ o j n :=
          Nat.mul_le_mul_right _ key
        _ = 3 * (3 * n + 1) * (2 ^ j * T^[j] n * (3 * n) ^ o j n) := by ring
        _ ≤ 3 * (3 * n + 1) * (3 ^ o j n * n * (3 * n + 1) ^ o j n) :=
          Nat.mul_le_mul_left _ ih
        _ = 3 ^ (o j n + 1) * n * (3 * n + 1) ^ (o j n + 1) := by ring

/-- The same bound in terms of the correction term C_j(n) of Lemma 1.1. -/
theorem survivor_C_bound (j n : ℕ) (h : ∀ i < j, n ≤ T^[i] n) :
    (3 ^ o j n * n + C j n) * (3 * n) ^ o j n ≤ 3 ^ o j n * n * (3 * n + 1) ^ o j n := by
  rw [← lemma_1_1]
  exact survivor_pow_bound j n h

/-- Cancelling n: a survivor to time j satisfies 2^j·(3n)^{s_j} ≤ 3^{s_j}·(3n+1)^{s_j}. -/
theorem survivor_two_pow_le {j n : ℕ} (hn : 1 ≤ n) (hS : Survives j n) :
    2 ^ j * (3 * n) ^ o j n ≤ 3 ^ o j n * (3 * n + 1) ^ o j n := by
  have hb := survivor_pow_bound j n (fun i hi => hS i hi.le)
  have hT := hS j le_rfl
  have h1 : 2 ^ j * (3 * n) ^ o j n * n ≤ 2 ^ j * T^[j] n * (3 * n) ^ o j n := by
    calc 2 ^ j * (3 * n) ^ o j n * n = 2 ^ j * n * (3 * n) ^ o j n := by ring
      _ ≤ 2 ^ j * T^[j] n * (3 * n) ^ o j n := by gcongr
  have h2 : 3 ^ o j n * n * (3 * n + 1) ^ o j n = 3 ^ o j n * (3 * n + 1) ^ o j n * n := by ring
  exact Nat.le_of_mul_le_mul_right (h1.trans (hb.trans h2.le)) hn

/-- Bernoulli step: (m+1)^j·(m − j) ≤ m^{j+1} for j ≤ m. -/
theorem succ_pow_mul_sub_le : ∀ (m j : ℕ), j ≤ m → (m + 1) ^ j * (m - j) ≤ m ^ (j + 1)
  | m, 0, _ => by simp
  | m, j + 1, hj => by
    have ih := succ_pow_mul_sub_le m j (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, m = j + 1 + k := ⟨m - (j + 1), by omega⟩
    have hk1 : j + 1 + k - (j + 1) = k := by omega
    have hk0 : j + 1 + k - j = k + 1 := by omega
    rw [hk0] at ih
    rw [hk1]
    have hstep : (j + 1 + k + 1) * k ≤ (j + 1 + k) * (k + 1) := by nlinarith
    calc (j + 1 + k + 1) ^ (j + 1) * k
        = (j + 1 + k + 1) ^ j * ((j + 1 + k + 1) * k) := by ring
      _ ≤ (j + 1 + k + 1) ^ j * ((j + 1 + k) * (k + 1)) := Nat.mul_le_mul_left _ hstep
      _ = (j + 1 + k) * ((j + 1 + k + 1) ^ j * (k + 1)) := by ring
      _ ≤ (j + 1 + k) * (j + 1 + k) ^ (j + 1) := Nat.mul_le_mul_left _ ih
      _ = (j + 1 + k) ^ (j + 1 + 1) := by ring

/-- (m+1)^j ≤ 2·m^j whenever 2j ≤ m and m > 0. -/
theorem succ_pow_le_two_mul_pow {m j : ℕ} (hm : 0 < m) (hj : 2 * j ≤ m) :
    (m + 1) ^ j ≤ 2 * m ^ j := by
  have h := succ_pow_mul_sub_le m j (by omega)
  have h2 : m ≤ 2 * (m - j) := by omega
  have : (m + 1) ^ j * m ≤ 2 * m ^ j * m := by
    calc (m + 1) ^ j * m ≤ (m + 1) ^ j * (2 * (m - j)) := Nat.mul_le_mul_left _ h2
      _ = 2 * ((m + 1) ^ j * (m - j)) := by ring
      _ ≤ 2 * m ^ (j + 1) := Nat.mul_le_mul_left _ h
      _ = 2 * m ^ j * m := by ring
  exact Nat.le_of_mul_le_mul_right this hm

/-- **(10), integer form.** If n ≥ 1, 2j ≤ 3n and T^i(n) ≥ n for all i ≤ j, then
2^j ≤ 2·3^{s_j}, i.e. 2^{j−1} ≤ 3^{s_j}. -/
theorem survivor_retained_ineq {j n : ℕ} (hn : 1 ≤ n) (hj : 2 * j ≤ 3 * n) (hS : Survives j n) :
    2 ^ j ≤ 2 * 3 ^ o j n := by
  have h1 := survivor_two_pow_le hn hS
  have hs : 2 * o j n ≤ 3 * n := le_trans (by have := o_le j n; omega) hj
  have h2 := succ_pow_le_two_mul_pow (m := 3 * n) (by omega) hs
  have hpos : 0 < (3 * n) ^ o j n := by positivity
  have : 2 ^ j * (3 * n) ^ o j n ≤ 2 * 3 ^ o j n * (3 * n) ^ o j n := by
    calc 2 ^ j * (3 * n) ^ o j n ≤ 3 ^ o j n * (3 * n + 1) ^ o j n := h1
      _ ≤ 3 ^ o j n * (2 * (3 * n) ^ o j n) := Nat.mul_le_mul_left _ h2
      _ = 2 * 3 ^ o j n * (3 * n) ^ o j n := by ring
  exact Nat.le_of_mul_le_mul_right this hpos

/-- **(10), real form.** Under the same hypotheses, p·(j − 1) ≤ s_j with p = log₃ 2. -/
theorem survivor_odd_count_ge {j n : ℕ} (hn : 1 ≤ n) (hj : 2 * j ≤ 3 * n) (hS : Survives j n) :
    pStar * ((j : ℝ) - 1) ≤ (o j n : ℝ) := by
  have h := survivor_retained_ineq hn hj hS
  have hR : (2 : ℝ) ^ j ≤ 2 * 3 ^ o j n := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have h3 := log3_pos
  have h2 := log2_pos
  unfold pStar Real.logb
  rw [div_mul_eq_mul_div, div_le_iff₀ h3]
  nlinarith

/-! ### Link to the retained condition of R109 Lemma 2 -/

/-- The parity word of n of length K (time order; `true` = odd step). -/
def parityWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | j + 1, n => parityWord j n ++ [decide (e j n = 1)]

theorem parityWord_length (j n : ℕ) : (parityWord j n).length = j := by
  induction j with
  | zero => simp [parityWord]
  | succ j ih => simp [parityWord, ih]

theorem ones_parityWord (j n : ℕ) : ones (parityWord j n) = o j n := by
  induction j with
  | zero => simp [parityWord, ones, o]
  | succ j ih =>
    rw [parityWord, ones_append, ih, o_succ]
    have := e_le_one j n
    rcases Nat.lt_or_ge (e j n) 1 with h | h
    · have h0 : e j n = 0 := by omega
      simp [ones, h0]
    · have h1 : e j n = 1 := by omega
      simp [ones, h1]

theorem take_parityWord {i K : ℕ} (n : ℕ) (h : i ≤ K) :
    (parityWord K n).take i = parityWord i n := by
  induction K with
  | zero =>
    have : i = 0 := by omega
    subst this; simp [parityWord]
  | succ K ih =>
    rcases Nat.lt_or_ge i (K + 1) with hi | hi
    · rw [parityWord, List.take_append_of_le_length (by rw [parityWord_length]; omega),
        ih (by omega)]
    · have : i = K + 1 := by omega
      subst this
      rw [List.take_of_length_le (by rw [parityWord_length])]

/-- A survivor of length K (with n ≥ 1, 2K ≤ 3n) has a `Retained` parity word. -/
theorem survivor_parityWord_retained {K n : ℕ} (hn : 1 ≤ n) (hK : 2 * K ≤ 3 * n)
    (hS : Survives K n) : Retained (parityWord K n) := by
  intro j hj
  rw [parityWord_length] at hj
  rw [take_parityWord n hj, ones_parityWord]
  exact survivor_retained_ineq hn (by omega) (fun i hi => hS i (by omega))

end CollatzVerify.Effective2

#print axioms CollatzVerify.Effective2.survivor_pow_bound
#print axioms CollatzVerify.Effective2.survivor_C_bound
#print axioms CollatzVerify.Effective2.survivor_two_pow_le
#print axioms CollatzVerify.Effective2.survivor_retained_ineq
#print axioms CollatzVerify.Effective2.survivor_odd_count_ge
#print axioms CollatzVerify.Effective2.survivor_parityWord_retained

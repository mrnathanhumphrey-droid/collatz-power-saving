import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic

/-!
# Stopping-time reduction: definitions (REDUCTION_LD_2026_11_24 §0, §1)

Definitions approved at M0. Do not edit statements.
-/

namespace CollatzVerify.Stopping
open Finset

/-- REDUCTION §0: T(n) = n/2 (n even), (3n+1)/2 (n odd); T 0 = 0. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
/-- e_i(n): parity of T^i(n). -/
def e (i n : ℕ) : ℕ := (T^[i] n) % 2
/-- o_t(n) = Σ_{i<t} e_i(n). -/
def o (t n : ℕ) : ℕ := ∑ i ∈ range t, e i n
/-- Integer correction term: 2^t T^t(n) = 3^{o_t} n + C_t(n)  (Lemma 1.1 × 2^t). -/
def C : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, n => if e t n = 1 then 3 * C t n + 2 ^ t else C t n
/-- x_t(n) = 3^{o_t}/2^t (real; used only in M3). -/
noncomputable def x (t n : ℕ) : ℝ := (3 : ℝ) ^ o t n / 2 ^ t
/-- Window W_l = [2^l, 2^{l+1}). -/
def W (l : ℕ) : Finset ℕ := Ico (2 ^ l) (2 ^ (l + 1))
/-- σ(n) > k  ⟺  T^s(n) ≥ n for all s ≤ k (REDUCTION §1 "survival criterion";
s = 0 is vacuous). -/
def Survives (k n : ℕ) : Prop := ∀ s ≤ k, n ≤ T^[s] n

instance (k : ℕ) : DecidablePred (Survives k) := fun n => by
  unfold Survives; infer_instance

/-- A_k ⊆ W_l: alive (3^{o_t} > 2^t) at every 1 ≤ t ≤ k. -/
def A (l k : ℕ) : Finset ℕ := (W l).filter (fun n => ∀ t ∈ Icc 1 k, 2 ^ t < 3 ^ o t n)
/-- (Gap_{l,k}) of Lemma 1.4: 1 − 3^o/2^t > t/2^{l+1}, cleared of denominators. -/
def Gap (l k : ℕ) : Prop :=
  ∀ t o', 1 ≤ t → t ≤ k → 3 ^ o' < 2 ^ t → t * 2 ^ t < 2 ^ (l + 1) * (2 ^ t - 3 ^ o')

end CollatzVerify.Stopping

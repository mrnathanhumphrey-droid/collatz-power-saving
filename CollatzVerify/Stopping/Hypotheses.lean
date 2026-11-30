import CollatzVerify.Stopping.BakerFree
import CollatzVerify.Stopping.Constants

/-!
# Named hypotheses (definitions only; no axioms)

Each hypothesis is a `Prop`, passed explicitly as a theorem argument, so it is visible in every
signature that uses it.
-/

namespace CollatzVerify.Stopping
open Finset

/-- CF_{A'}(L,k) (REDUCTION_LD_2026_11_24 §9.2, weak form CF_{A'}; Theorem 9.3(iii)):
R_{A'_L}(L,k) = Σ_{n ∈ A'_L} min_{L<t≤k} x_t(n)^{λ*} ≤ 2^{L − r k}. OPEN (hypothesis). -/
def CFA' (L k : ℕ) : Prop :=
  ∀ h : L < k, ∑ n ∈ A' L, runMin L k h lamStar n ≤ (2:ℝ) ^ ((L:ℝ) - rStar * k)

/-- CF_{A'}[c]: the two-depth input of REDUCTION Corollary 9.3b, with A'_L in place of A_L:
for every L ≥ l0, CF_{A'} at m = ⌊cL⌋ and at m = ⌊c(L−1)⌋ − 1. OPEN (hypothesis). -/
def CFA'_c (c : ℝ) : Prop :=
  ∃ l0 : ℕ, ∀ L : ℕ, l0 ≤ L →
    CFA' L (L + ⌊c * L⌋₊) ∧ CFA' L (L + (⌊c * ((L:ℝ) - 1)⌋₊ - 1))

end CollatzVerify.Stopping

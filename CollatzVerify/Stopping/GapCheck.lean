import CollatzVerify.Stopping.Defs
import Mathlib.Tactic.NormNum

/-!
# Lemma 1.4(a): `Gap 18 1538` by a kernel-checked certificate loop

`gapLoop l fuel t o` walks t, t+1, …, t+fuel-1. At each step `nextO t o` is the
candidate for the largest o with 3^o < 2^t. The loop checks
* `2^t < 3^(nextO t o + 1)` (so every o' with 3^o' < 2^t has o' ≤ nextO t o), and
* `t * 2^t < 2^(l+1) * (2^t - 3^(nextO t o))` (the Gap inequality at the worst o).
`gapLoop_sound` turns a `true` result into the Gap inequality for every o'.
-/

namespace CollatzVerify.Stopping

/-- One step of the running "largest o with 3^o < 2^t" (o grows by at most 1 per t). -/
def nextO (t o : ℕ) : ℕ := if 3 ^ (o + 1) < 2 ^ t then o + 1 else o

/-- Certificate loop for Gap_{l,·}. -/
def gapLoop (l : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, t, o =>
    decide (2 ^ t < 3 ^ (nextO t o + 1)) &&
    decide (t * 2 ^ t < 2 ^ (l + 1) * (2 ^ t - 3 ^ nextO t o)) &&
    gapLoop l f (t + 1) (nextO t o)

theorem gapLoop_sound (l : ℕ) : ∀ (fuel t o0 : ℕ), gapLoop l fuel t o0 = true →
    ∀ t', t ≤ t' → t' < t + fuel → ∀ o', 3 ^ o' < 2 ^ t' →
      t' * 2 ^ t' < 2 ^ (l + 1) * (2 ^ t' - 3 ^ o') := by
  intro fuel
  induction fuel with
  | zero => intro t o0 _ t' h1 h2; omega
  | succ f ih =>
    intro t o0 h t' ht1 ht2 o' ho'
    simp only [gapLoop, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases Nat.eq_or_lt_of_le ht1 with rfl | hlt
    · have hle : o' ≤ nextO t o0 := by
        by_contra hc
        have : 3 ^ (nextO t o0 + 1) ≤ 3 ^ o' :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have h3' : 3 ^ o' ≤ 3 ^ nextO t o0 := Nat.pow_le_pow_right (by norm_num) hle
      calc t * 2 ^ t < 2 ^ (l + 1) * (2 ^ t - 3 ^ nextO t o0) := h2
        _ ≤ 2 ^ (l + 1) * (2 ^ t - 3 ^ o') :=
          Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h3' _)
    · exact ih (t + 1) _ h3 t' hlt (by omega) o' ho'

/-- The finite computation, checked by the kernel (`decide +kernel`, approved at M1). -/
theorem gapLoop_18_1538 : gapLoop 18 1538 1 0 = true := by decide +kernel

/-- Lemma 1.4(a): (Gap_{18,1538}). -/
theorem gap_18_1538 : Gap 18 1538 := by
  intro t o' h1 hk ho
  exact gapLoop_sound 18 1538 1 0 gapLoop_18_1538 t h1 (by omega) o' ho

/-- Gap_{l,k} is weaker as l grows and as k shrinks. -/
theorem gap_mono {l k l' k' : ℕ} (h : Gap l k) (hl : l ≤ l') (hk : k' ≤ k) : Gap l' k' := by
  intro t o' h1 hk' ho
  calc t * 2 ^ t < 2 ^ (l + 1) * (2 ^ t - 3 ^ o') := h t o' h1 (le_trans hk' hk) ho
    _ ≤ 2 ^ (l' + 1) * (2 ^ t - 3 ^ o') :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))

end CollatzVerify.Stopping

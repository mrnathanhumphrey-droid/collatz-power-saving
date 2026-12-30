import CollatzVerify.Effective4.Ledger
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The alternatives I–III prefactor P_III(T) is below the clean form, for every T ≥ 48,000,000

`PIII T` is the recounted alternative-III strata count times the per-stratum constants, written
factor by factor from vr159 `lgP_III` (`n0_tierB_2026_12_29/vr159_n0ext_check.py`, lines 23–40;
the factor list audited in `REAUDIT_RECOUNT74_2026_12_29.md`, "Ranges" and "Per-stratum
constants").

**T is a natural number.** The layout integers of vr159 are integer divisions of the integer T
(`T // 364`, `(131*T) // 10000`, `(13*T) // 100`) and round-ups ⌈·⌉ of real numbers;
in Lean they are `ℕ` division and `Nat.ceil`. So `PIII : ℕ → ℝ`, and the statements below are
for every `T : ℕ` with `48000000 ≤ T`, with no upper end.

With L = log₂3 (`Real.logb 2 3`), p = 1/L (`Stopping.pStar = logb 3 2`) and
z = log₂(p/(1 − p)) (`Effective3.zStar`), exactly as in vr159 (`L`, `p`, `z`, lines 13–15).

## Layout integers (vr159 lines 18–21, 25)

| Lean | vr159 |
|---|---|
| `mIII T = 14 * (T / 364)` | `m_of(T) = 14*(T // 364)` |
| `KIII T = T + mIII T` | `K = T + m` |
| `d0III T = 131 * T / 10000` | `d0_of(T) = (131*T) // 10000` |
| `bIII T = ⌈(d0 + 32)/L⌉₊` | `b = mp.ceil((d0 + 32)/L)` |
| `lIII T = 13 * T / 100` | `l_of(T) = (13*T) // 100` |
| `xsIII T = ⌈K − .079·T⌉₊` | `xs = int(mp.ceil(K - F('.079')*TT))` |

## The 13 factors of `strataIII` (vr159 `ranges`, lines 26–37, in this order)

| # | Lean factor | vr159 entry | stratum parameter | bound c_i in `wX_mem` |
|---|---|---|---|---|
| 1 | `wU` = (L−1)b + 2 | `(L - 1)*b + 2` | u ∈ [b, Lb+1] | .0048352 |
| 2 | `wCut` = .021T + p + 1 | `F('.021')*TT + p + 1` | s_l | .021001 |
| 3 | `wCut` | `F('.021')*TT + p + 1` | s_x* | .021001 |
| 4 | `wST` = .63241T − p(T−1) + 1 | `F('.63241')*TT - p*(TT - 1) + 1` | s_T | .0014803 |
| 5 | `wSK` = .63241T + m − p(K−1) + 1 | `F('.63241')*TT + m - p*(K - 1) + 1` | s_K | .015676 |
| 6 | `wSK` | same | terminal count at K−a−d | .015676 |
| 7 | `wSK` | same | terminal count at K−a | .015676 |
| 8 | `wPosL0` = l − b + 1 | `F(l) - b + 1` | minimum position L0 | .12174 |
| 9 | `wPosA` = x* − l + 1 | `F(xs) - l + 1` | minimum position A′ | .82947 |
| 10 | `wPosB` = T − x* + 1 | `TT - xs + 1` | minimum position B′ | .040539 |
| 11 | `wCntL0` = p((L−1)b + 1) + 1 | `p*((L - 1)*b + 1) + 1` | count at the L0 minimum | .0030507 |
| 12 | `wCut` | `F('.021')*TT + p + 1` | count at the A′ minimum | .021001 |
| 13 | `wCntB` = p(.002346T + 1) + 1 | `p*(F('.002346')*TT + 1) + 1` | count at B′ min | .0014802 |

Each `wX_mem` is `0 ≤ wX T ∧ wX T ≤ c_i·(T + 2)` for T ≥ 48e6 (⌊·⌋/⌈·⌉ bounds, the
enclosures `pStar_mem`, `logb_two_three_mem`, then `linarith`).

## The per-stratum constants `constIII` (vr159 line 39, `const`)

`π² · 2^(z/L) · (4^(1/4)·√3) · (12(1 + 8πT))^(3/4) · 2^1.70`, as
`lg(mp.pi**2) + z/L + lg(F(4)**(F(1)/4)*mp.sqrt(3)) + F(3)/4*lg(12*(1 + 8*mp.pi*TT)) + F('1.70')`.

`PIII T = strataIII T * constIII T` (vr159 `strata + const`; the +1 bit for alternatives I/II is
not part of P_III, it is the `2 *` of the ledger).

## Results
* `PIII_le_sharp`: P_III(T) ≤ 2^(−64.519)·(T + 2)^13.75 for every ℕ T ≥ 48e6.
* `PIII_le_clean`: P_III(T) ≤ `PIIIclean T` = 2^(−64.431)·(T + 2)^13.75 (the step-1 ledger form).
* `ledger_count_form_PIII`: the counting form of `Ledger.ledger_count_form_nat` with `2 * PIII T`
  in place of `2 * PIIIclean T`.

Route: ∏ wX ≤ (∏ c_i)(T+2)^13; 12(1+8πT) ≤ 96π(T+2); the constant
`cProd·π²·(96π)^(3/4) ≤ 2^(−68)` from its 4th power and π < 3.1416, one rational comparison;
`2^(z/L)·4^(1/4)√3·2^1.70 = 2^(z/L + 1/2 + L/2 + 1.70)` with exponent < 3.481.
(True lg P_III − 13.75 lg(T+2) at T0 is −64.527; this route loses .008 bits.)

**Scope.** That these 13 ranges and these constants are the right count for alternative III is
the audited factor list (STATUS.md §E), not proved here. Lean proves the arithmetic from that list.
-/

namespace CollatzVerify.Effective4

open Real CollatzVerify.Stopping CollatzVerify.Effective3

/-! ### Layout integers -/

/-- m = 14⌊T/364⌋ (vr159 `m_of`). -/
def mIII (T : ℕ) : ℕ := 14 * (T / 364)

/-- K = T + m. -/
def KIII (T : ℕ) : ℕ := T + mIII T

/-- d0 = ⌊131T/10000⌋ (vr159 `d0_of`). -/
def d0III (T : ℕ) : ℕ := 131 * T / 10000

/-- b = ⌈(d0 + 32)/L⌉. -/
noncomputable def bIII (T : ℕ) : ℕ := ⌈((d0III T : ℝ) + 32) / Real.logb 2 3⌉₊

/-- l = ⌊13T/100⌋ (vr159 `l_of`). -/
def lIII (T : ℕ) : ℕ := 13 * T / 100

/-- x* = ⌈K − .079T⌉. -/
noncomputable def xsIII (T : ℕ) : ℕ := ⌈(KIII T : ℝ) - 0.079 * (T : ℝ)⌉₊

/-! ### The range widths (vr159 `ranges`) -/

/-- u ∈ [b, Lb + 1]: width (L − 1)b + 2. -/
noncomputable def wU (T : ℕ) : ℝ := (Real.logb 2 3 - 1) * (bIII T : ℝ) + 2

/-- .021T + p + 1 (s_l, s_x*, and the count at the A′ minimum). -/
noncomputable def wCut (T : ℕ) : ℝ := 0.021 * (T : ℝ) + pStar + 1

/-- s_T: .63241T − p(T − 1) + 1. -/
noncomputable def wST (T : ℕ) : ℝ := 0.63241 * (T : ℝ) - pStar * ((T : ℝ) - 1) + 1

/-- s_K and the two terminal counts: .63241T + m − p(K − 1) + 1. -/
noncomputable def wSK (T : ℕ) : ℝ :=
  0.63241 * (T : ℝ) + (mIII T : ℝ) - pStar * ((KIII T : ℝ) - 1) + 1

/-- Minimum position L0: l − b + 1. -/
noncomputable def wPosL0 (T : ℕ) : ℝ := (lIII T : ℝ) - (bIII T : ℝ) + 1

/-- Minimum position A′: x* − l + 1. -/
noncomputable def wPosA (T : ℕ) : ℝ := (xsIII T : ℝ) - (lIII T : ℝ) + 1

/-- Minimum position B′: T − x* + 1. -/
noncomputable def wPosB (T : ℕ) : ℝ := (T : ℝ) - (xsIII T : ℝ) + 1

/-- Count at the L0 minimum: p((L − 1)b + 1) + 1. -/
noncomputable def wCntL0 (T : ℕ) : ℝ := pStar * ((Real.logb 2 3 - 1) * (bIII T : ℝ) + 1) + 1

/-- Count at the B′ minimum: p(.002346T + 1) + 1. -/
noncomputable def wCntB (T : ℕ) : ℝ := pStar * (0.002346 * (T : ℝ) + 1) + 1

/-- The 13-factor strata count, in vr159's order. -/
noncomputable def strataIII (T : ℕ) : ℝ :=
  wU T * wCut T * wCut T * wST T * wSK T * wSK T * wSK T * wPosL0 T * wPosA T * wPosB T *
    wCntL0 T * wCut T * wCntB T

/-- The per-stratum constants π²·2^(z/L)·(4^(1/4)√3)·(12(1 + 8πT))^(3/4)·2^1.70. -/
noncomputable def constIII (T : ℕ) : ℝ :=
  Real.pi ^ 2 * (2 : ℝ) ^ (zStar / Real.logb 2 3) * ((4 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt 3) *
    (12 * (1 + 8 * Real.pi * (T : ℝ))) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ (1.70 : ℝ)

/-- **P_III(T)**, the alternative-III prefactor of vr159 `lgP_III` (strata × constants). -/
noncomputable def PIII (T : ℕ) : ℝ := strataIII T * constIII T

/-! ### Bounds on the layout integers (⌊·⌋ and ⌈·⌉) -/

theorem L_mul_pStar : Real.logb 2 3 * pStar = 1 := by
  rw [pStar_eq_inv]
  exact mul_inv_cancel₀ (lt_trans (by norm_num) logb_two_three_gt).ne'

theorem m_bds (T : ℕ) :
    14 * (T : ℝ) / 364 - 14 * 363 / 364 ≤ (mIII T : ℝ) ∧ (mIII T : ℝ) ≤ 14 * (T : ℝ) / 364 := by
  have h1 : 364 * (T / 364) ≤ T := by omega
  have h2 : T ≤ 364 * (T / 364) + 363 := by omega
  have h1' : (364 : ℝ) * ((T / 364 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast h1
  have h2' : (T : ℝ) ≤ 364 * ((T / 364 : ℕ) : ℝ) + 363 := by exact_mod_cast h2
  have e : (mIII T : ℝ) = 14 * ((T / 364 : ℕ) : ℝ) := by unfold mIII; push_cast; ring
  rw [e]; constructor <;> linarith

theorem K_cast (T : ℕ) : (KIII T : ℝ) = (T : ℝ) + (mIII T : ℝ) := by
  unfold KIII; push_cast; ring

theorem d0_bds (T : ℕ) :
    131 * (T : ℝ) / 10000 - 9999 / 10000 ≤ (d0III T : ℝ) ∧
      (d0III T : ℝ) ≤ 131 * (T : ℝ) / 10000 := by
  have h1 : 10000 * (131 * T / 10000) ≤ 131 * T := by omega
  have h2 : 131 * T ≤ 10000 * (131 * T / 10000) + 9999 := by omega
  have h1' : (10000 : ℝ) * ((131 * T / 10000 : ℕ) : ℝ) ≤ 131 * (T : ℝ) := by exact_mod_cast h1
  have h2' : 131 * (T : ℝ) ≤ 10000 * ((131 * T / 10000 : ℕ) : ℝ) + 9999 := by exact_mod_cast h2
  unfold d0III; constructor <;> linarith

theorem l_bds (T : ℕ) :
    13 * (T : ℝ) / 100 - 99 / 100 ≤ (lIII T : ℝ) ∧ (lIII T : ℝ) ≤ 13 * (T : ℝ) / 100 := by
  have h1 : 100 * (13 * T / 100) ≤ 13 * T := by omega
  have h2 : 13 * T ≤ 100 * (13 * T / 100) + 99 := by omega
  have h1' : (100 : ℝ) * ((13 * T / 100 : ℕ) : ℝ) ≤ 13 * (T : ℝ) := by exact_mod_cast h1
  have h2' : 13 * (T : ℝ) ≤ 100 * ((13 * T / 100 : ℕ) : ℝ) + 99 := by exact_mod_cast h2
  unfold lIII; constructor <;> linarith

theorem b_bds (T : ℕ) :
    pStar * ((d0III T : ℝ) + 32) ≤ (bIII T : ℝ) ∧
      (bIII T : ℝ) < pStar * ((d0III T : ℝ) + 32) + 1 := by
  have e : ((d0III T : ℝ) + 32) / Real.logb 2 3 = pStar * ((d0III T : ℝ) + 32) := by
    rw [pStar_eq_inv, div_eq_inv_mul]
  have h0 : 0 ≤ ((d0III T : ℝ) + 32) / Real.logb 2 3 :=
    div_nonneg (by positivity) (lt_trans (by norm_num) logb_two_three_gt).le
  unfold bIII
  rw [← e]
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one h0⟩

theorem xs_bds (T : ℕ) :
    (T : ℝ) + (mIII T : ℝ) - 0.079 * (T : ℝ) ≤ (xsIII T : ℝ) ∧
      (xsIII T : ℝ) < (T : ℝ) + (mIII T : ℝ) - 0.079 * (T : ℝ) + 1 := by
  have h0 : 0 ≤ (KIII T : ℝ) - 0.079 * (T : ℝ) := by
    rw [K_cast]
    have : (0 : ℝ) ≤ (mIII T : ℝ) := by positivity
    have : (0 : ℝ) ≤ (T : ℝ) := by positivity
    linarith
  unfold xsIII
  rw [← K_cast]
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one h0⟩

/-! ### The 13 width bounds -/

/-- The affine upper bound of `wU` (used for factors 1 and 11). -/
theorem wU_le' (T : ℕ) :
    wU T ≤ (1 - 190537 / 301994) * (0.0131 * (T : ℝ) + 32) + 301994 / 190537 + 1 := by
  obtain ⟨_, hb2⟩ := b_bds T
  obtain ⟨_, hd2⟩ := d0_bds T
  obtain ⟨hp1, _⟩ := pStar_mem
  obtain ⟨hL1, hL2⟩ := logb_two_three_mem
  have hLp := L_mul_pStar
  have he0 : (0 : ℝ) ≤ (d0III T : ℝ) + 32 := by positivity
  have hm1 : (Real.logb 2 3 - 1) * (bIII T : ℝ) ≤
      (Real.logb 2 3 - 1) * (pStar * ((d0III T : ℝ) + 32) + 1) :=
    mul_le_mul_of_nonneg_left hb2.le (by linarith)
  have hid : (Real.logb 2 3 - 1) * (pStar * ((d0III T : ℝ) + 32) + 1) =
      ((d0III T : ℝ) + 32) - pStar * ((d0III T : ℝ) + 32) + Real.logb 2 3 - 1 := by
    linear_combination ((d0III T : ℝ) + 32) * hLp
  have hpe : 190537 / 301994 * ((d0III T : ℝ) + 32) ≤ pStar * ((d0III T : ℝ) + 32) :=
    mul_le_mul_of_nonneg_right hp1.le he0
  unfold wU
  linarith

theorem wU_mem {T : ℕ} (hT : 48000000 ≤ T) :
    0 ≤ wU T ∧ wU T ≤ 0.0048352 * ((T : ℝ) + 2) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hL1 := logb_two_three_gt
  have h0 : 0 ≤ (Real.logb 2 3 - 1) * (bIII T : ℝ) :=
    mul_nonneg (by linarith) (by positivity)
  have := wU_le' T
  constructor
  · unfold wU; linarith
  · linarith

theorem wCut_mem {T : ℕ} (hT : 48000000 ≤ T) :
    0 ≤ wCut T ∧ wCut T ≤ 0.021001 * ((T : ℝ) + 2) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨hp1, hp2⟩ := pStar_mem
  unfold wCut
  constructor <;> linarith

theorem wST_mem {T : ℕ} (hT : 48000000 ≤ T) :
    0 ≤ wST T ∧ wST T ≤ 0.0014803 * ((T : ℝ) + 2) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have ht0 : (0 : ℝ) ≤ T := by positivity
  obtain ⟨hp1, hp2⟩ := pStar_mem
  have h1 : 190537 / 301994 * (T : ℝ) ≤ pStar * T := mul_le_mul_of_nonneg_right hp1.le ht0
  have h2 : pStar * T ≤ 10590737 / 16785921 * (T : ℝ) := mul_le_mul_of_nonneg_right hp2.le ht0
  unfold wST
  constructor <;> linarith

theorem wSK_mem {T : ℕ} (hT : 48000000 ≤ T) :
    0 ≤ wSK T ∧ wSK T ≤ 0.015676 * ((T : ℝ) + 2) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have ht0 : (0 : ℝ) ≤ T := by positivity
  have hm0 : (0 : ℝ) ≤ (mIII T : ℝ) := by positivity
  obtain ⟨_, hm2⟩ := m_bds T
  obtain ⟨hp1, hp2⟩ := pStar_mem
  have h1 : 190537 / 301994 * (T : ℝ) ≤ pStar * T := mul_le_mul_of_nonneg_right hp1.le ht0
  have h2 : pStar * T ≤ 10590737 / 16785921 * (T : ℝ) := mul_le_mul_of_nonneg_right hp2.le ht0
  have h3 : 190537 / 301994 * (mIII T : ℝ) ≤ pStar * (mIII T : ℝ) :=
    mul_le_mul_of_nonneg_right hp1.le hm0
  have h4 : pStar * (mIII T : ℝ) ≤ 10590737 / 16785921 * (mIII T : ℝ) :=
    mul_le_mul_of_nonneg_right hp2.le hm0
  unfold wSK
  rw [K_cast]
  constructor <;> linarith

theorem wPosL0_mem {T : ℕ} (hT : 48000000 ≤ T) :
    0 ≤ wPosL0 T ∧ wPosL0 T ≤ 0.12174 * ((T : ℝ) + 2) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨hb1, hb2⟩ := b_bds T
  obtain ⟨hd1, hd2⟩ := d0_bds T
  obtain ⟨hl1, hl2⟩ := l_bds T
  obtain ⟨hp1, hp2⟩ := pStar_mem
  have he0 : (0 : ℝ) ≤ (d0III T : ℝ) + 32 := by positivity
  have h1 : 190537 / 301994 * ((d0III T : ℝ) + 32) ≤ pStar * ((d0III T : ℝ) + 32) :=
    mul_le_mul_of_nonneg_right hp1.le he0
  have h2 : pStar * ((d0III T : ℝ) + 32) ≤ 10590737 / 16785921 * ((d0III T : ℝ) + 32) :=
    mul_le_mul_of_nonneg_right hp2.le he0
  unfold wPosL0
  constructor <;> linarith

theorem wPosA_mem {T : ℕ} (hT : 48000000 ≤ T) :
    0 ≤ wPosA T ∧ wPosA T ≤ 0.82947 * ((T : ℝ) + 2) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hm0 : (0 : ℝ) ≤ (mIII T : ℝ) := by positivity
  obtain ⟨_, hm2⟩ := m_bds T
  obtain ⟨hx1, hx2⟩ := xs_bds T
  obtain ⟨hl1, hl2⟩ := l_bds T
  unfold wPosA
  constructor <;> linarith

theorem wPosB_mem {T : ℕ} (hT : 48000000 ≤ T) :
    0 ≤ wPosB T ∧ wPosB T ≤ 0.040539 * ((T : ℝ) + 2) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨hm1, hm2⟩ := m_bds T
  obtain ⟨hx1, hx2⟩ := xs_bds T
  unfold wPosB
  constructor <;> linarith

theorem wCntL0_mem {T : ℕ} (hT : 48000000 ≤ T) :
    0 ≤ wCntL0 T ∧ wCntL0 T ≤ 0.0030507 * ((T : ℝ) + 2) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hL1 := logb_two_three_gt
  obtain ⟨hp1, hp2⟩ := pStar_mem
  have hu0 : 0 ≤ (Real.logb 2 3 - 1) * (bIII T : ℝ) + 1 := by
    have : 0 ≤ (Real.logb 2 3 - 1) * (bIII T : ℝ) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hu : (Real.logb 2 3 - 1) * (bIII T : ℝ) + 1 ≤
      (1 - 190537 / 301994) * (0.0131 * (T : ℝ) + 32) + 301994 / 190537 := by
    have := wU_le' T; unfold wU at this; linarith
  have h1 : pStar * ((Real.logb 2 3 - 1) * (bIII T : ℝ) + 1) ≤
      10590737 / 16785921 * ((Real.logb 2 3 - 1) * (bIII T : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hp2.le hu0
  have h0 : 0 ≤ pStar * ((Real.logb 2 3 - 1) * (bIII T : ℝ) + 1) :=
    mul_nonneg (by linarith) hu0
  unfold wCntL0
  constructor <;> linarith

theorem wCntB_mem {T : ℕ} (hT : 48000000 ≤ T) :
    0 ≤ wCntB T ∧ wCntB T ≤ 0.0014802 * ((T : ℝ) + 2) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨hp1, hp2⟩ := pStar_mem
  have hv0 : (0 : ℝ) ≤ 0.002346 * (T : ℝ) + 1 := by positivity
  have h1 : pStar * (0.002346 * (T : ℝ) + 1) ≤ 10590737 / 16785921 * (0.002346 * (T : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hp2.le hv0
  have h0 : 0 ≤ pStar * (0.002346 * (T : ℝ) + 1) := mul_nonneg (by linarith) hv0
  unfold wCntB
  constructor <;> linarith

/-! ### The product of the 13 widths -/

/-- ∏ c_i, in the order of `strataIII`. -/
noncomputable def cProd : ℝ :=
  0.0048352 * 0.021001 * 0.021001 * 0.0014803 * 0.015676 * 0.015676 * 0.015676 * 0.12174 *
    0.82947 * 0.040539 * 0.0030507 * 0.021001 * 0.0014802

theorem cProd_pos : 0 < cProd := by unfold cProd; norm_num

theorem strata_step {a A b B : ℝ} (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩

/-- **The strata count**: 0 ≤ ∏ wX ≤ cProd·(T + 2)^13 for T ≥ 48e6. -/
theorem strataIII_mem {T : ℕ} (hT : 48000000 ≤ T) :
    0 ≤ strataIII T ∧ strataIII T ≤ cProd * ((T : ℝ) + 2) ^ 13 := by
  have h2 := strata_step (strata_step (wU_mem hT) (wCut_mem hT)) (wCut_mem hT)
  have h5 := strata_step (strata_step (strata_step h2 (wST_mem hT)) (wSK_mem hT)) (wSK_mem hT)
  have h8 := strata_step (strata_step (strata_step h5 (wSK_mem hT)) (wPosL0_mem hT)) (wPosA_mem hT)
  have h11 := strata_step (strata_step (strata_step h8 (wPosB_mem hT)) (wCntL0_mem hT))
    (wCut_mem hT)
  have h := strata_step h11 (wCntB_mem hT)
  unfold strataIII cProd
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-! ### The constants -/

set_option exponentiation.threshold 300 in
/-- The one rational comparison: cProd⁴·3.1416⁸·(96·3.1416)³ ≤ 2^(−272) (lg LHS ≈ −272.028).
(`norm_num` evaluates 2^272 only above Lean's default exponent threshold of 256.) -/
theorem K1_num : cProd ^ 4 * (3.1416 : ℝ) ^ 8 * (96 * 3.1416) ^ 3 ≤ ((2 : ℝ) ^ 272)⁻¹ := by
  unfold cProd; norm_num

/-- The same comparison in ℕ (cProd = 57627…4559 / 12207…0000 in lowest terms,
3.1416 = 3927/1250), checked by the kernel. -/
theorem K1_nat :
    57627110155863125502362857787151540625791672813854559 ^ 4 * 3927 ^ 11 * 96 ^ 3 * 2 ^ 272 ≤
      12207031250000000000000000000000000000000000000000000000000000000000000000000 ^ 4 *
        1250 ^ 11 := by
  decide +kernel

/-- cProd·π²·(96π)^(3/4) ≤ 2^(−68). -/
theorem K1_le : cProd * Real.pi ^ 2 * (96 * Real.pi) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (-68 : ℝ) := by
  have hc := cProd_pos
  have h0 : 0 ≤ cProd * Real.pi ^ 2 * (96 * Real.pi) ^ ((3 : ℝ) / 4) :=
    mul_nonneg (mul_nonneg hc.le (by positivity)) (by positivity)
  have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-68 : ℝ) := by positivity
  rw [← pow_le_pow_iff_left₀ h0 h1 (by norm_num : (4 : ℕ) ≠ 0)]
  have e0 : ((96 * Real.pi) ^ ((3 : ℝ) / 4)) ^ 4 = (96 * Real.pi) ^ 3 := by
    rw [← Real.rpow_natCast ((96 * Real.pi) ^ ((3 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 96 * Real.pi),
      show (3 : ℝ) / 4 * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e1 : (cProd * Real.pi ^ 2 * (96 * Real.pi) ^ ((3 : ℝ) / 4)) ^ 4 =
      cProd ^ 4 * Real.pi ^ 8 * (96 * Real.pi) ^ 3 := by
    rw [← e0]; ring
  have e2 : ((2 : ℝ) ^ (-68 : ℝ)) ^ 4 = ((2 : ℝ) ^ 272)⁻¹ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-68 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (-68 : ℝ) * ((4 : ℕ) : ℝ) = -((272 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [e1, e2]
  have hpi := Real.pi_lt_d4.le
  calc cProd ^ 4 * Real.pi ^ 8 * (96 * Real.pi) ^ 3
      ≤ cProd ^ 4 * (3.1416 : ℝ) ^ 8 * (96 * 3.1416) ^ 3 := by gcongr
    _ ≤ _ := K1_num

/-- 2^(z/L)·(4^(1/4)·√3)·2^1.70 = 2^(z/L + (1/2 + L/2) + 1.70). -/
theorem const_eq :
    (2 : ℝ) ^ (zStar / Real.logb 2 3) * ((4 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt 3) *
        (2 : ℝ) ^ (1.70 : ℝ) =
      (2 : ℝ) ^ (zStar / Real.logb 2 3 + (1 / 2 + Real.logb 2 3 / 2) + 1.70) := by
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [show (4 : ℝ) ^ ((1 : ℝ) / 4) = (2 * 2 : ℝ) ^ ((1 : ℝ) / 4) by norm_num,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add two_pos]
    norm_num
  have h3 : Real.sqrt 3 = (2 : ℝ) ^ (Real.logb 2 3 / 2) := by
    rw [Real.sqrt_eq_rpow, show Real.logb 2 3 / 2 = Real.logb 2 3 * (1 / 2) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
        (by norm_num : (0 : ℝ) < 3)]
  rw [h4, h3, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]

/-- z/L + (1/2 + L/2) + 1.70 < 3.481 (value 3.48056). -/
theorem const_exp_le : zStar / Real.logb 2 3 + (1 / 2 + Real.logb 2 3 / 2) + 1.70 ≤ 3.481 := by
  obtain ⟨hz1, hz2⟩ := zStar_mem
  obtain ⟨hp1, hp2⟩ := pStar_mem
  obtain ⟨hL1, hL2⟩ := logb_two_three_mem
  have e : zStar / Real.logb 2 3 = zStar * pStar := by rw [pStar_eq_inv, div_eq_mul_inv]
  have hzp : zStar * pStar ≤ 0.773583951831 * (10590737 / 16785921) :=
    mul_le_mul hz2.le hp2.le (by linarith) (by norm_num)
  rw [e]
  linarith

/-! ### The main bounds -/

/-- **P_III(T) ≤ 2^(−64.519)·(T + 2)^13.75 for every ℕ T ≥ 48e6.** -/
theorem PIII_le_sharp (T : ℕ) (hT : 48000000 ≤ T) :
    PIII T ≤ (2 : ℝ) ^ (-64.519 : ℝ) * ((T : ℝ) + 2) ^ (13.75 : ℝ) := by
  have ht : (48000000 : ℝ) ≤ T := by exact_mod_cast hT
  have hT2 : (0 : ℝ) < (T : ℝ) + 2 := by linarith
  obtain ⟨hW0, hW⟩ := strataIII_mem hT
  have hc := cProd_pos
  have hpi := Real.pi_gt_three
  have hE : (12 * (1 + 8 * Real.pi * (T : ℝ))) ^ ((3 : ℝ) / 4) ≤
      (96 * Real.pi) ^ ((3 : ℝ) / 4) * ((T : ℝ) + 2) ^ ((3 : ℝ) / 4) := by
    rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 96 * Real.pi) hT2.le]
    have hlin : 12 * (1 + 8 * Real.pi * (T : ℝ)) ≤ 96 * Real.pi * ((T : ℝ) + 2) := by linarith
    exact Real.rpow_le_rpow (by positivity) hlin (by norm_num)
  have hA : (2 : ℝ) ^ (zStar / Real.logb 2 3) * ((4 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt 3) *
      (2 : ℝ) ^ (1.70 : ℝ) ≤ (2 : ℝ) ^ (3.481 : ℝ) := by
    rw [const_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) const_exp_le
  have h13 : ((T : ℝ) + 2) ^ 13 * ((T : ℝ) + 2) ^ ((3 : ℝ) / 4) = ((T : ℝ) + 2) ^ (13.75 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hT2]
    norm_num
  set A := (2 : ℝ) ^ (zStar / Real.logb 2 3) * ((4 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt 3) *
      (2 : ℝ) ^ (1.70 : ℝ) with hAdef
  have hA0 : 0 < A := by rw [hAdef]; positivity
  have hEc : 0 ≤ (12 * (1 + 8 * Real.pi * (T : ℝ))) ^ ((3 : ℝ) / 4) := by positivity
  calc PIII T
      = strataIII T * (Real.pi ^ 2 * A * (12 * (1 + 8 * Real.pi * (T : ℝ))) ^ ((3 : ℝ) / 4)) := by
        unfold PIII constIII; rw [hAdef]; ring
    _ ≤ (cProd * ((T : ℝ) + 2) ^ 13) *
          (Real.pi ^ 2 * A * ((96 * Real.pi) ^ ((3 : ℝ) / 4) * ((T : ℝ) + 2) ^ ((3 : ℝ) / 4))) := by
        have hpA : 0 ≤ Real.pi ^ 2 * A := mul_nonneg (by positivity) hA0.le
        exact mul_le_mul hW (mul_le_mul_of_nonneg_left hE hpA) (mul_nonneg hpA hEc)
          (mul_nonneg hc.le (by positivity))
    _ = (cProd * Real.pi ^ 2 * (96 * Real.pi) ^ ((3 : ℝ) / 4)) * A *
          (((T : ℝ) + 2) ^ 13 * ((T : ℝ) + 2) ^ ((3 : ℝ) / 4)) := by ring
    _ ≤ (2 : ℝ) ^ (-68 : ℝ) * (2 : ℝ) ^ (3.481 : ℝ) * ((T : ℝ) + 2) ^ (13.75 : ℝ) := by
        rw [h13]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul K1_le hA hA0.le (by positivity)
    _ = (2 : ℝ) ^ (-64.519 : ℝ) * ((T : ℝ) + 2) ^ (13.75 : ℝ) := by
        rw [← Real.rpow_add two_pos]; norm_num

/-- **P_III(T) ≤ PIIIclean T = 2^(−64.431)·(T + 2)^13.75 for every ℕ T ≥ 48e6**
(the clean form used by `Ledger`). -/
theorem PIII_le_clean (T : ℕ) (hT : 48000000 ≤ T) : PIII T ≤ PIIIclean T := by
  unfold PIIIclean
  refine (PIII_le_sharp T hT).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- **Ledger, count form with the factor-list P_III**: for every ℕ T ≥ 48e6,
64(T+2)³·2^(α_D T) + 2²⁰(T+2)¹⁰·2^(α_IV T) + 2·P_III(T)·2^(α_new T) < 2^(GOAL·T). -/
theorem ledger_count_form_PIII (T : ℕ) (hT : 48000000 ≤ T) :
    64 * ((T : ℝ) + 2) ^ 3 * (2 : ℝ) ^ (H2 0.63241 * T) +
      2 ^ 20 * ((T : ℝ) + 2) ^ 10 * (2 : ℝ) ^ (alphaIV * T) +
      2 * PIII T * (2 : ℝ) ^ (alphaNew * T) <
      (2 : ℝ) ^ (GOAL * T) := by
  have h := ledger_count_form_nat T hT
  have hP := PIII_le_clean T hT
  unfold PIIIclean at hP
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (alphaNew * T) := Real.rpow_pos_of_pos two_pos _
  have h2 : 2 * PIII T * (2 : ℝ) ^ (alphaNew * T) ≤
      2 * ((2 : ℝ) ^ (-64.431 : ℝ) * ((T : ℝ) + 2) ^ (13.75 : ℝ)) * (2 : ℝ) ^ (alphaNew * T) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos.le
  linarith

end CollatzVerify.Effective4

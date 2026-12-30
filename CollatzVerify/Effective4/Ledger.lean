import CollatzVerify.Effective4.Exponents
import CollatzVerify.Effective4.LogT

/-!
# The counting ledger at lg N ≥ T0 = 48,000,000

Three lines, each M_i = (GOAL − α_i)·T − lg(prefactor_i), GOAL = .9488094:
* discards:  prefactor 64·(T + 2)³,               α_D = H₂(.63241);
* layout IV: prefactor 2²⁰·(T + 2)¹⁰,             α_IV = `alphaIV`;
* I–III:     prefactor 2·2^(−64.431)·(T + 2)^13.75, α_new = `alphaNew`.
  The factor 2 is the audit's cautious +1 bit for alternatives I and II (N_I + N_II ≤ N_III).

Proved for every real T ≥ T0 (and so for every ℕ T ≥ T0):
* `Mdisc_ge`, `MIV_ge`, `MIII_ge`: 2 ≤ M_i (planned values at T0: 193.9, 16477, 9.11);
* `ledger_lt_one`: 2^(−M_disc) + 2^(−M_IV) + 2^(−M_III) < 1 (in fact ≤ 3/4);
* `ledger_count_form`: 64(T+2)³·2^(α_D T) + 2²⁰(T+2)¹⁰·2^(α_IV T) + 2·P_III^clean(T)·2^(α_new T)
  < 2^(GOAL·T), the form the counting step consumes.

"For all T ≥ T0" comes from the slope bound `lg_le_slope'`: each M_i is its value at T0 plus a
positive slope (GOAL − α_i − c_i/33270000)·(T − T0).

**Scope of the I–III line.** `PIIIclean T = 2^(−64.431)·(T + 2)^13.75` is the recount's clean
form, used here as a *definition*. Every statement in this file is a hypothesis-free arithmetic
statement about that form. The inequality P_III(T) ≤ PIIIclean T, from the 13-factor stratum
list of REAUDIT_RECOUNT74, is step 2 of batch 3 (`PrefactorIII`) and is **not** proved here;
nor is the counting reduction to these three lines (STATUS.md §E).
-/

namespace CollatzVerify.Effective4

open Real CollatzVerify.Stopping CollatzVerify.Effective3

/-! ### Prefactors and margins -/

/-- Discards prefactor 64·(T + 2)³. -/
noncomputable def Pdisc (T : ℝ) : ℝ := 64 * (T + 2) ^ 3

/-- Layout-IV prefactor 2²⁰·(T + 2)¹⁰. -/
noncomputable def PIV (T : ℝ) : ℝ := 2 ^ 20 * (T + 2) ^ 10

/-- The recount's clean form of the I–III prefactor, 2^(−64.431)·(T + 2)^13.75 (a definition;
P_III ≤ this is step 2, not proved here). -/
noncomputable def PIIIclean (T : ℝ) : ℝ := (2 : ℝ) ^ (-64.431 : ℝ) * (T + 2) ^ (13.75 : ℝ)

/-- M_disc = (GOAL − H₂(.63241))·T − lg(64(T + 2)³). -/
noncomputable def Mdisc (T : ℝ) : ℝ := (GOAL - H2 0.63241) * T - Real.logb 2 (Pdisc T)

/-- M_IV = (GOAL − α_IV)·T − lg(2²⁰(T + 2)¹⁰). -/
noncomputable def MIV (T : ℝ) : ℝ := (GOAL - alphaIV) * T - Real.logb 2 (PIV T)

/-- M_III = (GOAL − α_new)·T − lg(2·PIIIclean T); the 2 is the +1 bit for alternatives I/II. -/
noncomputable def MIII (T : ℝ) : ℝ := (GOAL - alphaNew) * T - Real.logb 2 (2 * PIIIclean T)

/-! ### lg of the prefactors -/

theorem lg_Pdisc {T : ℝ} (hT : 0 < T + 2) :
    Real.logb 2 (Pdisc T) = 6 + 3 * Real.logb 2 (T + 2) := by
  have h64 : Real.logb 2 64 = 6 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  unfold Pdisc
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, h64]
  norm_num

theorem lg_PIV {T : ℝ} (hT : 0 < T + 2) :
    Real.logb 2 (PIV T) = 20 + 10 * Real.logb 2 (T + 2) := by
  unfold PIV
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two]
  norm_num

theorem lg_PIIIclean2 {T : ℝ} (hT : 0 < T + 2) :
    Real.logb 2 (2 * PIIIclean T) = 1 + (-64.431) + 13.75 * Real.logb 2 (T + 2) := by
  unfold PIIIclean
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (-64.431 : ℝ) := Real.rpow_pos_of_pos two_pos _
  have h2 : (0 : ℝ) < (T + 2) ^ (13.75 : ℝ) := Real.rpow_pos_of_pos hT _
  rw [Real.logb_mul two_ne_zero (mul_pos h1 h2).ne', Real.logb_mul h1.ne' h2.ne',
    Real.logb_rpow two_pos (by norm_num), Real.logb_rpow_eq_mul_logb_of_pos hT,
    Real.logb_self_eq_one one_lt_two]
  ring

/-! ### Each margin is at least 2 for every T ≥ T0 -/

/-- **Discards line**: M_disc(T) ≥ 2 for all real T ≥ 48e6 (value at T0 ≈ 193.9). -/
theorem Mdisc_ge {T : ℝ} (hT : 48000000 ≤ T) : 2 ≤ Mdisc T := by
  unfold Mdisc
  rw [lg_Pdisc (by linarith)]
  have hg := goal_sub_alphaD
  have hs := lg_le_slope' hT
  have hm : 0.000005759 * T ≤ (GOAL - H2 0.63241) * T :=
    mul_le_mul_of_nonneg_right hg.le (by linarith)
  linarith

/-- **Layout-IV line**: M_IV(T) ≥ 2 for all real T ≥ 48e6 (value at T0 ≈ 16477). -/
theorem MIV_ge {T : ℝ} (hT : 48000000 ≤ T) : 2 ≤ MIV T := by
  unfold MIV
  rw [lg_PIV (by linarith)]
  have hg := goal_sub_alphaIV
  have hs := lg_le_slope' hT
  have hm : 0.000349 * T ≤ (GOAL - alphaIV) * T :=
    mul_le_mul_of_nonneg_right hg.le (by linarith)
  linarith

/-- **I–III line** (clean form, with the +1 bit): M_III(T) ≥ 2 for all real T ≥ 48e6
(value at T0 ≈ 9.11). -/
theorem MIII_ge {T : ℝ} (hT : 48000000 ≤ T) : 2 ≤ MIII T := by
  unfold MIII
  rw [lg_PIIIclean2 (by linarith)]
  have hg := goal_sub_alphaNew
  have hs := lg_le_slope' hT
  have hm : 0.000006178 * T ≤ (GOAL - alphaNew) * T :=
    mul_le_mul_of_nonneg_right hg.le (by linarith)
  linarith

/-! ### The sum -/

theorem two_rpow_neg_le_quarter {M : ℝ} (h : 2 ≤ M) : (2 : ℝ) ^ (-M) ≤ 1 / 4 := by
  have hle := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (neg_le_neg h)
  have e : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
  rwa [e] at hle

/-- **Ledger**: for every real T ≥ 48e6, 2^(−M_disc) + 2^(−M_IV) + 2^(−M_III) < 1. -/
theorem ledger_lt_one {T : ℝ} (hT : 48000000 ≤ T) :
    (2 : ℝ) ^ (-Mdisc T) + (2 : ℝ) ^ (-MIV T) + (2 : ℝ) ^ (-MIII T) < 1 := by
  have h1 := two_rpow_neg_le_quarter (Mdisc_ge hT)
  have h2 := two_rpow_neg_le_quarter (MIV_ge hT)
  have h3 := two_rpow_neg_le_quarter (MIII_ge hT)
  linarith

/-- The ℕ form of `ledger_lt_one`. -/
theorem ledger_lt_one_nat (T : ℕ) (hT : 48000000 ≤ T) :
    (2 : ℝ) ^ (-Mdisc T) + (2 : ℝ) ^ (-MIV T) + (2 : ℝ) ^ (-MIII T) < 1 :=
  ledger_lt_one (by exact_mod_cast hT)

/-- P·2^(aT) = 2^(GOAL·T)·2^(−((GOAL − a)T − lg P)) for P > 0. -/
theorem pref_mul_rpow {P a T : ℝ} (hP : 0 < P) :
    P * (2 : ℝ) ^ (a * T) =
      (2 : ℝ) ^ (GOAL * T) * (2 : ℝ) ^ (-((GOAL - a) * T - Real.logb 2 P)) := by
  rw [← Real.rpow_add two_pos,
    show GOAL * T + -((GOAL - a) * T - Real.logb 2 P) = Real.logb 2 P + a * T by ring,
    Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hP]

/-- **Ledger, count form**: for every real T ≥ 48e6,
64(T+2)³·2^(α_D T) + 2²⁰(T+2)¹⁰·2^(α_IV T) + 2·2^(−64.431)(T+2)^13.75·2^(α_new T) < 2^(GOAL·T). -/
theorem ledger_count_form {T : ℝ} (hT : 48000000 ≤ T) :
    64 * (T + 2) ^ 3 * (2 : ℝ) ^ (H2 0.63241 * T) +
      2 ^ 20 * (T + 2) ^ 10 * (2 : ℝ) ^ (alphaIV * T) +
      2 * ((2 : ℝ) ^ (-64.431 : ℝ) * (T + 2) ^ (13.75 : ℝ)) * (2 : ℝ) ^ (alphaNew * T) <
      (2 : ℝ) ^ (GOAL * T) := by
  have hT2 : 0 < T + 2 := by linarith
  have p1 : 0 < Pdisc T := by unfold Pdisc; positivity
  have p2 : 0 < PIV T := by unfold PIV; positivity
  have p3 : 0 < 2 * PIIIclean T := by
    unfold PIIIclean
    exact mul_pos two_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hT2 _))
  have e1 : Pdisc T * (2 : ℝ) ^ (H2 0.63241 * T) = (2 : ℝ) ^ (GOAL * T) * (2 : ℝ) ^ (-Mdisc T) :=
    pref_mul_rpow p1
  have e2 : PIV T * (2 : ℝ) ^ (alphaIV * T) = (2 : ℝ) ^ (GOAL * T) * (2 : ℝ) ^ (-MIV T) :=
    pref_mul_rpow p2
  have e3 : 2 * PIIIclean T * (2 : ℝ) ^ (alphaNew * T) =
      (2 : ℝ) ^ (GOAL * T) * (2 : ℝ) ^ (-MIII T) :=
    pref_mul_rpow p3
  unfold Pdisc PIV PIIIclean at *
  rw [e1, e2, e3]
  have hG : (0 : ℝ) < (2 : ℝ) ^ (GOAL * T) := Real.rpow_pos_of_pos two_pos _
  have hsum := mul_lt_mul_of_pos_left (ledger_lt_one hT) hG
  calc _ = (2 : ℝ) ^ (GOAL * T) *
        ((2 : ℝ) ^ (-Mdisc T) + (2 : ℝ) ^ (-MIV T) + (2 : ℝ) ^ (-MIII T)) := by ring
    _ < (2 : ℝ) ^ (GOAL * T) * 1 := hsum
    _ = _ := mul_one _

/-- The ℕ form of `ledger_count_form`. -/
theorem ledger_count_form_nat (T : ℕ) (hT : 48000000 ≤ T) :
    64 * ((T : ℝ) + 2) ^ 3 * (2 : ℝ) ^ (H2 0.63241 * T) +
      2 ^ 20 * ((T : ℝ) + 2) ^ 10 * (2 : ℝ) ^ (alphaIV * T) +
      2 * ((2 : ℝ) ^ (-64.431 : ℝ) * ((T : ℝ) + 2) ^ (13.75 : ℝ)) * (2 : ℝ) ^ (alphaNew * T) <
      (2 : ℝ) ^ (GOAL * T) :=
  ledger_count_form (by exact_mod_cast hT)

end CollatzVerify.Effective4

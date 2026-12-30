import CollatzVerify.Effective4.Exponents
import CollatzVerify.Effective4.LogT
import CollatzVerify.Effective4.Ledger
import CollatzVerify.Effective4.PrefactorIII

/-!
# Axiom check for `CollatzVerify.Effective4`

Prints the axioms of every theorem of batch 3 (the ledger exponents, the log₂(T+2) slope
bound, the counting ledger at T ≥ 48,000,000 and the lines I–III prefactor). Expected: only
`propext`, `Classical.choice`, `Quot.sound` (or a subset).
-/

open CollatzVerify.Effective4

#print axioms alphaIV_lt
#print axioms alphaIV_gt
#print axioms alphaNew_lt
#print axioms alphaNew_gt
#print axioms goal_sub_alphaD
#print axioms goal_sub_alphaIV
#print axioms goal_sub_alphaNew
#print axioms T0_pow_lt
#print axioms lg_T0_lt
#print axioms lg_le_slope
#print axioms lg_le_slope'
#print axioms lg_Pdisc
#print axioms lg_PIV
#print axioms lg_PIIIclean2
#print axioms Mdisc_ge
#print axioms MIV_ge
#print axioms MIII_ge
#print axioms two_rpow_neg_le_quarter
#print axioms ledger_lt_one
#print axioms ledger_lt_one_nat
#print axioms pref_mul_rpow
#print axioms ledger_count_form
#print axioms ledger_count_form_nat
#print axioms L_mul_pStar
#print axioms m_bds
#print axioms K_cast
#print axioms d0_bds
#print axioms l_bds
#print axioms b_bds
#print axioms xs_bds
#print axioms wU_le'
#print axioms wU_mem
#print axioms wCut_mem
#print axioms wST_mem
#print axioms wSK_mem
#print axioms wPosL0_mem
#print axioms wPosA_mem
#print axioms wPosB_mem
#print axioms wCntL0_mem
#print axioms wCntB_mem
#print axioms cProd_pos
#print axioms strata_step
#print axioms strataIII_mem
#print axioms K1_num
#print axioms K1_nat
#print axioms K1_le
#print axioms const_eq
#print axioms const_exp_le
#print axioms PIII_le_sharp
#print axioms PIII_le_clean
#print axioms ledger_count_form_PIII

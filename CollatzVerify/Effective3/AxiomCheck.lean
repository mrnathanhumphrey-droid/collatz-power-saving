import CollatzVerify.Effective3.Log3Bounds
import CollatzVerify.Effective3.EntropyBounds
import CollatzVerify.Effective3.MomentRecurrence
import CollatzVerify.Effective3.RatePassages

/-!
# Axiom check for `CollatzVerify.Effective3`

Prints the axioms of every main theorem of batch 2 (log₂3 / log 2 enclosures, entropy
constants, the R104 Lemma 1 fourth-moment recurrence, the rate lemma and the two rate
passages). Expected: only `propext`, `Classical.choice`, `Quot.sound` (or a subset).
-/

open CollatzVerify.Effective3

-- Log3Bounds
#print axioms log_one_sub_mem
#print axioms log_two_gt
#print axioms log_two_lt
#print axioms two_pow_lt_three_pow_c14
#print axioms three_pow_lt_two_pow_c13
#print axioms logb_two_three_mem
#print axioms logb_two_three_mem_dec
#print axioms pStar_mem
#print axioms lt_logb_two_of_series
#print axioms logb_two_lt_of_series
-- EntropyBounds
#print axioms logb_L_mem
#print axioms logb_Lm1_mem
#print axioms H2_pStar_eq
#print axioms zStar_eq
#print axioms zStar_mem
#print axioms H2_pStar_mem
#print axioms rStar_mem
#print axioms kappa_mem
#print axioms H2_63241_lt
-- MomentRecurrence
#print axioms Moment.fhat_push
#print axioms Moment.D4_eq_D4_add_J4
#print axioms Moment.inner_sum_bound
#print axioms Moment.J4_gen_le
#print axioms Moment.moment_step_a
#print axioms Moment.moment_step_b
#print axioms Moment.rate_lemma
-- RatePassages
#print axioms rate_ineq_two
#print axioms rate_ineq_three
#print axioms D2_rate
#print axioms D3_rate

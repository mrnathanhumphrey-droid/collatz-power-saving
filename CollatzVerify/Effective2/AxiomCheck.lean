import CollatzVerify.Effective2.LTE
import CollatzVerify.Effective2.MixedProgression
import CollatzVerify.Effective2.ClusterStep
import CollatzVerify.Effective2.TernaryProjection
import CollatzVerify.Effective2.Survivor

/-!
# Axiom check for `CollatzVerify.Effective2`

Prints the axioms of every main theorem of the effective-side batch 1 (lifting the exponent,
R109 Lemma 3 mixed progressions, R109 (25)–(26) cluster step, R109 Lemma 2 and the
waiting-time identity, and the survivor inequality). Expected: only `propext`,
`Classical.choice`, `Quot.sound` (or a subset).
-/

open CollatzVerify.Effective2

#print axioms v2_nine_pow_sub_one
#print axioms v3_neg_two_pow_sub_one
#print axioms orderOf_two_zmod_three_pow
#print axioms two_pow_three_pow_eq_neg_one
#print axioms mixed_progression_injective
#print axioms mixed_progression_capacity_exact
#print axioms cluster_step_iff
#print axioms cluster_step_min
#print axioms cluster_e_coprime_six
#print axioms cluster_step_valuations
#print axioms cluster_step_valuation_needs_primitivity
#print axioms Aval_eq_sum
#print axioms Aval_injective
#print axioms three_mul_Aval_le_of_retained
#print axioms Aval_le_of_retained
#print axioms fibre_card_le
#print axioms gaps_append_one_zeros
#print axioms gaps_replicate_false
#print axioms gaps_injective
#print axioms Aval_eq_waitSum
#print axioms Aval_mul_inv_two_pow
#print axioms survivor_pow_bound
#print axioms survivor_C_bound
#print axioms survivor_two_pow_le
#print axioms survivor_retained_ineq
#print axioms survivor_odd_count_ge
#print axioms survivor_parityWord_retained

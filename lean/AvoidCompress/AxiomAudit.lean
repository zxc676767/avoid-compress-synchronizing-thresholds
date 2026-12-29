module

public import AvoidCompress.ExtremalFunctions

@[expose] public section

/-!
# Comprehensive Axiom Audit for `AvoidCompress`

Machine-checked verification via `#guard_msgs in #print axioms` that every numbered Lemma,
Proposition, Corollary, and Theorem in `main.tex`—including the literal `ℕ`-valued extremal
function formulations on `tau`, `resetThreshold`, `fSc2`, `fSync`, and `fGen`—depends solely on
Lean 4's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
-/

namespace AvoidCompress.AxiomAudit

/-! ## Section 2: Preliminaries (Lemma 2.1 & Proposition 2.2) -/

/--
info: 'AvoidCompress.Semiautomaton.isSynchronizing_iff_pairsSynchronizable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.isSynchronizing_iff_pairsSynchronizable

/-- info: 'AvoidCompress.Semiautomaton.IsSynchronizing.isCompressible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.IsSynchronizing.isCompressible

/-- info: 'AvoidCompress.Semiautomaton.isAvoidable_of_sc_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.isAvoidable_of_sc_sync

/-! ## Section 3: Dual Universal Upper Bounds (Lemma 3.1, Theorem 3.2, Theorem 1.3, Corollary 1.4) -/

/-- info: 'AvoidCompress.Semiautomaton.sum_pushWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.sum_pushWord

/--
info: 'AvoidCompress.Semiautomaton.pushWord_eq_zero_of_notMem_evalSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.pushWord_eq_zero_of_notMem_evalSet

/--
info: 'AvoidCompress.Semiautomaton.pushLetter_indVec_of_no_compress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.pushLetter_indVec_of_no_compress

/--
info: 'AvoidCompress.Semiautomaton.subspace_avoid_or_compress_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.subspace_avoid_or_compress_bound

/--
info: 'AvoidCompress.Semiautomaton.sync_avoid_or_compress_subspace_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.sync_avoid_or_compress_subspace_bound

/-- info: 'AvoidCompress.frankl_skew_set_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.frankl_skew_set_pairs

/-- info: 'AvoidCompress.Semiautomaton.subset_compress_frankl_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.subset_compress_frankl_bound

/--
info: 'AvoidCompress.Semiautomaton.sync_avoid_or_compress_combined_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.sync_avoid_or_compress_combined_bound

/-- info: 'AvoidCompress.Semiautomaton.pin_frankl_reset_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.pin_frankl_reset_bound

/-! ## Section 4: General Upper Bounds at Coranks 0, 1, 2 (Lemmas 4.1–4.2, Prop. 4.3, Cor. 4.4) -/

/--
info: 'AvoidCompress.Semiautomaton.colliding_pair_of_card_image_pred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.colliding_pair_of_card_image_pred

/-- info: 'AvoidCompress.Semiautomaton.corank_zero_general_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.corank_zero_general_upper

/-- info: 'AvoidCompress.Semiautomaton.corank_one_general_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.corank_one_general_upper

/--
info: 'AvoidCompress.Semiautomaton.exists_four_transversals_of_card_image_sub_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.exists_four_transversals_of_card_image_sub_two

/--
info: 'AvoidCompress.Semiautomaton.incompressible_corank_two_avoid_le_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.incompressible_corank_two_avoid_le_three

/-- info: 'AvoidCompress.Semiautomaton.corank_two_general_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.corank_two_general_upper

/-! ## Section 5: Extremal Binary Families (Propositions 5.1 & 5.2) -/

/-- info: 'AvoidCompress.cycleLatchAut_stronglyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.cycleLatchAut_stronglyConnected

/-- info: 'AvoidCompress.cycleLatchAut_synchronizing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.cycleLatchAut_synchronizing

/-- info: 'AvoidCompress.cycleLatchAut_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.cycleLatchAut_lower

/-- info: 'AvoidCompress.funnelAut_stronglyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.funnelAut_stronglyConnected

/-- info: 'AvoidCompress.funnelAut_synchronizing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.funnelAut_synchronizing

/-- info: 'AvoidCompress.funnelAut_gap_two_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.funnelAut_gap_two_lower

/-- info: 'AvoidCompress.funnelAut_gap_three_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.funnelAut_gap_three_lower

/-! ## Section 6: Cycle-Splicing & Classification (Lemmas 6.1–6.2 & Relational Theorems) -/

/-- info: 'AvoidCompress.splicedFromNat_stronglyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.splicedFromNat_stronglyConnected

/-- info: 'AvoidCompress.splicedFromNat_eval_of_safeBaseRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.splicedFromNat_eval_of_safeBaseRun

/-- info: 'AvoidCompress.splicedFromNat_avoid_compress_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.splicedFromNat_avoid_compress_lower

/-- info: 'AvoidCompress.splicedFromNat_synchronizing_of_out_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.splicedFromNat_synchronizing_of_out_exit

/-- info: 'AvoidCompress.theorem2_corank_zero_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem2_corank_zero_exact

/-- info: 'AvoidCompress.theorem2_corank_one_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem2_corank_one_exact

/-- info: 'AvoidCompress.theorem3_corank_two_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem3_corank_two_exact

/-- info: 'AvoidCompress.theorem2_corank_zero_universal_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem2_corank_zero_universal_exact

/-- info: 'AvoidCompress.theorem2_corank_one_universal_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem2_corank_one_universal_exact

/-- info: 'AvoidCompress.theorem3_corank_two_universal_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem3_corank_two_universal_exact

/-- info: 'AvoidCompress.theorem4_gap_one_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem4_gap_one_exact

/-- info: 'AvoidCompress.theorem4_gap_two_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem4_gap_two_exact

/-- info: 'AvoidCompress.theorem4_gap_three_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem4_gap_three_exact

/-- info: 'AvoidCompress.theorem_corank_three_exact_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem_corank_three_exact_le_nine

/-- info: 'AvoidCompress.theorem_corank_three_bounds_ge_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem_corank_three_bounds_ge_ten

/-- info: 'AvoidCompress.theorem5_complete_classification_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem5_complete_classification_le_seven

/-- info: 'AvoidCompress.theorem5_complete_classification_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem5_complete_classification_le_eight

/-- info: 'AvoidCompress.theorem5_complete_classification_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem5_complete_classification_le_nine

/-! ## Literal Extremal-Function Statements (`tau`, `resetThreshold`, `fSc2`, `fSync`, `fGen`) -/

/-- info: 'AvoidCompress.Semiautomaton.resetThreshold_le_pin_frankl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.resetThreshold_le_pin_frankl

/-- info: 'AvoidCompress.fGen_le_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.fGen_le_sub

/-- info: 'AvoidCompress.fSync_le_min_frankl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.fSync_le_min_frankl

/-- info: 'AvoidCompress.fSc2_le_fSync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.fSc2_le_fSync

/-- info: 'AvoidCompress.fSc2_le_fGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.fSc2_le_fGen

/-- info: 'AvoidCompress.tau_le_fGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.tau_le_fGen

/-- info: 'AvoidCompress.tau_le_fSync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.tau_le_fSync

/-- info: 'AvoidCompress.tau_le_fSc2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.tau_le_fSc2

/-- info: 'AvoidCompress.fGen_corank_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.fGen_corank_two_le

/-- info: 'AvoidCompress.corank_zero_f_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.corank_zero_f_eq

/-- info: 'AvoidCompress.corank_one_f_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.corank_one_f_eq

/-- info: 'AvoidCompress.corank_two_f_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.corank_two_f_eq

/-- info: 'AvoidCompress.gap_one_f_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.gap_one_f_eq

/-- info: 'AvoidCompress.gap_two_f_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.gap_two_f_eq

/-- info: 'AvoidCompress.gap_three_f_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.gap_three_f_eq

/-- info: 'AvoidCompress.corank_three_f_eq_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.corank_three_f_eq_le_nine

/-- info: 'AvoidCompress.corank_three_f_sandwich_ge_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.corank_three_f_sandwich_ge_ten

/-- info: 'AvoidCompress.complete_classification_f_eq_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.complete_classification_f_eq_le_eight

/-- info: 'AvoidCompress.complete_classification_f_eq_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.complete_classification_f_eq_le_nine

end AvoidCompress.AxiomAudit

end

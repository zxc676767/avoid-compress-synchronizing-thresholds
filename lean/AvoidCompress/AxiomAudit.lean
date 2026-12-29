module

public import AvoidCompress.CorankTwoAndClassification
public import AvoidCompress.CorankThree

@[expose] public section

/-!
# Axiom Audit for `AvoidCompress`

Machine-checked verification via `#guard_msgs in #print axioms` that every major theorem in
`AvoidCompress` depends solely on Lean 4's standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx` and zero custom axioms.
-/

namespace AvoidCompress.AxiomAudit

/--
info: 'AvoidCompress.Semiautomaton.isSynchronizing_iff_pairsSynchronizable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.isSynchronizing_iff_pairsSynchronizable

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

/-- info: 'AvoidCompress.Semiautomaton.corank_zero_general_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.corank_zero_general_upper

/-- info: 'AvoidCompress.Semiautomaton.corank_one_general_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.Semiautomaton.corank_one_general_upper

/-- info: 'AvoidCompress.theorem2_corank_zero_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem2_corank_zero_exact

/-- info: 'AvoidCompress.theorem2_corank_one_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem2_corank_one_exact

/-- info: 'AvoidCompress.theorem3_corank_two_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem3_corank_two_exact

/-- info: 'AvoidCompress.theorem4_gap_one_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem4_gap_one_exact

/-- info: 'AvoidCompress.theorem4_gap_two_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem4_gap_two_exact

/-- info: 'AvoidCompress.theorem4_gap_three_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem4_gap_three_exact

/-- info: 'AvoidCompress.theorem5_complete_classification_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem5_complete_classification_le_seven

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

/-- info: 'AvoidCompress.theorem2_corank_zero_universal_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem2_corank_zero_universal_exact

/-- info: 'AvoidCompress.theorem2_corank_one_universal_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem2_corank_one_universal_exact

/-- info: 'AvoidCompress.theorem3_corank_two_universal_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem3_corank_two_universal_exact

/-- info: 'AvoidCompress.theorem_corank_three_exact_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem_corank_three_exact_le_nine

/-- info: 'AvoidCompress.theorem_corank_three_bounds_ge_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem_corank_three_bounds_ge_ten

/-- info: 'AvoidCompress.theorem5_complete_classification_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem5_complete_classification_le_eight

/-- info: 'AvoidCompress.theorem5_complete_classification_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AvoidCompress.theorem5_complete_classification_le_nine

end AvoidCompress.AxiomAudit

end

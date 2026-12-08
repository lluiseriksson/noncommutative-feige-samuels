import FeigeMatrix

/-!
# Exhaustive Axiom Audit for `FeigeMatrix`

Prints the axiom dependencies of EVERY theorem in `FeigeMatrix.lean` (20/20 theorems).
Expected result: zero `sorryAx`, zero `native_decide` (1 axiom-free, 2 `[propext]`,
12 `[propext, Quot.sound]`, 5 `[propext, Classical.choice, Quot.sound]`).
-/

#print axioms FeigeMatrix.list_cauchy_schwarz
#print axioms FeigeMatrix.traceless_frobenius_core
#print axioms FeigeMatrix.block_frobenius_positive_margin
#print axioms FeigeMatrix.two_matrix_inhom_discriminant
#print axioms FeigeMatrix.dft_beats_sic_povm_all_d
#print axioms FeigeMatrix.quantum_beats_vectorial_n2_all_d
#print axioms FeigeMatrix.helly_abel_book_inequality
#print axioms FeigeMatrix.helly_abel_no_simultaneous_gap
#print axioms FeigeMatrix.helly_bilinear_equiv
#print axioms FeigeMatrix.linear_increment_lower_bound
#print axioms FeigeMatrix.weighted_inc_sum_ge
#print axioms FeigeMatrix.two_vec_all_d_halfspace_equiv
#print axioms FeigeMatrix.two_vec_all_d_collapse_bound
#print axioms FeigeMatrix.constant_trace_hs_radius_sq
#print axioms FeigeMatrix.traceless_frob_ceiling_cancellation
#print axioms FeigeMatrix.qubit_caratheodory_ceiling_exact
#print axioms FeigeMatrix.multi_matrix_quantum_separation_witnesses
#print axioms FeigeMatrix.scalar_feige_collapses_all_d_ge_2
#print axioms FeigeMatrix.rank1_collapse_when_d_ge_n_plus_1
#print axioms FeigeMatrix.block_frobenius_beats_trace_bound

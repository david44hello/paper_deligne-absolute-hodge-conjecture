# Kernel axiom audit

Lean reported dependencies for 30 distinct declarations in 30 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `AbsoluteHodge.block_diagonal_mt_factor_projection` | 16 | `Quot.sound`, `propext` |
| `AbsoluteHodge.complex_conjugation_tate_twist_and_K0_reduction` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.countable_orbit_implies_algebraic` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.differential_operator_commutator_rigidity` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.dyadic_consecutive_determinant_rationality` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.finite_orbit_and_char0_galois_descent` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.griffiths_transversality_closure` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.hodge_locus_baire_maximality_bijection` | 13 | None |
| `AbsoluteHodge.hodge_riemann_gram_rationality_criterion` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.homogeneous_degree_taylor_separation` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.kummer_path_difference_and_splitting` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.mumford_tate_stabilizer_conjugation` | 15 | `Quot.sound`, `propext` |
| `AbsoluteHodge.nv_absolute_hodge_input` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.nv_hodge_loci_input` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.nv_hodge_tensor_input` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.nv_mumford_tate_input` | 25 | `Quot.sound`, `propext` |
| `AbsoluteHodge.nv_paired_flag_input` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.odd_denominator_saturated_line_and_dr_lock` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.poincare_kunneth_weight_zero_tensor_bookkeeping` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.prop_5_1_paired_flag_generation` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.pullback_reduction_from_number_field` | 2 | None |
| `AbsoluteHodge.seed_intersection_det_and_height_budget` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.shear_matrix_graph_isomorphism` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.short_graph_marker_threshold_arithmetic` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.specialization_and_flag_forcing_reconstruction` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.thm_1_1_absolute_hodge_and_2adic` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.thm_1_2_weight_zero_hodge_tensors` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.thm_1_3_hodge_loci_equivariance_and_descent` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `AbsoluteHodge.thm_1_4_mumford_tate_conjugation` | 30 | `Quot.sound`, `propext` |
| `AbsoluteHodge.wire_size_and_arrow_test_calculus` | 4 | `Classical.choice`, `Quot.sound`, `propext` |

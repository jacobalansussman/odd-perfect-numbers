import OddPerfect.Paper.Manuscript
import OddPerfect.Paper.UniversalDigraphEngine
import OddPerfect.Paper.CycleRank73c
import OddPerfect.Paper.PrimeGraphJ1Patch
import OddPerfect.Paper.V79OpenAIABCBridge
import OddPerfect.Paper.SplitRowAndMod420
import OddPerfect.Paper.SplitRowCert
import OddPerfect.Paper.Cyclotomic3DObstructions
import OddPerfect.Paper.A19ResidueCore
import OddPerfect.Paper.Wall2ExactBarriers
import OddPerfect.Paper.CompositeFM48AndPigeonhole
import OddPerfect.Paper.FM48TelescopingAndA42
import OddPerfect.Paper.BGKReciprocalTransfer
import OddPerfect.Paper.SplitRowPrimesCert
import OddPerfect.Paper.Wall3AnchorAndLadder
import OddPerfect.Paper.TheoremA43Universal2Adic
import OddPerfect.Paper.BSplit24Final
import OddPerfect.Paper.BSplit246Final
import OddPerfect.Paper.Model3ADivVieta
import OddPerfect.Paper.KFoldCollisionBarrier
import OddPerfect.Paper.HigherPowerMultisetBarrier
import OddPerfect.Paper.TwoAdicQuarticNorm
import OddPerfect.Paper.Wall3StarCollapse
import OddPerfect.Paper.UltrametricRatioRigidity
import OddPerfect.Paper.Wall2SparsityCascades
import OddPerfect.Paper.Wall3UniversalR1Closure
import OddPerfect.Paper.BalancedD18Closure
import OddPerfect.Paper.Wall3R2AndSubpolyBridge
import OddPerfect.Paper.BalancedD12AndR2Surplus
import OddPerfect.Paper.ReciprocalPairCRTBarrier
import OddPerfect.Paper.BSplitNatPerfectAdapter
import OddPerfect.Paper.TuranKubiliusFixedDivisor

/-!
# Verification entry point

The declarations below are checked for axiom dependencies. Their types specify
the precise assumptions. In particular, the graph counting results take numerical
hypotheses and the abc interface is a parameter in this project.
-/

-- 1. V79 Prime-Multiplier Transfer ↔ OpenAI explicit_abc_bound (P^16 ≤ K * N^5)
#print axioms OddPerfect.Paper.V79Bridge.openai_explicit_abc_implies_ABC1001
#print axioms OddPerfect.Paper.V79Bridge.odd_perfect_five_sixteenths_from_openai_abc
#print axioms OddPerfect.Paper.V79Bridge.prime_multiplier_transfer_from_openai_abc

-- 2. Universal Digraph Engine (B-SCC, B-COLLAPSE, B-DIR-CHEEGER, B-UNIV-M)
#print axioms OddPerfect.Paper.Digraph.opn_graph_cut_positive
#print axioms OddPerfect.Paper.Digraph.tree_to_subgraph_collapse
#print axioms OddPerfect.Paper.Digraph.directed_cheeger_q_harvesting
#print axioms OddPerfect.Paper.Digraph.universal_M_bounded_depth1_identity
#print axioms OddPerfect.Paper.Digraph.universal_M_bounded_exp_growth
#print axioms OddPerfect.Paper.Digraph.coarea_bdy
#print axioms OddPerfect.Paper.Digraph.universal_M_bounded_bdy_depth1_identity
#print axioms OddPerfect.Paper.Digraph.universal_M_bounded_bdy_exp_growth

-- 3. Universal Cycle-Rank (73c - 4, 70c - 44, Pure-One-Way 5c - 3 + 3 r_rec) & Prime-Graph Page 6 j=1 Patch + Page 3 Padé
#print axioms OddPerfect.Paper.CycleRank.deg2_path_oneway_monotone
#print axioms OddPerfect.Paper.CycleRank.deg2_leaf_path_all_reciprocal
#print axioms OddPerfect.Paper.CycleRank.prime_graph_73c_counting
#print axioms OddPerfect.Paper.CycleRank.euler_leaf_deg2_mod_contradiction
#print axioms OddPerfect.Paper.CycleRank.prime_graph_70c_counting
#print axioms OddPerfect.Paper.CycleRank.pure_oneway_5c_and_6omega_bounds
#print axioms OddPerfect.Paper.CycleRank.pure_oneway_5c_self_contained
#print axioms OddPerfect.Paper.PrimeGraphPatch.lr_predecessor_obstruction
#print axioms OddPerfect.Paper.PrimeGraphPatch.prime_graph_page6_j1_impossible
#print axioms OddPerfect.Paper.PrimeGraphPatch.lr_predecessor_obstruction
#print axioms OddPerfect.Paper.PrimeGraphPatch.prime_graph_page6_j1_impossible_modEq
#print axioms OddPerfect.Paper.PrimeGraphPatch.pade1_poly_dvd_cube
#print axioms OddPerfect.Paper.PrimeGraphPatch.pade2_poly_dvd_fifth
#print axioms OddPerfect.Paper.PrimeGraphPatch.padeQ2_pos

-- 4. Bounded-Exponent Branching, Mod-420, Large-Q, & Patched Split-Row Soundness
#print axioms OddPerfect.Paper.SplitRow.mod420_impossible_count_eq_15
#print axioms OddPerfect.Paper.SplitRow.large_Q_sum_formula
#print axioms OddPerfect.Paper.SplitRow.G3Nat_G5Nat_not_prime
#print axioms OddPerfect.Paper.SplitRow.mod41_pure_chains_empty
#print axioms OddPerfect.Paper.SplitRow.mod73_Q109_all_chains_terminate
#print axioms OddPerfect.Paper.SplitRow.branching_b_le_1_abundancy_contradiction
#print axioms OddPerfect.Paper.SplitRowCert.superquad_tail_prod_bound
#print axioms OddPerfect.Paper.SplitRowCert.RefuteTree.sound
#print axioms OddPerfect.Paper.SplitRowCert.b_le_2_core_ub_exclusions
#print axioms OddPerfect.Paper.SplitRowCert.b_le_2_core_lb_exclusions
#print axioms OddPerfect.Paper.SplitRowCert.sharp_near_miss_witnesses

-- 5. Algebraic Exceptional Loci (A19 Residue Core, A7, A34, A37, A38, Sharp Phi_5/Phi_7)
#print axioms OddPerfect.Paper.Cyclotomic3D.phi5_2star_lt_3xy
#print axioms OddPerfect.Paper.Cyclotomic3D.phi7_2star_lt_3xy2
#print axioms OddPerfect.Paper.Cyclotomic3D.palindromic_cofactor_duality
#print axioms OddPerfect.Paper.Cyclotomic3D.res_468_pos_mod2_kill
#print axioms OddPerfect.Paper.Cyclotomic3D.res_468_neg_mod2_kill
#print axioms OddPerfect.Paper.Cyclotomic3D.a38_610_no_sol_mod11
#print axioms OddPerfect.Paper.Cyclotomic3D.phiGeom_deriv_at_one_val
#print axioms OddPerfect.Paper.Cyclotomic3D.M5_no_root_mod3
#print axioms OddPerfect.Paper.A19Core.phiG_deriv_bezout
#print axioms OddPerfect.Paper.A19Core.a19_sq_dvd_phiG_implies_dvd_deriv
#print axioms OddPerfect.Paper.A19Core.a19_residue_inverse_congruence
#print axioms OddPerfect.Paper.A19Core.a7_square_discriminant_impossible
#print axioms OddPerfect.Paper.A19Core.a7_delta_not_square

-- 6. Wall-2 Exact Barriers, Subgroup-Pigeonhole, & Composite-Exponent FM48 Sandwiches
#print axioms OddPerfect.Paper.Wall2.cut_leakage_pigeonhole
#print axioms OddPerfect.Paper.Wall2.dual_local_min_law
#print axioms OddPerfect.Paper.Wall2.forest_vertex_bound
#print axioms OddPerfect.Paper.Wall2.compact_2tier_abundancy_gt_log2
#print axioms OddPerfect.Paper.Wall2.parseval_kakeya_collapse
#print axioms OddPerfect.Paper.Wall2.complete_period_coset_count
#print axioms OddPerfect.Paper.Wall2.complete_period_blocks_count
#print axioms OddPerfect.Paper.CompositeFM48.wraparound_multiset_pigeonhole
#print axioms OddPerfect.Paper.CompositeFM48.phi_sq_not_mth_pow
#print axioms OddPerfect.Paper.CompositeFM48.disc_k_not_square

-- 7. Compressed FM48 Telescoping, Crossing-Heavy Kill, & Theorem A42 (3,5;7) Core
#print axioms OddPerfect.Paper.FM48AndA42.universal_crossing_heavy_kill
#print axioms OddPerfect.Paper.FM48AndA42.dyadic_linear_sum_le_two
#print axioms OddPerfect.Paper.FM48AndA42.fm48_telescoping_base_ineq
#print axioms OddPerfect.Paper.FM48AndA42.exact_telescoping_recurrence
#print axioms OddPerfect.Paper.FM48AndA42.a42_simultaneous_nonconst
#print axioms OddPerfect.Paper.FM48AndA42.a42_unique_357_triple_le_11

-- 8. BGK Reciprocal-Pair Scarcity & Unified One-Way Flow Reduction
#print axioms OddPerfect.Paper.BGKTransfer.composite_geomSum_dvd_orderOf
#print axioms OddPerfect.Paper.BGKTransfer.nth_roots_zmod_card_le
#print axioms OddPerfect.Paper.BGKTransfer.edges_card_eq_recip_add_oneWay
#print axioms OddPerfect.Paper.BGKTransfer.even_recipEdges_card
#print axioms OddPerfect.Paper.BGKTransfer.unified_one_way_flow_concentration
#print axioms OddPerfect.Paper.BGKTransfer.one_way_mass_lower_bound

-- 9. Pure-Kernel Lucas-Pratt Primality Engine & 22 Split-Row Primes (up to 502,628,805,631)
#print axioms OddPerfect.Paper.SplitRowPrimes.lucas_pratt_prime
#print axioms OddPerfect.Paper.SplitRowPrimes.all_19_bsplit_pure_row_primes
#print axioms OddPerfect.Paper.SplitRowPrimes.all_22_bsplit_pure_row_primes

-- 10. Wall 3 Shell-Cut Flux Quantization (incl. #121 Ballast Patch) & Anchored Flat-Core Growth
#print axioms OddPerfect.Paper.Wall3AnchorLadder.shell_cut_flux_quantization
#print axioms OddPerfect.Paper.Wall3AnchorLadder.shell_cut_flux_quantization_ballast
#print axioms OddPerfect.Paper.Wall3AnchorLadder.drifting_ladder_quadratic_size_bound
#print axioms OddPerfect.Paper.Wall3AnchorLadder.anchor_flat_core_exp_growth
#print axioms OddPerfect.Paper.Wall3AnchorLadder.anchor_contrast_thresholds

-- 11. Theorem A43 Universal 2-Adic, Frobenius-Trace, & F4-Unit Core (ALL odd primes ell >= 5!)
#print axioms OddPerfect.Paper.TheoremA43.a43_case1_parity
#print axioms OddPerfect.Paper.TheoremA43.a43_case3_denom_clear
#print axioms OddPerfect.Paper.TheoremA43.a43_case4_denom_clear
#print axioms OddPerfect.Paper.TheoremA43.a43_case3_frobenius_trace_zero
#print axioms OddPerfect.Paper.TheoremA43.a43_case3_one_add_w_trace_ne_zero
#print axioms OddPerfect.Paper.TheoremA43.a43_case4b_f4_unit_kill

#print axioms OddPerfect.Paper.BSplit24.OPN24.no_pure_merger_24
#print axioms OddPerfect.Paper.BSplit24.OPN24.heads_card_eq_splits_add_one
#print axioms OddPerfect.Paper.BSplit24Cert.bsplit24_cert_valid
#print axioms OddPerfect.Paper.BSplit24Theorem.checkCert24_sound
#print axioms OddPerfect.Paper.BSplit24Final.table24_sound
#print axioms OddPerfect.Paper.BSplit24Final.bsplit24_unconditional_b_ge_4

#print axioms OddPerfect.Paper.BSplit246.OPN246.sigmaPow_two_ne_six
#print axioms OddPerfect.Paper.BSplit246.OPN246.sigmaPow_mod5_ne_four
#print axioms OddPerfect.Paper.BSplit246.OPN246.merger_46_locks
#print axioms OddPerfect.Paper.BSplit246.OPN246.spineHeads_card_eq_splits_add_one
#print axioms OddPerfect.Paper.BSplit246.OPN246.sideLeaf_next_gt_sq
#print axioms OddPerfect.Paper.BSplit246Cert.bsplit246_cert_valid
#print axioms OddPerfect.Paper.BSplit246Theorem.checkCert246_sound
#print axioms OddPerfect.Paper.BSplit246Final.table246_sound
#print axioms OddPerfect.Paper.BSplit246Final.bsplit246_unconditional_b_ge_3

-- 14. Unconditional Cycle-Rank Record ω(N) ≤ 61c - 38 (B-ONEWAY-BLOCK-KILL, Round 23)
#print axioms OddPerfect.Paper.CycleRank.oneway_rl_exclusion_contradiction
#print axioms OddPerfect.Paper.CycleRank.oneway_suffix_max_len_le_5
#print axioms OddPerfect.Paper.CycleRank.oneway_suffix_exact_8_words
#print axioms OddPerfect.Paper.CycleRank.prime_graph_61c_counting

-- 15. Unconditional World-Record Cycle-Rank ω(N) ≤ 52c - 32 (B-PADE2-X5 & B-VALLEY-COLLISION, Round 24)
#print axioms OddPerfect.Paper.CycleRank.pade2_x5_log_deriv_identity
#print axioms OddPerfect.Paper.CycleRank.valley_collision_contradiction
#print axioms OddPerfect.Paper.CycleRank.pure_recip_valley_max_len_10
#print axioms OddPerfect.Paper.CycleRank.prime_graph_52c_counting

-- 16. Unconditional World-Record Cycle-Rank ω(N) ≤ 46c - 28 & p.9 Corollaries (B-V3-EXTEND, Round 25)
#print axioms OddPerfect.Paper.CycleRank.composite_v2_g_ell_not_dvd
#print axioms OddPerfect.Paper.CycleRank.pure_recip_v3_extend_max_len_8
#print axioms OddPerfect.Paper.CycleRank.prime_graph_46c_counting
#print axioms OddPerfect.Paper.CycleRank.prime_graph_p9_corollaries

-- 17. Unconditional Flat Model 3A Kill on {2k}, {2,4}, {2,4,6}, {2,4,6,10} (B-MODEL3A-DIV-VIETA, Round 25)
#print axioms OddPerfect.Paper.Model3ADivVieta.vieta_parity_in_degree_cap
#print axioms OddPerfect.Paper.Model3ADivVieta.divisibility_drop_rad
#print axioms OddPerfect.Paper.Model3ADivVieta.farkas_leakage_floor_pure_2k
#print axioms OddPerfect.Paper.Model3ADivVieta.farkas_leakage_floor_24
#print axioms OddPerfect.Paper.Model3ADivVieta.farkas_leakage_floor_246
#print axioms OddPerfect.Paper.Model3ADivVieta.farkas_leakage_floor_24610

-- 18. Unconditional k-Fold Product-Collision Combinatorial Engine (Theorem R25-1, Round 25)
#print axioms OddPerfect.Paper.KFoldCollision.prime_multiset_prod_inj
#print axioms OddPerfect.Paper.KFoldCollision.fiber_cauchy_schwarz_collision
#print axioms OddPerfect.Paper.KFoldCollision.prime_divisors_card_le_of_lt_pow
#print axioms OddPerfect.Paper.KFoldCollision.kfold_collision_global_sum_bound

-- 19. Unconditional World-Record Cycle-Rank ω(N) ≤ 40c - 24 & p.9 Corollaries (Round 26, #182/#184)
#print axioms OddPerfect.Paper.CycleRank.b4block_low_kill_6_4_mod3
#print axioms OddPerfect.Paper.CycleRank.b4block_low_kill_6_4_size
#print axioms OddPerfect.Paper.CycleRank.valley_asym_contradiction
#print axioms OddPerfect.Paper.CycleRank.oneway_cong_kill_B_contradiction
#print axioms OddPerfect.Paper.CycleRank.pure_recip_40c_max_len_6
#print axioms OddPerfect.Paper.CycleRank.prime_graph_40c_counting
#print axioms OddPerfect.Paper.CycleRank.prime_graph_40c_p9_corollaries

-- 20. Unconditional World-Record Cycle-Rank ω(N) ≤ 34c - 20 & Wall-3 Quantized Tree Kill (Rounds 27-28)
#print axioms OddPerfect.Paper.CycleRank.b_valley_lift_ba_contradiction
#print axioms OddPerfect.Paper.CycleRank.b_bababab_bernoulli_kill
#print axioms OddPerfect.Paper.CycleRank.b_oneway_b4a6_pade_kill
#print axioms OddPerfect.Paper.CycleRank.pure_recip_34c_max_len_4
#print axioms OddPerfect.Paper.CycleRank.prime_graph_34c_counting
#print axioms OddPerfect.Paper.CycleRank.prime_graph_34c_p9_corollaries
#print axioms OddPerfect.Paper.Wall3AnchorLadder.row_quantization_macro_jump
#print axioms OddPerfect.Paper.Wall3AnchorLadder.upward_bipartite_tree_vojta_surplus

-- 21. Unconditional Higher-Power Multiset-Pigeonhole Barrier ≤ 14*ℓ (Theorem R28-1 Piece 3, Round 28)
#print axioms OddPerfect.Paper.HigherPowerMultiset.multiset_pigeonhole_subgroup_cap
#print axioms OddPerfect.Paper.HigherPowerMultiset.higher_power_sum_le_14_mul_ell
#print axioms OddPerfect.Paper.HigherPowerMultiset.higher_power_prime_sets_sum_le_14_mul_ell

-- 22. Unconditional 2-Adic Quartic Annihilation Core (Theorem A54.1, Round 27)
#print axioms OddPerfect.Paper.TwoAdicQuarticNorm.a54_1_mu5_disjoint_mu3_nontriv
#print axioms OddPerfect.Paper.TwoAdicQuarticNorm.zomega8_unit_count_eq_48
#print axioms OddPerfect.Paper.TwoAdicQuarticNorm.a54_1_galois_closure_norm_obstruction
#print axioms OddPerfect.Paper.TwoAdicQuarticNorm.a54_1_transitive_fibers_equal_card
#print axioms OddPerfect.Paper.TwoAdicQuarticNorm.a54_1_imprimitivity_not_2_1_1

-- 23. Wall-3 Euler-Tour Packing, 2nd-Shell Minimax, & 3-Shell Star-Collapse (Rounds 29-30)
#print axioms OddPerfect.Paper.Wall3StarCollapse.euler_tour_arc_pigeonhole
#print axioms OddPerfect.Paper.Wall3StarCollapse.dense_subtree_packing_constants
#print axioms OddPerfect.Paper.Wall3StarCollapse.upward_horiz_tree_flux_identity
#print axioms OddPerfect.Paper.Wall3StarCollapse.second_shell_height_quantization
#print axioms OddPerfect.Paper.Wall3StarCollapse.second_shell_quant_minimax_floor
#print axioms OddPerfect.Paper.Wall3StarCollapse.second_shell_minimax_exact_values
#print axioms OddPerfect.Paper.Wall3StarCollapse.three_shell_star_collapse_expectation
#print axioms OddPerfect.Paper.Wall3StarCollapse.three_shell_star_collapse_positive_corollaries

-- 24. Universal Ultrametric Ratio Rigidity at EVERY Prime p (Theorem A55.1, Round 28)
#print axioms OddPerfect.Paper.UltrametricRigidity.ultrametric_quad_form_identity
#print axioms OddPerfect.Paper.UltrametricRigidity.ultrametric_ratio_rigidity
#print axioms OddPerfect.Paper.UltrametricRigidity.coprime_half_disk_count_le_two
#print axioms OddPerfect.Paper.UltrametricRigidity.sextic_and_octic_disk_corollaries

#print axioms OddPerfect.Paper.Wall2Sparsity.k_tier_parseval_upward_chain
#print axioms OddPerfect.Paper.Wall2Sparsity.k_tier_parseval_cycle_kill
#print axioms OddPerfect.Paper.Wall2Sparsity.cross_modulus_etaL3_bounds
#print axioms OddPerfect.Paper.Wall2Sparsity.sparse_t3_exact_critical_fractions
#print axioms OddPerfect.Paper.Wall2Sparsity.core_cone_bv_level_le_quarter

-- 26. Wall-3 Universal 3-Shell Flux & Complete r=1 Model 3B Closure + r>=2 Skip-Layers (Round 31)
#print axioms OddPerfect.Paper.Wall3UniversalR1.three_shell_universal_flux_identity
#print axioms OddPerfect.Paper.Wall3UniversalR1.r1_global_flux_lower_bound
#print axioms OddPerfect.Paper.Wall3UniversalR1.r1_global_flux_e2_b2_ge_2
#print axioms OddPerfect.Paper.Wall3UniversalR1.r1_bounded_density_component_exists
#print axioms OddPerfect.Paper.Wall3UniversalR1.multi_shell_skip_layer_flux_identity
#print axioms OddPerfect.Paper.Wall3UniversalR1.r2_skip_layer_drop_ge_one_seventh

-- 27. Round-32 Landmarks: Balanced d_1=8 Closure (A56.1/A56.2), B-123-TIE-KILL (ε_1=1/18), & R32-1
#print axioms OddPerfect.Paper.BalancedD18.a56_1_phi3_factorization_f4
#print axioms OddPerfect.Paper.BalancedD18.a56_1_phi5_qbar_exact_2288_factorization
#print axioms OddPerfect.Paper.BalancedD18.a56_1_no_deg6_subset_sum
#print axioms OddPerfect.Paper.BalancedD18.a56_2_f4_odd_degree_prohibition
#print axioms OddPerfect.Paper.BalancedD18.b123_branch1_convex_comb
#print axioms OddPerfect.Paper.BalancedD18.b123_branch2_v3_contradiction
#print axioms OddPerfect.Paper.BalancedD18.r32_1_super_exponent_absorbed
#print axioms OddPerfect.Paper.BalancedD18.r32_1_complement_automatic_hypotheses

-- 28. Round-33 Landmarks: r=2 Tiny-Absorber Kill, Vanishing-Top Collapse, & Sub-Poly Bridge (R33-2/3)
#print axioms OddPerfect.Paper.Wall3R2AndSubpoly.r2_tiny_absorber_barrier
#print axioms OddPerfect.Paper.Wall3R2AndSubpoly.r2_vanishing_top_minimax_floor
#print axioms OddPerfect.Paper.Wall3R2AndSubpoly.r2_minimax_exact_values
#print axioms OddPerfect.Paper.Wall3R2AndSubpoly.r2_rooted_tree_flux_lower_bound
#print axioms OddPerfect.Paper.Wall3R2AndSubpoly.r2_rooted_tree_positive_thresholds
#print axioms OddPerfect.Paper.Wall3R2AndSubpoly.subpoly_exact_mass_balance_cancel

-- 29. Round-34 Landmarks: Balanced d_1=12 Half-Closure (A58.1-A58.3), B-R2-SURPLUS-RIGIDITY, & R34-1
#print axioms OddPerfect.Paper.BalancedD12AndR2Surplus.a58_1_quartic_disk_transfer
#print axioms OddPerfect.Paper.BalancedD12AndR2Surplus.a58_2_no_deg8_subset_sum
#print axioms OddPerfect.Paper.BalancedD12AndR2Surplus.a58_3_case1_ratio_exclusion
#print axioms OddPerfect.Paper.BalancedD12AndR2Surplus.r2_component_b_cancellation
#print axioms OddPerfect.Paper.BalancedD12AndR2Surplus.r2_surplus_density_law_patched
#print axioms OddPerfect.Paper.BalancedD12AndR2Surplus.r34_1_pointwise_activation_iff
#print axioms OddPerfect.Paper.BalancedD12AndR2Surplus.r34_1_composite_log_cancellation

-- 30. Round-35 Landmark: Unconditional Exact CRT Reciprocal-Pair Barrier (Theorem R35-2)
#print axioms OddPerfect.Paper.ReciprocalPairCRT.cyclotomic_roots_zmod_card_le_totient
#print axioms OddPerfect.Paper.ReciprocalPairCRT.interval_mod_fiber_card_le
#print axioms OddPerfect.Paper.ReciprocalPairCRT.crt_reciprocal_pair_count_le

-- 31. Literal Nat.Perfect N End-to-End Adapters & Turán-Kubilius Reduction (§5)
#print axioms OddPerfect.Paper.BSplitAdapter.bsplit24_literal_nat_perfect
#print axioms OddPerfect.Paper.BSplitAdapter.bsplit246_literal_nat_perfect
#print axioms OddPerfect.Paper.TuranKubiliusFD.turan_kubilius_exact_identity
#print axioms OddPerfect.Paper.TuranKubiliusFD.turan_kubilius_one_sided_prime_bound
#print axioms OddPerfect.Paper.Manuscript.independent_set_count
#print axioms OddPerfect.Paper.Manuscript.contraction_count
#print axioms OddPerfect.Paper.Manuscript.supplier_exponent_margin
#print axioms OddPerfect.Paper.Manuscript.finite_growth
#print axioms OddPerfect.Paper.Manuscript.absent_edge_regression

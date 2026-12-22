import Campaign

/-!
# VerifyAxioms.lean
# Exhaustive Axiom Audit for EVERY Public Headline Theorem in `erdos-142-battlespace-campaign-v57`

Every `#print axioms` below must lie strictly within `[propext, Classical.choice, Quot.sound]`.
ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms.
-/

-- 0. Ellenberg–Gijswijt F_3^n Slice-Rank Core
#print axioms SliceRankTorusDecay.ellenberg_gijswijt_exact
#print axioms SliceRankTorusDecay.ellenberg_gijswijt_exp
#print axioms SliceRankTorusDecay.torus_reducible_exp_decay_all_d

-- 1. M03 All-Prime Core (Fixed-F_p^n Paired-Grid, Bilinear Shear, Quad-Atom Obstruction & Reduction)
#print axioms Campaign.M03AllPrime.merged_grid_all_mod
#print axioms Campaign.M03AllPrime.shear_quad_interp_all_odd_mod
#print axioms Campaign.M03AllPrime.sign_detector_deficit_margin
#print axioms Campaign.M03AllPrime.two_cap_potential_drop_exact
#print axioms Campaign.M03AllPrime.endpoint_slice_partition_exact
#print axioms Campaign.M03AllPrime.quad_third_diff_zero
#print axioms Campaign.M03AllPrime.quad_atom_4ap_forced_closure_mod
#print axioms Campaign.M03AllPrime.m03_quasipoly_conditional_reduction
#print axioms Campaign.M03AllPrime.nonvacuity_m03_quasipoly_reduction

-- 2. B01 Composite-Modulus Torsion Breakthroughs ((Z/6Z)^n, (Z/3mZ)^n, (Z/8Z)^n)
#print axioms Campaign.B01CompositeTorsion.low_char_p_lt_k_no_proper_kap
#print axioms Campaign.B01CompositeTorsion.z6_proper_456ap_fiber_capset
#print axioms Campaign.B01CompositeTorsion.z6_proper_456ap_unconditional_exp_bound
#print axioms Campaign.B01CompositeTorsion.composite_3m_3ap_unconditional_exp_bound
#print axioms Campaign.B01CompositeTorsion.z8_proper_4ap_coset_transfer

-- 3. B19 Symmetric 3-Tensor Rank over F_7^n & OP-14B
#print axioms Campaign.B19TensorRankF7.f7_cubic_depolarization_exact
#print axioms Campaign.B19TensorRankF7.order3_prank_iff_srank
#print axioms Campaign.B19TensorRankF7.diagonal_3tensor_bias_exact_all_p
#print axioms Campaign.B19TensorRankF7.arank_strictly_lt_prank_all_p
#print axioms Campaign.B19TensorRankF7.f7_arank_lt_seven_tenths_prank_all_r
#print axioms Campaign.B19TensorRankF7.f7_cubic_gauss_sum_nonzero
#print axioms Campaign.B19TensorRankF7.op14b_exponent_strict_improvement

-- 4. B03 & B07 Nil-Bohr Wrap & [N] vs Z/PZ Modular-Wrap Thresholds
#print axioms Campaign.B03B07NilBohrWrap.b07_4ap_wrap_counterexample_P7_N5
#print axioms Campaign.B03B07NilBohrWrap.b07_5ap_wrap_counterexample_P11_N9
#print axioms Campaign.B03B07NilBohrWrap.b07_wrap_threshold_sharp_all_N
#print axioms Campaign.B03B07NilBohrWrap.b07_exact_nowrap_embedding_all_k
#print axioms Campaign.B03B07NilBohrWrap.bracket_quot_carry_law
#print axioms Campaign.B03B07NilBohrWrap.bracket_third_diff_zero_on_safe_interior
#print axioms Campaign.B03B07NilBohrWrap.bohr_4ap_boundary_wrap_bound
#print axioms Campaign.B03B07NilBohrWrap.nilbohr_wrap_absorbed_density_halting
#print axioms Campaign.B03B07NilBohrWrap.nonvacuity_nilbohr_wrap_halting

-- 5. B12 Small-Group Extremal Desert (Exact r_4(F_5^2) = 11, Exact r_3(Heis_3(F_3)) = 9, Witnesses)
#print axioms Campaign.B12ExtremalDesert.checkCert_sound
#print axioms Campaign.B12ExtremalDesert.r4_F5_2_exact
#print axioms Campaign.B12ExtremalDesert.r3_Heis3_F3_exact
#print axioms Campaign.B12ExtremalDesert.r4_proper_Z6_2_ge_17
#print axioms Campaign.B12ExtremalDesert.r4_proper_Z8_2_ge_28
#print axioms Campaign.B12ExtremalDesert.r5_F7_2_ge_22
#print axioms Campaign.B12ExtremalDesert.r4_F5_3_ge_42
#print axioms Campaign.B12ExtremalDesert.r4_Heis3_F5_ge_42
#print axioms Campaign.B12ExtremalDesert.r5_F7_3_ge_107

-- 6. B11 & OP-06 OpenAI [OAI26] Family 159 Rate Separation
#print axioms Campaign.B11OAI26RateSeparation.poly_lt_two_pow
#print axioms Campaign.B11OAI26RateSeparation.double_log_strictly_weaker_than_single_log
#print axioms Campaign.B11OAI26RateSeparation.oai26_beta_to_eta_bounds

-- 7. B04, B06, B16, B17, B20, B21 Structural Bounds & Obstructions
#print axioms Campaign.B04B16B17B20B21Bounds.int_cauchy_schwarz
#print axioms Campaign.B04B16B17B20B21Bounds.b04_asymmetric_4set_anchor_decoupling
#print axioms Campaign.B04B16B17B20B21Bounds.b04_asymmetric_separation_witness_Z7
#print axioms Campaign.B04B16B17B20B21Bounds.b06_behrend_quad_sphere_3ap_free
#print axioms Campaign.B04B16B17B20B21Bounds.b06_rankin_quartic_shell_5ap_free
#print axioms Campaign.B04B16B17B20B21Bounds.b16_varnavides_averaging_lower_bound
#print axioms Campaign.B04B16B17B20B21Bounds.b16_coupled_varnavides_halting
#print axioms Campaign.B04B16B17B20B21Bounds.b17_l2_majorant_transference_no_linfty
#print axioms Campaign.B04B16B17B20B21Bounds.b17_unbounded_spike_witness
#print axioms Campaign.B04B16B17B20B21Bounds.b20_host_kra_poly_hierarchy_separation
#print axioms Campaign.B04B16B17B20B21Bounds.b21_renyi2_collision_cs_lower
#print axioms Campaign.B04B16B17B20B21Bounds.b21_u2_entropy_blind_to_quad_4ap

-- 8. Retargeting ALL 13 Previously Refuted Iteration 1–136 Modules
#print axioms Campaign.Retarget13Modules.m023_all_prime_line_shift_orbit_and_sos4
#print axioms Campaign.Retarget13Modules.m031_z_zeta5_parseval_and_correlation_lb
#print axioms Campaign.Retarget13Modules.m033_f5_bogolyubov_codim_and_nonsubspace_witness
#print axioms Campaign.Retarget13Modules.m044_f7_nontrivial_fourier_selector_polarity
#print axioms Campaign.Retarget13Modules.m049_ruzsa_k5_prime_family_all5
#print axioms Campaign.Retarget13Modules.finite_group_density_halting
#print axioms Campaign.Retarget13Modules.m065_f5_coupled_halting
#print axioms Campaign.Retarget13Modules.m066_f7_coupled_halting
#print axioms Campaign.Retarget13Modules.m067_zn_coupled_halting
#print axioms Campaign.Retarget13Modules.m074_km_moment_amplification_and_exponent_ladder
#print axioms Campaign.Retarget13Modules.m082_erdos160_exact_h12_eq_3_and_h13_eq_4
#print axioms Campaign.Retarget13Modules.m082_erdos160_4colorings_13_to_22
#print axioms Campaign.Retarget13Modules.m086_odd_N_energy_to_roth_increment
#print axioms Campaign.Retarget13Modules.m087_varnavides_supersat_coupled_halting
#print axioms Campaign.Retarget13Modules.m099_zn_majorant_5ap_nilbohr_absorption

-- 9. OP-10, OP-11, OP-12, B05 Effective Reductions & Crossovers
#print axioms Campaign.OP10to12EffectiveReductions.meshulam_roth_effective_multiround_halting
#print axioms Campaign.OP10to12EffectiveReductions.op10_gowers98_effective_reduction
#print axioms Campaign.OP10to12EffectiveReductions.nonvacuity_op10_reduction
#print axioms Campaign.OP10to12EffectiveReductions.op11_gowers01_effective_reduction
#print axioms Campaign.OP10to12EffectiveReductions.op12_greentao17_effective_reduction
#print axioms Campaign.OP10to12EffectiveReductions.b05_op12_strictly_overtakes_op10_crossover

-- 10. Grand Singularities S1–S5 & Unconditional All-s OP-21 Gowers Monotonicity Tower
#print axioms Campaign.S1toS5AndOP21Horizon.s1_3d_corner_projects_to_4ap
#print axioms Campaign.S1toS5AndOP21Horizon.s1_cfl_4nof_protocol_bound
#print axioms Campaign.S1toS5AndOP21Horizon.s1_exact_3d_corner_Z2
#print axioms Campaign.S1toS5AndOP21Horizon.s2_pfr_torsion_vs_integer_separation
#print axioms Campaign.S1toS5AndOP21Horizon.s3_pet_van_der_corput_quad_identity
#print axioms Campaign.S1toS5AndOP21Horizon.s3_sarkozy_Z5_exact
#print axioms Campaign.S1toS5AndOP21Horizon.s4_u3_linear_obstruction_and_poly_tracking
#print axioms Campaign.S1toS5AndOP21Horizon.s5_behrend_km_exponent_duality
#print axioms Campaign.S1toS5AndOP21Horizon.op21_gowers_unnorm_nonneg
#print axioms Campaign.S1toS5AndOP21Horizon.op21_gowers_monotonicity_all_s

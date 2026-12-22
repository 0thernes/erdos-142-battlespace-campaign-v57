# Claims Inventory (`CLAIMS.md`)

Every claim in `erdos-142-battlespace-campaign-v57` is tagged with its exact Lean theorem symbol, epistemic class (A–E), and verification artifact.

## Class A — Unconditional Kernel-Checked Infinite-Family Theorems
1. **B01 Composite-Modulus Torsion** (`Campaign/B01CompositeTorsion.lean`):
   - `low_char_p_lt_k_no_proper_kap`
   - `z6_proper_456ap_fiber_capset`, `z6_proper_456ap_unconditional_exp_bound` (crediting Pach–Palincza 2020 & Ellenberg–Gijswijt 2017)
   - `composite_3m_3ap_unconditional_exp_bound`
   - `z8_proper_4ap_coset_transfer` (transfers any $(\mathbb{Z}/4\mathbb{Z})^n$ bound, e.g. Karam Dec 2026 `arXiv:2612.27199`, to $(\mathbb{Z}/8\mathbb{Z})^n$)
2. **M03 All-Prime Core** (`Campaign/M03AllPrimeCore.lean`):
   - `merged_grid_all_mod`, `shear_quad_interp_all_odd_mod`, `sign_detector_deficit_margin`, `two_cap_potential_drop_exact`, `endpoint_slice_partition_exact`
   - `quad_third_diff_zero`, `quad_atom_4ap_forced_closure_mod` (exact Round-2 inflation obstruction)
3. **B19 Symmetric 3-Tensor Rank over $\mathbb{F}_7^n$ & OP-14B** (`Campaign/B19TensorRankF7.lean`):
   - `f7_cubic_depolarization_exact`, `order3_prank_iff_srank`, `diagonal_3tensor_bias_exact_all_p`, `arank_strictly_lt_prank_all_p`, `f7_arank_lt_seven_tenths_prank_all_r`, `f7_cubic_gauss_sum_nonzero`, `op14b_exponent_strict_improvement`
4. **B03 & B07 Modular-Wrap and Nil-Bohr Bracket Geometry** (`Campaign/B03B07NilBohrWrap.lean`):
   - `b07_exact_nowrap_embedding_all_k`, `b07_wrap_threshold_sharp_all_N`, `bracket_quot_carry_law`, `bracket_third_diff_zero_on_safe_interior`, `bohr_4ap_boundary_wrap_bound`, `nilbohr_wrap_absorbed_density_halting`
5. **B11 Rate Separation & `[OAI26]` Exponent Bounds** (`Campaign/B11OAI26RateSeparation.lean`):
   - `poly_lt_two_pow`, `double_log_strictly_weaker_than_single_log`, `oai26_beta_to_eta_bounds`
6. **B04 / B06 / B16 / B17 / B20 / B21** (`Campaign/B04B16B17B20B21Bounds.lean`):
   - `b04_asymmetric_4set_anchor_decoupling`, `b06_behrend_quad_sphere_3ap_free`, `b06_rankin_quartic_shell_5ap_free`, `b16_varnavides_averaging_lower_bound`, `b16_coupled_varnavides_halting`, `b17_l2_majorant_transference_no_linfty`, `b17_unbounded_spike_witness`, `b20_host_kra_poly_hierarchy_separation`, `b21_renyi2_collision_cs_lower`
7. **Retargeted Iteration 1–136 Modules** (`Campaign/Retarget13Modules.lean`):
   - `m023_all_prime_line_shift_orbit_and_sos4`, `m031_z_zeta5_parseval_and_correlation_lb`, `m033_f5_bogolyubov_codim_and_nonsubspace_witness`, `m044_f7_nontrivial_fourier_selector_polarity`, `finite_group_density_halting`, `m065_f5_coupled_halting`, `m066_f7_coupled_halting`, `m067_zn_coupled_halting`, `m074_km_moment_amplification_and_exponent_ladder`, `m086_odd_N_energy_to_roth_increment`, `m087_varnavides_supersat_coupled_halting`, `m099_zn_majorant_5ap_nilbohr_absorption`
8. **Effective Meshulam–Roth, B05 Crossover, S1–S5, and All-$s$ Gowers Tower**:
   - `meshulam_roth_effective_multiround_halting`, `b05_op12_strictly_overtakes_op10_crossover`, `s1_3d_corner_projects_to_4ap`, `s1_cfl_4nof_protocol_bound`, `s2_pfr_torsion_vs_integer_separation`, `s3_pet_van_der_corput_quad_identity`, `s4_u3_linear_obstruction_and_poly_tracking`, `s5_behrend_km_exponent_duality`, `op21_gowers_unnorm_nonneg`, `op21_gowers_monotonicity_all_s`

## Class B — Pure-Kernel Exact Finite Determinations & Witnesses
- `r4_F5_2_exact`: Exact $r_4(\mathbb{F}_5^2) = 11$ (`AGL(2,5)` + 1,484-node pure-kernel cert)
- `r3_Heis3_F3_exact`: Exact $r_3(\mathrm{Heis}_3(\mathbb{F}_3)) = 9$ (`Aut(Heis_3(F_3))` + 1,811-node pure-kernel cert)
- `m082_erdos160_exact_h12_eq_3_and_h13_eq_4` & `m082_erdos160_4colorings_13_to_22`: Exact Erdős #160 $h(12) = 3$, non-packing obstruction $h(13) = 4$ (117-node pure-kernel refutation), and verified 4-colorings for $N = 13..22$
- `m049_ruzsa_k5_prime_family_all5`: 5-prime Ruzsa $k=5$ separation family ($p \in \{23, 29, 31, 37, 41\}$)
- `s1_exact_3d_corner_Z2`: Exact $c_3(\mathbb{Z}/2\mathbb{Z}) = 6$
- `s3_sarkozy_Z5_exact`: Exact $r_{\mathrm{sq}}(\mathbb{Z}/5\mathbb{Z}) = 2$
- `b21_u2_entropy_blind_to_quad_4ap`: Exact $\mathbb{F}_5$ Legendre $U^2$-entropy blindness witness
- `b04_asymmetric_separation_witness_Z7`, `b07_4ap_wrap_counterexample_P7_N5`, `b07_5ap_wrap_counterexample_P11_N9`
- Verified lower bounds: `r4_proper_Z6_2_ge_17`, `r4_proper_Z8_2_ge_28`, `r5_F7_2_ge_22`, `r4_F5_3_ge_42`, `r4_Heis3_F5_ge_42`, `r5_F7_3_ge_107`

## Class C — `REDUCTION_ONLY` (Non-Vacuous Conditional Reductions)
- `Campaign.M03AllPrime.m03_quasipoly_conditional_reduction` (+ `nonvacuity_m03_quasipoly_reduction`)
- `Campaign.OP10to12EffectiveReductions.op10_gowers98_effective_reduction` (+ `nonvacuity_op10_reduction`)
- `Campaign.OP10to12EffectiveReductions.op11_gowers01_effective_reduction`
- `Campaign.OP10to12EffectiveReductions.op12_greentao17_effective_reduction`

## Class D — Computational & Forensic Audits
- `[OAI26]` Family 159 5-point AST-safe audit (`4,774` files, `4,136` in `Conclusions.lean` import cone, `39/39` `FixedDensity/` files in cone, `0` forbidden tokens, `55` double-log / `0` single-log hits).
- Exhaustive Python branch-and-bound upper bound confirming $r_4^{\text{proper}}((\mathbb{Z}/6\mathbb{Z})^2) = 17$ (`56,989` nodes).

## Class E — Explicitly Open Frontiers (NOT Claimed Solved)
- Erdős Problem #142 (\$10,000), unconditional integer $r_4(N)$ beating Green–Tao (2017), unconditional $r_k(N)$ ($k \ge 5$) beating Leng–Sah–Sawhney (2024), Round-2+ unconditional $r_4(\mathbb{F}_p^n)$, unconditional polynomial $U^4$ inverse, full Integer PFR, and quasipolynomial 3D corners.

# Status

Phase: 3 (proving). Phase 2 done 2026-12-16: skeleton of Stage A (setting, infrastructure I1–I6, rev4 §1–§5, statement layer, Challenge draft) compiles with open sorries; audited (5 auditor calls) and reviewed (lean-expert REVIEW); findings F1–F32 resolved (harness/REVIEW_FINDINGS.md); statements FROZEN (H5). Stage B (rev3) skeleton not started.
Counts: 211 open sorry declarations, 81 proved, 123 files
Per-node attempt history: harness/ATTEMPTS.md. Refresh the table with `python3 harness/scripts/sorry_table.py --write harness/STATUS.md`.

Resume notes (2026-12-16, end of session 1):
- Proved paper nodes (Stage A): rev4 Lemma 4 complete (A.S3.8–A.S3.13), eq:disjoint (A.S3.1), Pinsker (A.I6.8), Liouville pieces (A.I2.1 shears, A.I2.2 Trotter, A.I2.3 limit), §2 mesh and increment lemmas (A.S2.12–13). Ladder history in harness/ATTEMPTS.md.
- A.I6.4 (eq:glz) is at L2, decomposed by lean-expert into pieces without Talagrand (harness/notes/A.I6.4.md): next, L1 on each piece; glz_Z_sq_step may need a further split.
- Queue by risk: GLZ pieces; Liouville assembly A.I2.4–A.I2.6 (needs flows A.I1.1–A.I1.4); §2 deduction (bootstrap_step, sup_P_small_on_mesh, stopped_failure_prob_le, log_bound_of_fixed_time); §3 eq:force (needs bernstein_signed); §4 averaging (H); I3 potential estimates; I4 VP bounds incl. vp_field_apriori_bound (H); I5 existence last.
- Stage B (rev3) skeleton not started (after Stage A H nodes, PLAN §1).
- Session constraints met: cache.mathlib.org must stay allowed; provers use private scratch dirs /tmp/w_<node>; this session could not load .claude/agents (roles run as general-purpose agents with explicit models; a fresh session loads them natively).

Project folder: coulomb-cutoff-below-sqrtN/lean/ of cm612/derivationvlasovpoisson, branch lean-formalisation-dev.
Papers: ../Coulomb-cutoff-rev4.tex (short, "rev4"), ../Coulomb-cutoff-rev3.tex (long, "rev3").

| Node | Label | Lean name | File | Risk | State | Level | Attempts | Deviations | Note |
|---|---|---|---|---|---|---|---|---|---|
| A.I2.5 |  | law_eq_withDensity_jointDensity | CoulombCutoff/Infra/Flow/Density.lean:28 | M | SKELETON | L0 | 0 |  |  |
| A.I2.6 |  | jointDensity_zero | CoulombCutoff/Infra/Flow/Density.lean:37 | L | SKELETON | L0 | 0 |  |  |
| A.I2.6 |  | jointDensity_comp_flow | CoulombCutoff/Infra/Flow/Density.lean:43 | L | SKELETON | L0 | 0 |  |  |
| A.I1.4 |  | flow_lipschitz_in_initial | CoulombCutoff/Infra/Flow/Dependence.lean:25 | M | SKELETON | L0 | 0 |  |  |
| A.I1.4 |  | continuous_flow | CoulombCutoff/Infra/Flow/Dependence.lean:31 | M | SKELETON | L0 | 0 |  |  |
| A.I1.4 |  | timedepFlow_lipschitz_in_initial | CoulombCutoff/Infra/Flow/Dependence.lean:37 | M | SKELETON | L0 | 0 |  |  |
| A.I1.1 |  | exists_flow_of_lipschitz | CoulombCutoff/Infra/Flow/Existence.lean:40 | M | SKELETON | L0 | 0 |  |  |
| A.Set.7 |  | isParticleFlow_iff_isFlow | CoulombCutoff/Infra/Flow/Existence.lean:47 | L | SKELETON | L0 | 0 |  |  |
| A.I1.1 |  | particleField_sub_le | CoulombCutoff/Infra/Flow/Existence.lean:54 | M | SKELETON | L0 | 0 |  |  |
| A.I1.1 |  | exists_particleFlow | CoulombCutoff/Infra/Flow/Existence.lean:61 | M | SKELETON | L0 | 0 |  |  |
| A.I1.2 |  | flow_unique | CoulombCutoff/Infra/Flow/Group.lean:24 | M | SKELETON | L0 | 0 |  |  |
| A.I1.2 |  | flow_zero | CoulombCutoff/Infra/Flow/Group.lean:29 | M | SKELETON | L0 | 0 |  |  |
| A.I1.2 |  | flow_add | CoulombCutoff/Infra/Flow/Group.lean:33 | M | SKELETON | L0 | 0 |  |  |
| A.I1.2 |  | flow_neg_comp | CoulombCutoff/Infra/Flow/Group.lean:38 | M | SKELETON | L0 | 0 |  |  |
| A.I1.2 |  | flow_bijective | CoulombCutoff/Infra/Flow/Group.lean:43 | M | SKELETON | L0 | 0 |  |  |
| A.I1.6 |  | ode_unique_of_logLipschitz | CoulombCutoff/Infra/Flow/Osgood.lean:28 | M | SKELETON | L0 | 0 |  |  |
| A.I1.3 |  | exists_flow_of_lipschitz_timedep | CoulombCutoff/Infra/Flow/TimeDependent.lean:37 | M | SKELETON | L0 | 0 |  |  |
| A.I1.3 |  | timedepFlow_comp | CoulombCutoff/Infra/Flow/TimeDependent.lean:43 | M | SKELETON | L0 | 0 |  |  |
| A.I1.3 |  | timedepFlow_unique | CoulombCutoff/Infra/Flow/TimeDependent.lean:49 | M | SKELETON | L0 | 0 |  |  |
| A.I1.3 |  | isVlasovCharacteristic_iff | CoulombCutoff/Infra/Flow/TimeDependent.lean:60 | M | SKELETON | L0 | 0 |  |  |
| A.I1.3 |  | lipschitzWith_vlasovField | CoulombCutoff/Infra/Flow/TimeDependent.lean:66 | M | SKELETON | L0 | 0 |  |  |
| A.I1.5 |  | flow_differentiableAt | CoulombCutoff/Infra/Flow/Variation.lean:34 | H | SKELETON | L0 | 0 |  |  |
| A.I1.5 |  | flow_fderiv_self | CoulombCutoff/Infra/Flow/Variation.lean:41 | H | SKELETON | L0 | 0 |  |  |
| A.I1.5 |  | flow_fderiv_hasDerivAt | CoulombCutoff/Infra/Flow/Variation.lean:46 | H | SKELETON | L0 | 0 |  |  |
| A.I1.5 |  | dvFlow_approx | CoulombCutoff/Infra/Flow/Variation.lean:58 | H | SKELETON | L0 | 0 |  |  |
| A.I3.7 |  | norm_kernelConv_sub_cutoffConv_le | CoulombCutoff/Infra/Potential/CutoffError.lean:31 | M | SKELETON | L0 | 0 |  |  |
| A.I3.4 |  | differentiableAt_kernelConv | CoulombCutoff/Infra/Potential/Derivative.lean:25 | M | SKELETON | L0 | 0 |  |  |
| A.I3.4 |  | fderiv_kernelConv_apply | CoulombCutoff/Infra/Potential/Derivative.lean:33 | M | SKELETON | L0 | 0 |  |  |
| A.I3.6 |  | norm_iteratedFDeriv_two_kernelConv_le | CoulombCutoff/Infra/Potential/Hessian.lean:29 | M | SKELETON | L0 | 0 |  |  |
| A.I3.5 |  | holder_fderiv_kernelConv | CoulombCutoff/Infra/Potential/Holder.lean:29 | M | SKELETON | L0 | 0 |  |  |
| A.I3.1 |  | selfField_eq_kernelConv | CoulombCutoff/Infra/Potential/LocalIntegrability.lean:32 | M | SKELETON | L0 | 0 |  |  |
| A.I3.1 |  | integrableOn_rpow_norm_ball | CoulombCutoff/Infra/Potential/LocalIntegrability.lean:37 | M | SKELETON | L0 | 0 |  |  |
| A.I3.1 |  | integral_rpow_norm_ball | CoulombCutoff/Infra/Potential/LocalIntegrability.lean:42 | M | SKELETON | L0 | 0 |  |  |
| A.I3.1 |  | integrableOn_coulombKernel_ball | CoulombCutoff/Infra/Potential/LocalIntegrability.lean:47 | M | SKELETON | L0 | 0 |  |  |
| A.I3.1 |  | integral_norm_coulombKernel_ball | CoulombCutoff/Infra/Potential/LocalIntegrability.lean:52 | M | SKELETON | L0 | 0 |  |  |
| A.I3.3 |  | kernelConv_logLipschitz | CoulombCutoff/Infra/Potential/LogLipschitz.lean:25 |  | SKELETON | L0 | 0 |  |  |
| A.I3.8 |  | lintegral_sq_schur_le | CoulombCutoff/Infra/Potential/Schur.lean:32 | M | SKELETON | L0 | 0 |  |  |
| A.I3.8 |  | eLpNorm_integral_operator_le_of_schur | CoulombCutoff/Infra/Potential/Schur.lean:42 | M | SKELETON | L0 | 0 |  |  |
| A.I3.2 |  | integrable_kernelConv_integrand | CoulombCutoff/Infra/Potential/SupBound.lean:24 | M | SKELETON | L0 | 0 |  |  |
| A.I3.2 |  | norm_kernelConv_le | CoulombCutoff/Infra/Potential/SupBound.lean:31 | M | SKELETON | L0 | 0 |  |  |
| A.I3.2 |  | norm_kernelConv_le_one | CoulombCutoff/Infra/Potential/SupBound.lean:37 | M | SKELETON | L0 | 0 |  |  |
| A.I6.1 |  | bernstein_sum_le | CoulombCutoff/Infra/Probability/Bernstein.lean:37 | M | SKELETON | L0 | 0 |  |  |
|  |  | bernstein_signed | CoulombCutoff/Infra/Probability/Bernstein.lean:57 |  | SKELETON | L0 | 0 |  |  |
|  |  | bernstein_signed_vector | CoulombCutoff/Infra/Probability/Bernstein.lean:70 |  | SKELETON | L0 | 0 |  |  |
| A.I6.2 |  | bernstein_row_conditional | CoulombCutoff/Infra/Probability/BernsteinRow.lean:25 | M | SKELETON | L0 | 0 |  |  |
| A.I6.10 |  | klDiv_withDensity_eq_integral_log | CoulombCutoff/Infra/Probability/Entropy.lean:32 | M | SKELETON | L0 | 0 |  |  |
| A.I6.10 |  | isParticleFlow_comp_perm | CoulombCutoff/Infra/Probability/Entropy.lean:42 | M | SKELETON | L0 | 0 |  |  |
| A.I6.10 |  | jointDensity_exchangeable | CoulombCutoff/Infra/Probability/Entropy.lean:48 | M | SKELETON | L0 | 0 |  |  |
| A.I6.10 |  | law_exchangeable | CoulombCutoff/Infra/Probability/Entropy.lean:55 | M | SKELETON | L0 | 0 |  |  |
| A.I6.10 |  | klDiv_law_eq_integral_logRatio | CoulombCutoff/Infra/Probability/Entropy.lean:65 | M | SKELETON | L0 | 0 |  |  |
| A.I6.12 |  | measure_exceptional_times_le | CoulombCutoff/Infra/Probability/FubiniMarkov.lean:21 | L | SKELETON | L0 | 0 |  |  |
|  |  | measurable_kerGram | CoulombCutoff/Infra/Probability/GLZGram.lean:46 |  | SKELETON | L0 | 0 |  |  |
|  |  | abs_kerGram_le | CoulombCutoff/Infra/Probability/GLZGram.lean:56 |  | SKELETON | L0 | 0 |  |  |
|  |  | integral_kerGram_eq_zero | CoulombCutoff/Infra/Probability/GLZGram.lean:62 |  | SKELETON | L0 | 0 |  |  |
|  |  | eLpNorm_sum_kerGram_le | CoulombCutoff/Infra/Probability/GLZGram.lean:70 |  | SKELETON | L0 | 0 |  |  |
|  |  | colMoment_kerGram_le | CoulombCutoff/Infra/Probability/GLZGram.lean:78 |  | SKELETON | L0 | 0 |  |  |
|  |  | colMoment_mono | CoulombCutoff/Infra/Probability/GLZGram.lean:86 |  | SKELETON | L0 | 0 |  |  |
|  |  | iSup_colMoment_lt_top | CoulombCutoff/Infra/Probability/GLZGram.lean:92 |  | SKELETON | L0 | 0 |  |  |
|  |  | HNorm2_kerGram_le | CoulombCutoff/Infra/Probability/GLZGram.lean:98 |  | SKELETON | L0 | 0 |  |  |
|  |  | rowNorm_kerGram_le | CoulombCutoff/Infra/Probability/GLZGram.lean:104 |  | SKELETON | L0 | 0 |  |  |
|  |  | supNorm_kerGram_le | CoulombCutoff/Infra/Probability/GLZGram.lean:110 |  | SKELETON | L0 | 0 |  |  |
|  |  | colMoment_sq_le | CoulombCutoff/Infra/Probability/GLZGram.lean:118 |  | SKELETON | L0 | 0 |  |  |
|  |  | glz_diag_moment | CoulombCutoff/Infra/Probability/GLZGram.lean:132 |  | SKELETON | L0 | 0 |  |  |
|  |  | offdiag_eq_partition | CoulombCutoff/Infra/Probability/GLZGram.lean:145 |  | SKELETON | L0 | 0 |  |  |
|  |  | eLpNorm_offdiag_le_partition | CoulombCutoff/Infra/Probability/GLZGram.lean:153 |  | SKELETON | L0 | 0 |  |  |
|  |  | eLpNorm_disjoint_decouple | CoulombCutoff/Infra/Probability/GLZGram.lean:164 |  | SKELETON | L0 | 0 |  |  |
|  |  | glz_Z_step_arith | CoulombCutoff/Infra/Probability/GLZGram.lean:175 |  | SKELETON | L0 | 0 |  |  |
|  |  | glz_Z_sq_step | CoulombCutoff/Infra/Probability/GLZGram.lean:202 |  | SKELETON | L0 | 0 |  |  |
|  |  | glz_absorb_arith | CoulombCutoff/Infra/Probability/GLZGram.lean:219 |  | SKELETON | L0 | 0 |  |  |
|  |  | glz_Z_small_arith | CoulombCutoff/Infra/Probability/GLZGram.lean:243 |  | SKELETON | L0 | 0 |  |  |
| A.I6.4 |  | glz_cond_rosenthal | CoulombCutoff/Infra/Probability/GLZSteps.lean:132 | H | SKELETON | L0 | 0 |  |  |
|  |  | glz_row_rosenthal | CoulombCutoff/Infra/Probability/GLZSteps.lean:152 |  | SKELETON | L0 | 0 |  |  |
|  |  | glz_interp_row | CoulombCutoff/Infra/Probability/GLZSteps.lean:167 |  | SKELETON | L0 | 0 |  |  |
|  |  | glz_interp_sup | CoulombCutoff/Infra/Probability/GLZSteps.lean:175 |  | SKELETON | L0 | 0 |  |  |
|  |  | glz_young_row | CoulombCutoff/Infra/Probability/GLZSteps.lean:183 |  | SKELETON | L0 | 0 |  |  |
|  |  | glz_young_sup | CoulombCutoff/Infra/Probability/GLZSteps.lean:192 |  | SKELETON | L0 | 0 |  |  |
|  |  | glz_assembly_arith | CoulombCutoff/Infra/Probability/GLZSteps.lean:201 |  | SKELETON | L0 | 0 |  |  |
|  |  | glz_normalize | CoulombCutoff/Infra/Probability/GLZSteps.lean:217 |  | SKELETON | L0 | 0 |  |  |
| A.I6.7 |  | khintchine_rademacher | CoulombCutoff/Infra/Probability/Khintchine.lean:21 | H | SKELETON | L0 | 0 |  |  |
| A.I6.11 |  | exp_le_one_add_add_two_mul_sq | CoulombCutoff/Infra/Probability/Laplace.lean:17 |  | SKELETON | L0 | 0 |  |  |
|  |  | abs_rpow_eq_mul_signedPow | CoulombCutoff/Infra/Probability/MomentInequalities.lean:40 |  | SKELETON | L0 | 0 |  |  |
|  |  | abs_signedPow_sub_le | CoulombCutoff/Infra/Probability/MomentInequalities.lean:46 |  | SKELETON | L0 | 0 |  |  |
|  |  | add_rpow_le_exp_split | CoulombCutoff/Infra/Probability/MomentInequalities.lean:51 |  | SKELETON | L0 | 0 |  |  |
|  |  | mul_signedPow_sub_le | CoulombCutoff/Infra/Probability/MomentInequalities.lean:57 |  | SKELETON | L0 | 0 |  |  |
|  |  | integral_mul_signedPow_erase | CoulombCutoff/Infra/Probability/MomentInequalities.lean:68 |  | SKELETON | L0 | 0 |  |  |
|  |  | integral_abs_rpow_eq_sum_increments | CoulombCutoff/Infra/Probability/MomentInequalities.lean:74 |  | SKELETON | L0 | 0 |  |  |
|  |  | integral_abs_rpow_erase_le | CoulombCutoff/Infra/Probability/MomentInequalities.lean:81 |  | SKELETON | L0 | 0 |  |  |
|  |  | integral_sq_mul_rpow_erase_le | CoulombCutoff/Infra/Probability/MomentInequalities.lean:88 |  | SKELETON | L0 | 0 |  |  |
|  |  | rosenthal_recursion | CoulombCutoff/Infra/Probability/MomentInequalities.lean:98 |  | SKELETON | L0 | 0 |  |  |
|  |  | rpow_inv_le_of_le_mul_add | CoulombCutoff/Infra/Probability/MomentInequalities.lean:109 |  | SKELETON | L0 | 0 |  |  |
|  |  | rosenthal_numeric | CoulombCutoff/Infra/Probability/MomentInequalities.lean:116 |  | SKELETON | L0 | 0 |  |  |
|  |  | rosenthal_ennreal_of_real | CoulombCutoff/Infra/Probability/MomentInequalities.lean:144 |  | SKELETON | L0 | 0 |  |  |
|  |  | nonneg_sum_moment | CoulombCutoff/Infra/Probability/MomentInequalities.lean:176 |  | SKELETON | L0 | 0 |  |  |
| A.I6.3 |  | measure_ge_le_eLpNorm_div | CoulombCutoff/Infra/Probability/MomentTail.lean:21 | L | SKELETON | L0 | 0 |  |  |
| A.I6.9 |  | klDiv_marginal_blocks_le | CoulombCutoff/Infra/Probability/Superadditivity.lean:27 |  | SKELETON | L0 | 0 |  |  |
| A.I6.9 |  | klDiv_marginal_mul_le | CoulombCutoff/Infra/Probability/Superadditivity.lean:36 |  | SKELETON | L0 | 0 |  |  |
| A.I6.5 |  | glz_undecoupled_moment | CoulombCutoff/Infra/Probability/Undecouple.lean:25 | M | SKELETON | L0 | 0 |  |  |
| A.I5.1 |  | vp_field_apriori_bound | CoulombCutoff/Infra/VP/AprioriBound.lean:32 | M | SKELETON | L0 | 0 |  |  |
| A.I5.1 |  | vp_density_apriori_bound | CoulombCutoff/Infra/VP/AprioriBound.lean:40 | M | SKELETON | L0 | 0 |  |  |
| A.I4.3 |  | vp_mass_eq_one | CoulombCutoff/Infra/VP/Bounds.lean:37 | H | SKELETON | L0 | 0 |  |  |
| A.I4.4 |  | velocity_decay | CoulombCutoff/Infra/VP/Bounds.lean:45 |  | SKELETON | L0 | 0 |  |  |
| A.I4.5 |  | characteristic_hasFDerivAt | CoulombCutoff/Infra/VP/Bounds.lean:53 | M | SKELETON | L0 | 0 |  |  |
| A.I4.5 |  | characteristic_contDiff_two | CoulombCutoff/Infra/VP/Bounds.lean:64 | M | SKELETON | L0 | 0 |  |  |
| A.I4.5 |  | characteristic_inverse_holder | CoulombCutoff/Infra/VP/Bounds.lean:78 | M | SKELETON | L0 | 0 |  |  |
| A.I4.5 |  | vpSolution_contDiff_two | CoulombCutoff/Infra/VP/Bounds.lean:91 | M | SKELETON | L0 | 0 |  |  |
| A.I4.6 |  | norm_logGrad_le | CoulombCutoff/Infra/VP/Bounds.lean:99 | M | SKELETON | L0 | 0 |  |  |
| A.I4.7 |  | norm_selfField_C2_le | CoulombCutoff/Infra/VP/Bounds.lean:109 | M | SKELETON | L0 | 0 |  |  |
|  |  | vp_bounds | CoulombCutoff/Infra/VP/Bounds.lean:122 |  | SKELETON | L0 | 0 |  |  |
| A.I4.1 |  | exists_vlasovCharacteristic | CoulombCutoff/Infra/VP/Characteristics.lean:27 | M | SKELETON | L0 | 0 |  |  |
| A.I4.1 |  | IsVlasovCharacteristic.unique | CoulombCutoff/Infra/VP/Characteristics.lean:32 | M | SKELETON | L0 | 0 |  |  |
| A.I4.1 |  | IsVlasovCharacteristic.comp | CoulombCutoff/Infra/VP/Characteristics.lean:38 | M | SKELETON | L0 | 0 |  |  |
| A.I4.1 |  | IsVlasovCharacteristic.continuous | CoulombCutoff/Infra/VP/Characteristics.lean:45 | M | SKELETON | L0 | 0 |  |  |
| A.I5.3 |  | vp_global_existence_forward | CoulombCutoff/Infra/VP/GlobalExistence.lean:20 | M | SKELETON | L0 | 0 |  |  |
| A.I5.2 |  | vp_local_existence | CoulombCutoff/Infra/VP/LocalExistence.lean:24 | M | SKELETON | L0 | 0 |  |  |
| A.I5.5 |  | exists_vpSolution_of_isShortDatum | CoulombCutoff/Infra/VP/NonVacuity.lean:22 | M | SKELETON | L0 | 0 |  |  |
| A.Set.10 |  | isClassicalVPSolution_iff_on_univ | CoulombCutoff/Infra/VP/SolutionOn.lean:54 | M | SKELETON | L0 | 0 |  |  |
| A.I5.5 |  | vp_solution_unique_on | CoulombCutoff/Infra/VP/SolutionOn.lean:60 | M | SKELETON | L0 | 0 |  |  |
| A.I5.5 |  | exists_vpSolution_on_union | CoulombCutoff/Infra/VP/SolutionOn.lean:67 | M | SKELETON | L0 | 0 |  |  |
| A.I5.4 |  | IsClassicalVPSolutionOn.timeReverse | CoulombCutoff/Infra/VP/TimeReversal.lean:22 | L | SKELETON | L0 | 0 |  |  |
| A.I5.4 |  | IsShortDatum.reflect | CoulombCutoff/Infra/VP/TimeReversal.lean:29 | L | SKELETON | L0 | 0 |  |  |
| A.I4.2 |  | vpSolution_comp_characteristic | CoulombCutoff/Infra/VP/Transport.lean:25 | M | SKELETON | L0 | 0 |  |  |
| A.I4.2 |  | vpSolution_pos | CoulombCutoff/Infra/VP/Transport.lean:32 | M | SKELETON | L0 | 0 |  |  |
| A.I4.3 |  | measurePreserving_characteristic | CoulombCutoff/Infra/VP/Transport.lean:40 | H | SKELETON | L0 | 0 |  |  |
| A.I4.3 |  | map_characteristic_eq | CoulombCutoff/Infra/VP/Transport.lean:49 | H | SKELETON | L0 | 0 |  |  |
| A.I5.5 |  | shortMainNonVacuity_holds | CoulombCutoff/MainTheorem.lean:25 | M | SKELETON | L0 | 0 |  |  |
| A.Set.6 |  | maxCutoffKernel_isCutoffKernel | CoulombCutoff/Setting/CutoffKernel.lean:31 | M | SKELETON | L0 | 0 |  |  |
| A.Set.13 |  | IsShortDatum.isLongDatum | CoulombCutoff/Setting/Data.lean:83 |  | SKELETON | L0 | 0 |  |  |
| A.S1.5 |  | closeEncounter_prob_formula | CoulombCutoff/Short/S1Intro/Dichotomy.lean:39 |  | SKELETON | L0 | 0 |  |  |
| A.S1.5 |  | q_r_asymp | CoulombCutoff/Short/S1Intro/Dichotomy.lean:50 |  | SKELETON | L0 | 0 |  |  |
| A.S1.4 |  | closeEncounterDichotomy | CoulombCutoff/Short/S1Intro/Dichotomy.lean:62 | M | SKELETON | L0 | 0 |  |  |
| A.S2.16 |  | log_bound_of_fixed_time | CoulombCutoff/Short/S2Log/Assembly.lean:30 | H | SKELETON | L0 | 0 |  |  |
| A.S1.1 |  | main_of_fixedTime | CoulombCutoff/Short/S2Log/Assembly.lean:39 | H | SKELETON | L0 | 0 |  |  |
| A.S2.13 |  | bootstrap_step | CoulombCutoff/Short/S2Log/Bootstrap.lean:114 | H | SKELETON | L0 | 0 |  |  |
| A.S2.1 |  | vp_bounds_holds | CoulombCutoff/Short/S2Log/Bounds.lean:62 | M | SKELETON | L0 | 0 |  |  |
| A.S2.6 |  | score_defect_sub_Rcal_le | CoulombCutoff/Short/S2Log/Centred.lean:26 | M | SKELETON | L0 | 0 |  |  |
| A.S2.4 |  | projSecond_hQ_score | CoulombCutoff/Short/S2Log/Centring.lean:24 | L | SKELETON | L0 | 0 |  |  |
| A.S2.4 |  | projFirst_hQ_eq_projSecond | CoulombCutoff/Short/S2Log/Centring.lean:32 | L | SKELETON | L0 | 0 |  |  |
| A.S2.4 |  | projFirst_projSecond_hQ_score | CoulombCutoff/Short/S2Log/Centring.lean:38 | L | SKELETON | L0 | 0 |  |  |
| A.S2.14 |  | entropy_le_of_log_bound | CoulombCutoff/Short/S2Log/EntropyBound.lean:37 |  | SKELETON | L0 | 0 |  |  |
| A.S2.10 |  | exceptional_times_small | CoulombCutoff/Short/S2Log/ExceptionalTimes.lean:27 | M | SKELETON | L0 | 0 |  |  |
| A.S2.17 |  | N_mul_shortCutoff_sq_le | CoulombCutoff/Short/S2Log/Exponents.lean:23 | L | SKELETON | L0 | 0 |  |  |
| A.S2.17 |  | shortCutoff_inv_sq | CoulombCutoff/Short/S2Log/Exponents.lean:27 | L | SKELETON | L0 | 0 |  |  |
| A.S2.17 |  | sqrt_pScale_div | CoulombCutoff/Short/S2Log/Exponents.lean:31 | L | SKELETON | L0 | 0 |  |  |
| A.S2.17 |  | tendsto_rpow_mul_exp_neg_pScale | CoulombCutoff/Short/S2Log/Exponents.lean:36 | L | SKELETON | L0 | 0 |  |  |
| A.S2.5 |  | selfField_sub_cutoff_le | CoulombCutoff/Short/S2Log/FieldError.lean:24 | L | SKELETON | L0 | 0 |  |  |
| A.S2.12 |  | sup_P_small_on_mesh | CoulombCutoff/Short/S2Log/Mesh.lean:72 | H | SKELETON | L0 | 0 |  |  |
| A.S2.2 |  | logRatio_deriv | CoulombCutoff/Short/S2Log/Score.lean:25 | M | SKELETON | L0 | 0 |  |  |
| A.S2.9 |  | stopped_failure_prob_le | CoulombCutoff/Short/S2Log/Stopping.lean:30 | H | SKELETON | L0 | 0 |  |  |
| A.S2.15 |  | tv_marginal_le | CoulombCutoff/Short/S2Log/TVDeduction.lean:23 | M | SKELETON | L0 | 0 |  |  |
| A.S2.7 |  | transfer_bound | CoulombCutoff/Short/S2Log/Transfer.lean:27 | L | SKELETON | L0 | 0 |  |  |
| A.S2.11 |  | norm_particleForce_le | CoulombCutoff/Short/S2Log/Velocities.lean:26 |  | SKELETON | L0 | 0 |  |  |
| A.S2.11 |  | velocities_le_of_initial | CoulombCutoff/Short/S2Log/Velocities.lean:33 |  | SKELETON | L0 | 0 |  |  |
| A.S2.11 |  | initial_velocities_le | CoulombCutoff/Short/S2Log/Velocities.lean:42 |  | SKELETON | L0 | 0 |  |  |
| A.S3.2 |  | Mscale_eq_MScale | CoulombCutoff/Short/S3Product/Defs.lean:35 | L | SKELETON | L0 | 0 |  |  |
|  |  | SlicedBounds.isProbabilityMeasure | CoulombCutoff/Short/S3Product/Defs.lean:66 |  | SKELETON | L0 | 0 |  |  |
| A.S3.7 |  | force_exponent_inequalities | CoulombCutoff/Short/S3Product/Exponents.lean:29 | L | SKELETON | L0 | 0 |  |  |
| A.S3.6 |  | force_inner_sq_sum_le | CoulombCutoff/Short/S3Product/ForceAssembly.lean:33 |  | SKELETON | L0 | 0 |  |  |
| A.S3.6 |  | force_sq_sum_le | CoulombCutoff/Short/S3Product/ForceAssembly.lean:43 |  | SKELETON | L0 | 0 |  |  |
| A.S3.5 |  | force_inner_expectation_le | CoulombCutoff/Short/S3Product/ForceInner.lean:31 | M | SKELETON | L0 | 0 |  |  |
| A.S3.4 |  | force_outer_part_le | CoulombCutoff/Short/S3Product/ForceOuter.lean:39 |  | SKELETON | L0 | 0 |  |  |
| A.S3.3 |  | force_row_bound | CoulombCutoff/Short/S3Product/ForceRows.lean:29 |  | SKELETON | L0 | 0 |  |  |
| A.S4.10 |  | active_bound | CoulombCutoff/Short/S4Average/Active.lean:37 | M | SKELETON | L0 | 0 |  |  |
| A.S4.23 |  | averaging_core | CoulombCutoff/Short/S4Average/Assembly.lean:80 | H | SKELETON | L0 | 0 |  |  |
| A.S4.23 |  | fixed_time_of_averaging | CoulombCutoff/Short/S4Average/Assembly.lean:101 | H | SKELETON | L0 | 0 |  |  |
|  |  | shellKernel_sum | CoulombCutoff/Short/S4Average/Caps.lean:45 |  | SKELETON | L0 | 0 |  |  |
| A.S4.4 |  | caps_bound | CoulombCutoff/Short/S4Average/Caps.lean:50 |  | SKELETON | L0 | 0 |  |  |
|  |  | gP_crude_bound | CoulombCutoff/Short/S4Average/Caps.lean:73 |  | SKELETON | L0 | 0 |  |  |
| A.S4.21 |  | colouring_good | CoulombCutoff/Short/S4Average/Colouring.lean:42 | H | SKELETON | L0 | 0 |  |  |
| A.S4.21 |  | colourSum_expectation | CoulombCutoff/Short/S4Average/Colouring.lean:60 | H | SKELETON | L0 | 0 |  |  |
| A.S4.17 |  | common_label_expectation | CoulombCutoff/Short/S4Average/CommonLabel.lean:35 |  | SKELETON | L0 | 0 |  |  |
| A.S4.17 |  | common_label_bound | CoulombCutoff/Short/S4Average/CommonLabel.lean:46 |  | SKELETON | L0 | 0 |  |  |
| A.S4.1 |  | exists_cutoffProfile | CoulombCutoff/Short/S4Average/Defs.lean:57 | M | SKELETON | L0 | 0 |  |  |
|  |  | forceDefect_eq_sum_Cik | CoulombCutoff/Short/S4Average/Defs.lean:141 |  | SKELETON | L0 | 0 |  |  |
|  |  | UQ_add | CoulombCutoff/Short/S4Average/Defs.lean:148 |  | SKELETON | L0 | 0 |  |  |
| A.S4.24 |  | averaging_exponent_inequalities | CoulombCutoff/Short/S4Average/Exponents.lean:35 | M | SKELETON | L0 | 0 |  |  |
| A.S4.11 |  | Gamma_bound | CoulombCutoff/Short/S4Average/Gamma.lean:30 | M | SKELETON | L0 | 0 |  |  |
| A.S4.12 |  | goodSet_exists | CoulombCutoff/Short/S4Average/Good.lean:45 | H | SKELETON | L0 | 0 |  |  |
| A.S4.7 |  | Hvisit_row_le | CoulombCutoff/Short/S4Average/Hdef.lean:38 | M | SKELETON | L0 | 0 |  |  |
| A.S4.20 |  | two_partner_tail | CoulombCutoff/Short/S4Average/LaplaceTail.lean:36 | H | SKELETON | L0 | 0 |  |  |
| A.S4.22 |  | lastSum_eq_diag_add_triple | CoulombCutoff/Short/S4Average/Last.lean:30 |  | SKELETON | L0 | 0 |  |  |
| A.S4.22 |  | last_sum_le | CoulombCutoff/Short/S4Average/Last.lean:36 |  | SKELETON | L0 | 0 |  |  |
| A.S4.15 |  | long_sum_le | CoulombCutoff/Short/S4Average/LongSum.lean:30 | H | SKELETON | L0 | 0 |  |  |
| A.S4.6 |  | pairs_bound | CoulombCutoff/Short/S4Average/Pairs.lean:32 | H | SKELETON | L0 | 0 |  |  |
| A.S4.1 |  | centred_primitive | CoulombCutoff/Short/S4Average/Primitives.lean:25 | M | SKELETON | L0 | 0 |  |  |
| A.S4.16 |  | restrict_good_cost | CoulombCutoff/Short/S4Average/Restrict.lean:33 | L | SKELETON | L0 | 0 |  |  |
| A.S4.5 |  | rows_bound | CoulombCutoff/Short/S4Average/Rows.lean:28 | M | SKELETON | L0 | 0 |  |  |
| A.S4.13 |  | time_change_rows | CoulombCutoff/Short/S4Average/TimeChange.lean:31 | M | SKELETON | L0 | 0 |  |  |
| A.S4.2 |  | DN_primitive_eq | CoulombCutoff/Short/S4Average/Translation.lean:31 | H | SKELETON | L0 | 0 |  |  |
| A.S4.19 |  | two_partner_second_moment | CoulombCutoff/Short/S4Average/TwoPartners.lean:32 | H | SKELETON | L0 | 0 |  |  |
| A.S4.18 |  | two_time_integral_le | CoulombCutoff/Short/S4Average/TwoTime.lean:29 | H | SKELETON | L0 | 0 |  |  |
| A.S4.8 |  | visit_implies_H | CoulombCutoff/Short/S4Average/VisitH.lean:23 | M | SKELETON | L0 | 0 |  |  |
| A.S4.3 |  | visit_projection | CoulombCutoff/Short/S4Average/Visits.lean:27 |  | SKELETON | L0 | 0 |  |  |
| A.S4.14 |  | DN_weight_le | CoulombCutoff/Short/S4Average/WeightDeriv.lean:32 |  | SKELETON | L0 | 0 |  |  |
| A.S4.14 |  | DN_weight_eq_zero | CoulombCutoff/Short/S4Average/WeightDeriv.lean:47 |  | SKELETON | L0 | 0 |  |  |
| A.S4.9 |  | weight_mem_Icc | CoulombCutoff/Short/S4Average/Weights.lean:41 | L | SKELETON | L0 | 0 |  |  |
| A.S4.9 |  | weight_eq_one | CoulombCutoff/Short/S4Average/Weights.lean:46 | L | SKELETON | L0 | 0 |  |  |
| A.S5.9 |  | adjoint_solution_C2b | CoulombCutoff/Short/S5Consequences/Adjoint.lean:77 | H | SKELETON | L0 | 0 |  |  |
| A.S5.5 |  | encounter_prob_le | CoulombCutoff/Short/S5Consequences/Encounters.lean:64 | M | SKELETON | L0 | 0 |  |  |
| A.S5.10 |  | fluct_derivative_identity | CoulombCutoff/Short/S5Consequences/FluctIdentity.lean:50 | H | SKELETON | L0 | 0 |  |  |
| A.S5.11 |  | fluctCovMatrix_posSemidef | CoulombCutoff/Short/S5Consequences/Fluctuations.lean:64 | H | SKELETON | L0 | 0 |  |  |
| A.S5.11 |  | fluctuation_clt_holds | CoulombCutoff/Short/S5Consequences/Fluctuations.lean:89 | H | SKELETON | L0 | 0 |  |  |
| A.S5.3 |  | forceDefect_norm_le | CoulombCutoff/Short/S5Consequences/ForceDefect.lean:36 |  | SKELETON | L0 | 0 |  |  |
| A.S5.3 |  | E_forceDefect_sq_le | CoulombCutoff/Short/S5Consequences/ForceDefect.lean:43 |  | SKELETON | L0 | 0 |  |  |
| A.S5.4 |  | sup_Z_sub_barZ_sq_le | CoulombCutoff/Short/S5Consequences/Gronwall.lean:36 | M | SKELETON | L0 | 0 |  |  |
| A.S5.6 |  | velocity_param_le | CoulombCutoff/Short/S5Consequences/Neighbours.lean:49 | H | SKELETON | L0 | 0 |  |  |
| A.S5.6 |  | neighbour_count_param_le | CoulombCutoff/Short/S5Consequences/Neighbours.lean:57 | H | SKELETON | L0 | 0 |  |  |
| A.S5.6 |  | neighbour_sum_param_le | CoulombCutoff/Short/S5Consequences/Neighbours.lean:68 | H | SKELETON | L0 | 0 |  |  |
| A.S5.6 |  | neighbour_sum_le | CoulombCutoff/Short/S5Consequences/Neighbours.lean:78 | H | SKELETON | L0 | 0 |  |  |
| A.S5.2 |  | trajectory_error_holds | CoulombCutoff/Short/S5Consequences/Trajectories.lean:82 | M | SKELETON | L0 | 0 |  |  |
| A.S5.1 |  | transfer_fixed_time_estimates | CoulombCutoff/Short/S5Consequences/Transfer.lean:39 | M | SKELETON | L0 | 0 |  |  |
| A.S5.7 |  | visit_contributes_to_H | CoulombCutoff/Short/S5Consequences/Traversal.lean:30 | H | SKELETON | L0 | 0 |  |  |

## Fable log

| # | Node | Trigger | Outcome |
|---|---|---|---|

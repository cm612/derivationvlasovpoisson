# D2c interface audit and proof dependency closure

The following table gives every intermediate hypothesis family; none is a
hypothesis of MainConclusion or repulsive_main_from_plan. Exact declarations
are in the five D2c blueprint files. F1–F3 and P1–P5 remain owned by their
designated writers; D1–D16/G13 approved in D2b remain unchanged.

| Premise at consumer | Node providing it |
|---|---|
| RepulsiveData | theorem assumptions only, S4 proves precise example |
| probability markLaw, product decomposition | markLaw_facts, initialMeasure from F3 |
| actual good path, conull law/density | particleFlow_facts / particleLaw_density (F2/F3) |
| TransportsReference | referenceFlow_exists (S2/F3) |
| radial cutoff, smooth core side bounds | radialCutoff_exists, coreForce facts F1, D01 |
| kernel centring and integrability | score_velocity_cancel, centredScore_facts, primitive_transport, L3/L5 |
| p, D, τ, R, λ, exponent gains | primary_scale_gaps, block_scale_gaps, secondary_scale_gaps S3; fixed log powers log_power_small |
| first stop, fixed-time density, sampled grid, bad-time and cap | stopTime_facts, likelihood_transfer, transferred_tests, preStop_path_caps F5 |
| visit and primitive derivative and moment | characteristic_visit, primitive_shell_bounds, primitive_product_test, middleGrad_bounds, middle_primitive_chain A01–05 |
| near/repeated and distinct triple error | middle_near_repeated_test A06, middle_distinct_test A07 via P1/P5 |
| C independent of B in exterior time estimate | outermost_test & exterior_integral A04/A08 |
| finite components and measurability | component_geometry, physical_component_measurable C1 |
| fixed chart tuning c₀,c₁,C₂ | cube_shape_test, geometric_step_tests C5; same tuning used in C3/L8/I:main and B9 |
| large component count, small component work | cube_shape_test + path cover + projected_virial V1 → geometric_step_tests |
| row bounds all sources, physical/reference packing, relative exterior | exterior_step_test C4/F5, C6 as in geometric_step_tests |
| EdgePrices including per-edge strict threshold | product dyadic tests P1,P3, geometric_step_tests C7/C8 |
| extrema finite and core impulse comparisons | step_extrema_facts, relative_pair_comparison D22 |
| integrated exterior row squares, ∑all d_i, absolute exterior row to R | C4 transported time test, C11 square bootstrap + omitted velocity tails F5, packing C12 (comparison_from_prices blueprint) |
| actual step square/linear/work | short_step_comparison C3, geometric_step_tests and comparison_from_prices |
| shell family and residual | restart_shell_decompose, primitive_tiny_ball L2 |
| visit/annulus/Taylor/pointwise derivative | shell_taylor L3 D25; n0,n1 available for both arrays, Taylor small increments only |
| clipped coefficients, Gram, repeated-source mass | clipped_coefficient_test L4, shell_gradient_gram L5, repeated_source_mass L6 |
| signed and positive coefficient test and arbitrary limited output deletions | shell_variation_test L7; conditioned fibres P5 with fixed lists |
| reference-only canonical lists and endpoint error | canonical_primitive_test L1 and restart_step_test L8 |
| inner integral compared with signed large work | inner_primitive_comparison I:main C2 |
| bounded launch groups, free balls and initial exceptional set | launch_group_test B3 |
| ordered entries, regular guards | construct_entries, regular_block_geometry B4; terminal prefixes allowed tied order |
| free-ball packing and cross force, full and growing exterior | launch_group_test, regular_block_geometry, regular_crossing B5 |
| physical dimensionless data, exterior occupation, full path embedding | block_rescaling B1; actual path F3, S3, B4/B5; explicitly mark p.N=N and membership |
| prefix input to stress | prefix_input_from_occupation G13 |
| physical absolute and signed work on capped prefix | block_absolute_and_score B1 with arbitrary fixed Cext, from block_work_rescaled D16 |
| nominal bump on arbitrary prefix | nominal_removable_bound B1 (D15 variant below), entryBump_exists |
| continued source packing, Y absorption | B3/B4, radialLog_facts and mixed_impulse_bound B6/B7 D32 |
| velocity entry impulse price and encounter bump count | velocity_entry_charge, block_entry_count B5/B8 |
| cap k and Y+signed score small | growing_block_test B3–B8 |
| signed work on large components | large_work_test B9; input size count supplied by I:main |
| stopping removal, entropy identity, finite marginal KL, TV | likelihood_stop_removed, entropy_likelihood_identity, entropy_to_marginals E1 |
| final headline | repulsive_main_from_plan T2 exactly same hypotheses and conclusion as repulsive_main_extended; T1 by σ≤δ/1000. Finite N handled by deterministic rate cap. |

## Two necessary interface clarifications for chief
* D15's existing removable_work_bound assumes k≤p.T and normalises freeCoordinate
by p.T. A capped prefix may be arbitrarily short, and the physical bump
in II:eq:test uses nominal H. We have **not edited** D15. Added
nominal_removable_bound (Blocks/Rescale.lean) with p.T≤Tnom and k≤Tnom.
Its proof on paper: use Tnom throughout D15 as in STRESS.md. Free Hessian
time/space derivatives are O(1/Tnom)≤O(1/(1+p.T)) up to a constant since
Tnom≥1. For long jump pairs r>Tnom, total λk³/Tnom≤λk²; for short
r≤Tnom, |w|≤11, free coordinate difference ≤r/Tnom+(t/Tnom)|w|≤12,
so chord majorant comparable at either endpoint with the same absolute
packing. Jump bound CλkQ+, with Q+ bounded by initial + additions +
exterior + signed majorant, absorb as before. No extension of particles
past prefix; does not change approved D15. Cext chosen before C in physical
absolute bound for first-contact prefix as specifically ordered.
* Setting/Law.lean already declares T1/T2 with OPEN proofs, and all new
modules import its definitions. Final/Main.lean states the exact T2 interface
repulsive_main_from_plan, without invoking the old OPEN headline. To insert
the final proof the chief should move the original headline declarations
to a downstream file or split Law definitions into an earlier module;
do not add a circular import or change the theorem type.

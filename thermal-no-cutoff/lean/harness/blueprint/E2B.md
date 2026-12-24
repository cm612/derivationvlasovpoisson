# Gate E2b: statements of the lemma inventory (Part E)

All files under `ThermalChaos/{Partition,Stop,Chaos,Paths,Final}`; all compile (statements with `sorry`,
except the proved assemblies listed below). E2a definitions unchanged.

## Files and blocks
- Partition/Marked: P6 `fixed_marks_partition` (+ `markedLaw`). Partition/Split: A1 `split_decomposition`.
- Partition/Repulsion: R1 `repel_energy_bound`, `repel_global`, `gibbs_variational`, `repel_entropy_identity`; R2 `repel_kl_bound`, `block_marginal_tv`, `repel_marginal_tv`.
- Stop/Rows A2 `row_estimate`; Stop/Definition A3a (`stopTime`, `exitEvent`, `stopTime_facts`); Stop/Transfer A4; Stop/Maxwell A5; Stop/Moments A6; Stop/Work A7; Stop/Flux A8, A9; Stop/SmoothEnergy A10; Stop/Loss A11, A3b (`loss_explicit`, `loss_of_explicit` PROVED).
- Chaos/CommonEvent A12 (`attractionConclusion_iff` PROVED); Chaos/Marginals A13 (`attraction_conclusion_of_common_set` PROVED); Chaos/LongTime A14.
- Paths/Force T1-T2; Paths/Compare T3-T4; Paths/Sharp T5; Paths/Encounters T6-T7; Paths/Empirical T8; Paths/Motion T9; Final/Divergence T10.
- Final/Assembly (all PROVED from the lemmas): `attraction_of_lemmas`, `repulsive_entropy_of_lemmas`, `long_time_attraction` (rem:time, unconditional), `paths_of_lemmas`.

## Implication graph (acyclic)
- `attraction` <- row_estimate, loss_explicit + loss_of_explicit, common_set_entropy, attraction_conclusion_of_common_set.
  - common_set_entropy <- common_event_mass, jump_mean, likelihood_bound, gibbs_variational, laws_symmetric.
  - loss_explicit <- initial_failure, L_exit, R_exit, twoPairs_exit, lowEnergy_exit, closeReach_exit; these <- transfer_estimate (A4), maxwell_integral/velocity_integration (A5), l2_bound/marked_bound (A6), A7-A10, RowEstimate (A2), split_decomposition (A1), fixed_marks_partition (P6), stopTime_facts.
  - attraction_conclusion_of_common_set <- marginal_tv_common_set <- klDiv_marginal_mul_le, Pinsker (Part A).
- `repulsive_entropy` <- repel_global, repel_kl_bound, repel_marginal_tv (<- repel_energy_bound, gibbs_variational, block_marginal_tv).
- `long_time_attraction` <- row_estimate, loss_explicit, long_time_entropy, long_time_mass, long_time_tv.
- `paths` <- paths_probability (<- gronwall_comparison, forcing_eq_Y0, force_integral_close, force_error_mean), min_distance_probability (<- crossing_estimate + loss), tagged_probability (<- tagged_transfer <- encounter_moments, transfer_estimate).
  - force_integral_close <- force_error_transfer <- velocity_integration, l2_bound, marked_bound, force_variance, force_replacement.
- Sharpness (`paths_sharp`) <- force_mean_lower, force_double_integration, force_integral_close, gronwall_comparison. Not a headline of E2a.
- T8 (`empirical_paths`, `no_close_encounters`) <- `paths` clauses. T9 (moving profiles) <- local flow uniqueness. T10 independent.

## Differences from the paper (all intentional, reviewed)
1. Stopped quantities are explicit (`stopTime`, `exitEvent`); the paper's "M-dependent constants" appear as `timeWeight C M A T = C (1+T) exp(C M e^{AT})`.
2. N0 independent of T and M (comes only through RowEstimate, split_kernel, 2q < R).
3. Marks in P6/A6 must be distinct; `gibbs_variational` needs `Integrable f P`; both mathematically necessary.
4. `RowEstimate g beta Crho a` is a predicate packaging the paper's eq:row estimates (a0 from `row_estimate`); the paper's eq:marked covers p = 1/2, 1 only; the (q/r)^{3/2} bound of A12b uses RowEstimate(1) with k = 2 plus a direct pair integral.
5. `stopTime_facts` requires `0 < a < 1/16` and `probabilityDensity`.
6. Thresholds in kappa are of the form "exists kappa0 forall kappa <= kappa0" (A12, A14, T3, T7).
7. `force_integral_close` carries a tolerance factor theta (paper theta = 1; theta = c/2 used for T5).
8. T8 is stated for bounded-Lipschitz functionals of the lifted path (sup distance); passing to all bounded continuous functionals is the portmanteau step, not formalised.
9. T10: `lintegral` of exp(-beta H) over `configMeasure` equals top; no fixed-N global existence is claimed.
10. Integrals that can fail to be integrable are `lintegral`/`evariance` in ENNReal; Bochner integrals (pathError, forcingError) only on alive paths.

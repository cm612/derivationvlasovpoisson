# Part E: status of the proofs

Source: `Coulomb-attractive.tex` (frozen). Statements: 109 library statements, 38 proved so far (2026-12-24), all approved and frozen (Gates E2a, E2b); the 3 headline theorems follow from the lemmas by `ThermalChaos/Final/Assembly.lean`. Plan of the infrastructure proofs: `blueprint/E-PROOFS.md`, with statement files `blueprint/lean/{Green,Flow,OneSided,Equilibrium}Proofs.lean`. Proof phase opened 2026-12-24.

Definitions of `Infra/{Green,OneSided,Flow}.lean` and `Setting/Equilibrium.lean` are in `…Defs.lean` files, so that proof files never import the statement they prove.

| Block | Files | State |
|---|---|---|
| Tier 0, 1: prelude of the torus | `Infra/Torus/Prelude.lean` | PROVED (haikuC55), standard axioms |
| Tier 0, 2: torus Green function, copy of Part C | `Infra/Torus/{Cutoff,FourierModes,Periodize,FourierCoefficients,FourierInverse,Coulomb}.lean` | PROVED (haikuC55), standard axioms; compared with Part C: only the namespace, `cell`, `lattice` and imports differ, and `exists_torus_interaction` is left out (it needs the structure `Interaction` of Part C) |
| Tier 0, 3: periodic Laplacian (Part C `Setting/Oddness.lean`) | `Setting/Oddness.lean`; GB1, GB2 in `Infra/Torus/Identity.lean` | PROVED (haikuC56), standard axioms; GB4 in `Infra/Torus/Unfold.lean` PROVED (haikuC56); GB3 in `Infra/Torus/Newton.lean` PROVED (dot W1); GB5–GB7 `Infra/Torus/Green.lean` PROVED, `torusGreen_exists_unique`, `torusGreen_facts`, `torusGreen_poisson_off` closed; GC1–GC4 `Infra/Torus/Bounds.lean` PROVED, `green_bounds` closed; GD PROVED, `mollifier_facts` closed; GE PROVED (`Infra/Torus/Split*.lean`), `green_split` closed (dot W1) |
| Tier 0, 4 and GA: `geometry_facts` | `Setting/GeometryProofs.lean` | PROVED (haikuC58), `geometry_facts` closed |
| Tier 0, 5: kernel estimates on the torus | to be decided | not started |
| OneSided OA–OE, OI | `Infra/OneSided/{Psi,Centered,Martingale,Expectation,Proxy}.lean` | OA, OB, OC, OI PROVED: `psi_facts`, `centered_facts`, `restricted_martingale`, `negative_restriction` closed; OD PROVED: `remainder_expectation` closed; OE PROVED: `remainder_proxy` closed; OH `Exponential.lean` PROVED with OG as input (haikuC60) |
| Flow FA–FD | `Infra/Flow/*.lean` | PROVED: `local_particle_flow`, `lifetime_facts`, `finite_lifetime_close`, `flow_measurable`, `flow_volume` closed; also `live_distinct`, `flow_energy_const`, FE6; FE1–FE7, FE9 PROVED: `laws_probability`, `B_correction`, `flow_likelihood` closed; FE8 PROVED, `sublaw_density` closed; FE10 `path_events_measurable` PROVED up to `referenceFlow_facts` (dot P) |
| Equilibrium EA, EF | `Setting/Equilibrium/{Gaussian,Norm,TrapExample}.lean`, FE6 `Infra/Flow/Potential.lean` | EA, FE6 PROVED, `mu_probability`, `thermalNorm_facts` closed; EF PROVED, `trap_equilibrium_example` closed (haikuC59) |
| Equilibrium EB, EC, EE | `Setting/Equilibrium/{Potential,Regular,TorusCase}.lean` | EE PROVED, `torus_equilibrium` closed; EB PROVED, `potential_bounds` closed; EC1–EC4, EC7 PROVED (EC3 corrected: moment bound for the trap only); EC5, EC6 in progress (haikuC66, `Setting/Equilibrium/{RegularKernel,RegularTwo,Regular}.lean`; shorter route for EC5 in the plan) (haikuC62: `Force`, `PotentialBounds`, `Canonical`, `LocalSplit`) |
| Green GF | `Infra/Smooth/{Lower,TrapPositive,Mfun,TorusPositive}.lean` | GF1, GF4, GF5 PROVED, `smooth_B_lower_of`; GF2, GF3b, GF3c PROVED (`TorusPositive.lean`, `Mfun.lean`); GF3a in progress (haikuC63: `Expansion`) |
| OneSided OF, OG | `Infra/OneSided/{Entropy,EntropyProxy,Herbst}.lean` | OF PROVED: `entropy_tensorisation`, `entropy_proxy` , `selfBounding_exponential`, `one_sided_exponential` closed; OJ PROVED with `green_split`, `smooth_B_lower` as inputs: `partition_estimate_of` (haikuC61, `OneSided/Partition/{Data,Lower,Small,Split,Large}.lean`) |
| Tier 1–3, the rest | see plan, section 5 | not started |
| 69 statements of Gate E2b (main part) | `blueprint/E-PROOFS-MAIN.md` | proof plan being written (auditor) |
| Equilibrium ED | `Setting/Equilibrium/Reference.lean` | ED1–ED3 PROVED up to EC (dot P); ED4 in progress |
| Partition PM, RE, REI, RK | `Partition/Repulsion/{Laws,Energy,Integrable,Entropy,Bound}.lean` | `Laws.lean` PROVED: `markedLaw_facts`, `gibbs_variational`, `laws_symmetric`, `block_marginal_tv` closed; `Energy.lean` PROVED: `repel_energy_bound`, `repel_global` closed; `Integrable.lean` PROVED; RK in progress (haikuC64) |
| Partition FM, SK, JP, HD, SD | `Partition/{Marks,Kernel}/*.lean` | `Marks/{Tail,Fixed}.lean` PROVED; `fixed_marks_partition` closed CONDITIONALLY (it uses the open `smooth_B_lower`; not counted as proved); `Kernel/Potential.lean` PROVED, `jKernel_potential` closed; rest in progress (haikuC65) |
| Stop | packages ST-0 … ST-8 of `blueprint/E-PROOFS-MAIN.md` | ST-0, ST-2: dot P (`ball_integral`, five facts on `stopTime` PROVED); ST-3: dot W1 after GE; ST-1, CH-1: next free writer of the chief, or W2 |

# Part E — Phase 1 plan: thermal Coulomb without cutoff

Source: ../../Coulomb-attractive.tex, all 1011 lines, main d8972f1f8bb535e895d8e534bde940ef01008cee; L = TeX line. Same pins as Part A. Proposal: ThermalChaos package and namespace, only Part A and Mathlib dependencies. Phase 1 no Lean code. Sizes are estimated proof lines ±50%; split into lemmas ≤150 lines. See AUDIT-TEX.md and DECISIONS.md.

## 1. Architecture

Two geometries (flat torus, Euclidean harmonic trap); sign convention here σ=+1 attraction, −1 repulsion, opposite to sign of force in Part A. Bounded equilibrium density is a genuine hypothesis in the trap, with explicit local-contraction example as separate theorem. The torus uniform equilibrium and exact zero-mean periodic Green kernel must be constructed. Neither existence of uncut particle flow globally under attraction nor invariance of a Gibbs law may be assumed. Use unique smooth maximal local flow on open collision-free phase space, jointly Borel cemetery extension, stopping before distance q², volume on open survival domain from finite-dimensional Hamiltonian Liouville. Repulsive flow global on this space by energy. Product law and likelihood ratio are explicit from stationarity and energy; use unnormalised sublaw until stop and conditioned law on common event.

Proof routes: (i) one-sided restricted MGF for centred nonnegative kernel, using elementary tensorised entropy and resampling, (ii) Coulomb mollification and positive quadratic form, (iii) repulsive entropy, (iv) attraction stopped likelihood with unique close pair and relative-energy lower bound, integrate Maxwell velocity to cancel singular exponential; flux and work then close loss, (v) common event entropy using nested stops, (vi) absolute mean force concentration and crossing estimates for both signs. Critical new work: torus Green construction, uncut flow law, entropy tensorisation, stopped Maxwell compensation. No literature result to become a hypothesis.

## 2. Inventory
| ID | L | exact content / running claims | deps | lines |
|---|---|---|---|---|
| S1 | 55–82 eq:motion | torus and R³, W, periodic vs Euclidean Coulomb G, smooth correction and derivatives, sign, force on distinct positions, VP field | K1–K3 | 650 |
| S2 | 84–98 eq:equilibrium | bounded positive equilibrium probability density via normalized Gibbs factor; bounded U, grad U, derivative rho Gaussian trap, Hess U by moving derivative; E Lipschitz, Maxwellian normalisation and stationary classical solution | S1,K1,K3 | 850 |
| S3 | 99–107 | uniform torus example, trap example beta*omega²=1 small beta contraction in weighted L∞ densities ≤2gamma, no unconfined probability | S2 | 800 |
| S4 | 109–119 | q=1/N, N≥2, initial iid law Q, maximal lifetime, cemetery extension, marginals, TV and KL | F1–F3 | 450 |
| K1 | 65–76 | Euclidean singularity and torus zero mean Green -ΔG=4π(δ0−1) distributional; construct from localized fundamental solution + smooth Fourier correction; uniqueness, periodic evenness, bounded smooth correction near zero, integrability | analysis | 2300 |
| K2 | 383–412 | radial probability mollification and convolution, Newton spherical mean, H_a≥0 supported radius2a and ≤1/r; torus periodisation equality modulo constant, b≤Ca²,v≤Ca; g bounded smooth | K1 | 1100 |
| K3 | 397–401 | positive quadratic form of g for signed empirical-minus-probability measure, diagonal bound C/a, B_g≥−C/a, all N; torus via Poisson energy or Fourier, whole space via Gaussian positive-definite integral | K1,K2 | 1200 |
| F1 | 109–112,436–437,529–531 | existence and uniqueness maximal uncut local solution from collision-free data; continuous dependence, positive lifetime; finite lifetime leaves compacts; trap linear growth, away from q² no finite failure | S1, A.Flow | 1500 |
| F2 | 436–442 eq:ratio | open survival domains, smooth injective flow between domains and volume preservation (finite local truncations, Part A hamFlow or Jacobi), measurable inverse, joint measurable cemetery path, relabel symmetry | F1 | 1500 |
| F3 | 424–442 eq:correction,eq:ratio | Hamiltonian conserved, B centre identity and O(1); iid thermal Q proportional exp[-β(H+σ B)], stopped and conditioned likelihood by inverse flow | S2,F2 | 600 |
| P1 | 293–329 eq:one | symmetric nonnegative measurable h, b,v finite; double centring exact, z_m, one-sided restriction; remainder ψ(s)=sqrt(1+s²)−1 with e^u1_{u≤Λ}≤1+u+Aψ(u); product conditioning E exp(2λB−AF) indicator≤1 | measure/product | 700 |
| P2 | 335–339 | C-S and E F≤Cλ²v by degeneracy, F≤Cn|λ|b | P1 | 250 |
| P3 | 342–360 | independent resampling, convex ψ directional bound, sum positive replacement square≤C|λ|b F; derivative inequality | P1 | 700 |
| P4 | 362–379 | tensorise entropy on independent product, conditional covariance and one-sided replacement, Φ'(s), integrate differential inequality to obtain log E exp(AF)≤2A E F; full eq:one | P1–P3 | 1000 |
| P5 | 157–163,382–412 eq:partition | s≥0 lower Jensen, upper C min(s²,s^1.5), optimize a for large s, small s G shifted nonnegative, all fixed N and bounded probability density | P4,K2,K3 | 500 |
| P6 | 414–421 rem:fixed | prescribed finite k distinct positions, bound negative exponential uniform N via deleting h terms bounded below −2kb, proof also repeated positions with +∞ convention if approved | P4,P5 | 300 |
| R1 | 444–456,164–166 | repulsion positive potential lower-bounded and coercive at collisions; energy controls velocity/trap, global for all distinct starts; expectation energy finite; entropy identity, Gibbs inequality using -2βB and P5, uniform finite KL | F3,P5 | 700 |
| R2 | 168–169,745–750 | block entropy superadditivity + Pinsker, repulsive TV uniform all t≥0 | R1,A.Entropy | 200 |
| A1 | 467–483 eq:split | j=(1/r−1/q)_+, h=H_a−j extended continuous, nonnegative≤Ha, qh≤1,Lipschitz q^-2; L=B_g,D=B_h,J≥0,R=max row; equality B=L+D+J+O(1) with j*rho≤Cq² | K2,F3 | 750 |
| A2 | 484–504 eq:row | uniform conditional restricted e^{λD} for |λ|≤8β and prescribed k positions; delete ≤Ck, threshold 1+1616β; initial row rare N^-30 by N^Y inequality; exp(c|L|) finite by P4 both signs | A1,P4 | 650 |
| A3 | 506–535 eq:loss | initial four tests, failure small, nested symmetric τ_M first of 4 closed stops, e_ij, cap K(t), continuation before stop; main loss deferred A7–A11 | A1,A2,F1,F3 | 800 |
| A4 | 537–550 eq:transfer | surviving sublaw at fixed t, RN factor from F3 with |B0|≤M, |L|<K(t), restrictions R≤100, U and P e^{σβJ}; no invariance assumption | A3,F2,F3 | 450 |
| A5 | 551–580 eq:maxwell,position,speed | S=max(1,q/r_min), unique near pair J=S−1, relative Gaussian w independent remaining orthogonal coords, radial substitution, moment with p=0,1, d·V conditional mean≤C|d|(1+|w|); retained position restriction | A4,S2 | 850 |
| A6 | 582–599 eq:l2,marked | ∥PS∥₂ bounded via P^8,S^{8/3}; conditional marked positions bound p=1/2,1 including fixed singular pair terms, free endpoint radial contribution Cq³ (≤N² total) | A2,A5 | 500 |
| A7 | 602–636 eq:work | local relative energy derivative cancels mutual singular force, other force bound smooth correction/trap; visiting-pair work via A5–A6, spatial integral O(q³), e below −1 implies cost≥1 since last entry2q | A3,A5,A6 | 650 |
| A8 | 638–651 eq:flux | annulus travel ≥b reaching b≤q from outside2b, expected marked speed (N²/b)∫ r²(1+q/r) = N²b²+Nb, b=q² stop | A5,A6 | 400 |
| A9 | 652–662 | two distinct close pairs, union time when both≤3q, speed length≥q, spatial integral O(q⁶) for three/four endpoints including weighted marked term; bound N⁴q⁵ | A5,A6 | 500 |
| A10 | 664–701 | d gradient of smooth L, conditional centred bounded row Hoeffding Gaussian mgf, global and conditional pair second moment; if |L| hits K variation threshold, J=0 exp tail and J>0 weighted q/r cost 1/N | A2,A4,A5 | 850 |
| A11 | 703–709 eq:loss | R AC max Lipschitz, derivative ≤Cq^-2∑|V|, reach100 needs variation≥50 at R>50; transfer PS L² row tail; add all losses incl ties | A3,A6,A7–A10 | 350 |
| A12 | 711–743 | M*=floor κlog N, nested G_m, least integer m and mean bounded, common survival G; RN conditional law and entropy bound using m, D and J, E J≤N^-11/12; restricted Gibbs Jensen absorb half H | A11,A5,A6,F3,A2 | 700 |
| A13 | 126–142,745–751 theo:main,eq:chaos | attraction survival and common-set bounded KL and marginals TV C(√(k/N)+N^-α), mixture with cemetery, repulsive case | A12,R2 | 350 |
| A14 | 753–765 rem:time | growing T=(2A)^−1 loglog N, track uniform constants and loss (1+T)e^{CM e^{AT}}/N; M*~sqrt log N, least m mean bounded, H≤C sqrt log N, k=o(N/sqrt log N) | A10–A13 | 450 |
| T1 | 775–786 | Y_d force error, ell=N^-1/3, cutoff q to ell near force expectation, ell exterior variance q/ell and mean bias; E Y_q≤C ell | S1,S2,K1 | 450 |
| T2 | 788–802 | replacement bound Cq(1+A_i+A_i'), second moment A_i, Efron–Stein variance≤C/N from martingale diff/conditional variance; prove | T1,P product | 500 |
| T3 | 804–815 eq:error | transfer centered force and below q singular weighted integral ≤C_T N^1/12 (N^-1/2+q)≤C N^-5/12; integrate and Markov relative ell | A6,A12,T2 | 400 |
| T4 | 817–825 eq:paths,theo:paths | subtract actual and reference equations, Lipschitz E, Gronwall, avg trajectory sup and acceleration integral, cemetery event | T3,S2,F1 | 350 |
| T5 | 827–847 rem:sharp | sharp acceleration error, condition on one annulus partner, opposite cones separated c ell, reverse inequality by double integration, matching probability | T1,T3,T4 | 500 |
| T6 | 849–855 eq:min | b=δq, add loss and flux, optimise M positive log(1/(δ+q)), probability ≤C_T(δ+q)^α | A8,A11 | 200 |
| T7 | 856–886 eq:tag | averaged Y,Y' mean CNb², variance C(b+Nb⁴) by covariances; split J=0/J>0, C-S subtract mean and rare J, b≤N^-1/2 gives error N^-1/6; initial tagged probability CNb³ and symmetry/flux, cemetery | A4,A6,A12 | 650 |
| T8 | 195–201 | convergence in probability of empirical continuous paths, independent reference empirical LLN and mean distance coupling; close encounter corollaries using o(q), o(N^-1/2) | T4,T6,T7 | 500 |
| T9 | 203–210 rem:motion | translate position/velocity with harmonic centre motion or torus straight line; conjugate flow, time-varying product reference, entropy and distance invariance | T4,A13,R2,S2 | 300 |
| T10 | 122–124,264–284 | attraction partition diverges for N≥2 via radial ∫r²exp(βq/r) and local lower bound equilibrium density; qualitative explanation of Maxwell compensation; no fixed-N global assertion | S2,K1,A5,A7 | 300 |
| H1 | 213–269,888–1010 | historical citations not needed; actual imported inequalities HRB/Freedman inspiration, BLM tensorisation, Hoeffding, Efron–Stein, WZ entropy explicitly handled above | P1,P4,A10,T2,R1 | no separate claims |

## 3. Reuse (actual source names, checked by search not elaboration)

Part A STATUS 23 Dec: all standard-axiom audits passed. INVENTORY and MATHLIB_COVERAGE consulted in D1; frozen. Reuse generic facts only:
- Setting/PhaseSpace (Pos, Phase, Config), Setting/Densities (initialLaw, productLaw_eq_pi), Infra/Flow/GlobalSolution (IsSolOn, exists_local_solution, exists_global_solution), Infra/Flow/Liouville (hamFlow_measurePreserving, splitCLM), Infra/Flow/Density (map_withDensity_of_measurePreserving, initialLaw_eq_withDensity), Infra/VP/Characteristics (dist_le_of_solutions_Icc, radialRetraction). Actual uncut maximal flow on torus or trap requires open-domain extension and exhaustion, not IsParticleFlow with Lipschitz cutoff.
- Infra/Potential/LocalIntegrability (integrableOn_rpow_norm_ball, integral_rpow_norm_ball, norm_coulombKernel_eq) and Derivative/Hessian, Fourier-regularisation patterns; no direct torus periodic Green construction in A. Part C VPFPChaos/Setting and blueprint LIMIT contains periodic lift/cell estimates; cannot use Part C as dependency or assume existence of periodic Green. Copy generic proofs only when checked and with provenance.
- Infra/Probability/Entropy (klDiv_withDensity_eq_integral_log, pi_map_perm), Superadditivity (klDiv_marginal_mul_le), Pinsker (tvDist_le_sqrt_klDiv), FubiniMarkov (measure_exceptional_times_le), Bernstein (bernstein_signed_vector), Infra/Fluct/Hoeffding (hoeffding_sum, hoeffding_sum_abs). The restricted one-sided MGF and Efron-Stein need own proof, not GLZ moment bound; Part C Infra/Entropy/Gibbs.gibbs_le is a proof pattern, not imported.
- Mathlib actual API names from A coverage: product measure, data processing, rnDeriv, withDensity, Jacobian, finite-dimensional Lipschitz flow, GaussianReal, subGaussian mgf, radial integrability. Phase 2 #check exact names and types against pinned source.
- Part C Infra/ODE/{Continuation,LocalExistence,Measurability,RegFlow} patterns for cemetery/maximal lifetime; no probabilistic Brownian premises enter this deterministic system.

## 4. Modules and critical path

Proposed modules: Setting/{Geometry,Interaction,Equilibrium,Maxwell,Law,Statement}; Infra/{GreenTorus,GreenSplit,PositiveForm,LocalFlow,Lifetime,Volume,Product,EntropyTensor,OneSided,Variance}; Partition/{Split,Repulsion}; Stop/{Rows,Definition,Transfer,Maxwell,Marked,Work,Flux,SmoothEnergy,Loss}; Chaos/{CommonEvent,Entropy,Marginals,LongTime}; Paths/{Force,Variance,Transfer,Compare,Sharp,Encounters,Empirical,Motion}; Final/Main. Estimate 23–30k proof lines, range 16–45k. New theory dominated by torus potential and local flow, conditional entropy tensorisation, singular flux and measure transfer.

Critical path K1→K2,K3→P5→R1; S1,S2→F1–F3→A3,A4; P1–P4→A2→A5,A6→A7–A11→A12,A13; T1,T2 and A12→T3,T4,T5,T7. Independent writers: (1) torus/Euclidean Green and splitting/PSD; (2) equilibrium and Maxwellian integrability; (3) local uncut flow and law; (4) one-sided MGF/entropy tensorisation and resampling; (5) stopped algebra/counts/velocity compensation; (6) force variance and trajectory/encounter endgame; (7) final entropy and extensions. Each proof ≤150-line pieces, no new axioms or replacing cited results by hypotheses.

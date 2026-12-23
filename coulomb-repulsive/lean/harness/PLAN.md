# Part D — repulsive Coulomb, Phase 1 plan

Source: `../../Coulomb-repulsive.tex` (relative to this directory). L = TeX source line at main 49f882e35530c59b92b0d1c6b6751d745275f5d4. Part A = frozen `coulomb-cutoff-below-sqrtN/lean/CoulombCutoff`. Part C is consulted for patterns only; do not import it. Lean 4.37.0, Mathlib pin b19a33db3379b26e9dd8e640ee93c4f0548fca0a. Sizes below are estimated *proof* lines, ±50%, not promised completion; split every node into declarations of ≤150 lines. Phase 1 contains no Lean claims marked proved. See AUDIT-TEX for the proof obligations and DECISIONS for proposed interfaces.

## 0. Main architecture

Theorem I:result is a conditional theorem on a given smooth positive probability solution of VP on a neighbourhood of [0,T], **not** a theorem assuming a particle flow. Construct a jointly measurable, volume-preserving a.e. global particle group for each fixed N; restrict to a common invariant conull collision-free set and use its inverse to define the density. The cutoff is only Hölder at zero; Part A's IsCutoffKernel is NOT the right hypothesis. Treat the high-order data example separately.

Proof order: build the law, likelihood identity and product tests; prove exterior work, physical step and reference restart. Separately prove deterministic stress, projected determinant estimates, fast and long crossing estimates. Combine those on a fixed final set within a block, keeping time membership for work. Finally close the stopping argument and entropy. No probabilistic assertion about selected labels follows from conditioning on their selection: all tests are universal on fixed arrays, or proved for each prescribed colouring/list and then unioned. No main theorem or citation becomes an axiom.

Important new mathematical infrastructure: positive matrix-measure action implies determinant-integrability (III:eq:cube); a finite-site convex transport construction and a.e. second differentiability/area argument suffice instead of a general optimal transport library (AUDIT D35). One-dimensional coarea with excursion pairing, measurable parameterised tents and affine-support estimates require extensive new lemmas. These are critical path, not routine wraps of Part A.

## 1. Inventory, dependencies, proof sizes

Each row has an ID; references in dependency column are other rows. Labels refer exactly to frozen TeX. Unnumbered assertions are inventoried as independent obligations. H = >800 lines or novel theory; M = 150–800; L = <150. All estimates of powers are explicit constants/large-N claims; use the arithmetic leaf S3 rather than `≪` in Lean.

### 1.1 Settings, law and probability (L63–356)
| ID | TeX | claim / target | deps | size |
|---|---|---|---|---|
| S1 | 65–83 eq:core, eq:newton | scales, explicit piecewise radial kernel; odd, bounded, continuous, locally Lipschitz on nonzero positions, derivative jump at epsilon; structural radial derivative and potential | A1,A2 | M 500 |
| S2 | 84–98 eq:vp, eq:data | positive probability, VP eq and spatial derivative bounds through order 3 of f, E and score on open padded window; integrability and regularity consequences, field transport | A1,A2,A3 | H 1400 |
| S3 | 254–271 I:par1, I:par2; all exponent substitutions throughout | finite power ledger (p,D,R,tau,s,M,H,W,k etc), log powers absorbed into specified strict margin, small N separately | S1 | M 700 |
| S4 | 122–127 | exact example exp(-sqrt(1+|x|²+|v|²)), normalisation and local smooth solution, uniform higher derivative bounds, exponential tails, bounded log derivatives and nonstationarity | S2,A3 | H 2200 |
| F1 | 206–215 | piecewise linear continuation K_eta; global Lipschitz field, bounded speed/displacement on compact initial boxes, volume via shears | S1,A2 | M 650 |
| F2 | 211–216 | collision-tube measure O_{N,box,time}(eta²) via mesh, finite union, preimage volume, dyadic Borel-Cantelli, forward and backward good sets, agreement up to hit | F1 | H 1100 |
| F3 | 206–218 | common invariant conull open-exhaustion good set for all finite times, jointly Borel flow, group, equivariance, measure preservation, density F_N, initial law/product, RN derivative | F2,S2,A2 | H 1300 |
| F4 | 219–235 | A=-grad_v log f, velocity IBP, odd symmetric centred kernel H°, projections A·K'*rho, mean zero, cutoff bias O(eps²) with reference f and factor (1-q), likelihood derivative plus bounded error | F3,S1,S2,A4 | M 700 |
| F5 | 236–253 | likelihood stop first hit Bp, measurable; transfer fixed time/subfamilies and backward reference law; uniform polynomial-grid failures; Fubini exceptional times and interpolation of velocity cap, derivative | F3,F4,A4 | M 800 |
| P1 | 275–287 | weighted disjoint distinct tuples bound simultaneous all 0≤w≤1, fixed d_*; zero mean handled; arbitrary tuple arities padded or summed | A5 | M 450 |
| P2 | 289–305 | dyadic omission from nonnegative bounded kernel; uniform over all centres; normalised by max(sup, row mass); measurable greedy output, finite levels, ties | A5 | M 650 |
| P3 | 307–316 I:twotime | conditional two-position separation min(y³,r³,y³r³/u³); derivative of velocity-to-position map u(Id+O(u²)), global injectivity, Jacobian & translated density | S2,A2,A5 | H 850 |
| P4 | 318–332 | GLZ moment for normalized unordered symmetric separately centred pairs; explicit row/op/sup/integrability, Markov (q=2ap) | A4,A5 | M 300 |
| P5 | 334–355 I:conditional | polynomial moment majorants without truncating expectation, conditional independent signed/nonnegative sums, smallness exponents, union exp(p log^C N) lists, colour Fubini with polynomial remainder | P4,A5,S3 | M 800 |

### 1.2 Likelihood exterior and short-step geometry (L357–780)
| ID | TeX | claim / target | deps | size |
|---|---|---|---|---|
| A01 | 357–368 I:average | P,B triangular time average under reference flow, symmetric separately centred, moving-window derivative | S1,S2,F4,A6 | M 600 |
| A02 | 370–379 I:visit | visit duration weighted by min(1,r+relative speed), Lipschitz-field relative estimates, projection high speed, slow case | S2,A6 | M 500 |
| A03 | 381–393 I:avgsum | centred shell caps P, tau B ≤Cq/r; row L1 ≤Cq tau r; dyadic sum row², Schur, GLZ P/B tails uniform in N | A01,A02,P4,S3,A6 | H 1300 |
| A04 | 397–410 I:out outermost | outer row² C/tau, sup C/tau², op C by Schur; tail C a p (constant independent a,B) | P4,F4,A4,S3 | M 600 |
| A05 | 412–435 | exterior smooth chain rule on physical paths, gradient g first mark, g centred in second, shell sup q tau/R², rows tau²; D force rows signed/absolute bounds; explicit square-root gap | A01,A02,S1,S2,F5,P4,A5 | H 1300 |
| A06 | 437–449 | weighted pair cost on r≤s² or tau ≤Ny+p²M, shared j=k and small r split; exact signed row cancellation | A05,P1,S3 | M 500 |
| A07 | 450–474 | two colours I,J with distinct i,j,k, bias and variance of partial exterior D, Gram kernel rows incl diagonal, conditional centred sum and factor 8, polynomial cap | A05,P5,S3,A6 | H 1200 |
| A08 | 475–482 I:out | confidence slices l≤Λ+/p<l+1, likelihood transfer with a=3+l, integrate, interpolate fine mesh; C independent B | A03–A07,F5 | M 600 |
| V1 | 484–523 I:wbglobal | projected virial on increasing ≤k labels; smooth sign approximants, positive direct and third terms, error k|w|/U, endpoints/entries, exterior impulse | S1,F3 | H 1300 |
| C1 | 525–542 | grid of closed cubes touched by continuous trajectories, graph components, separation ≥d, shortened final step; measurability localized to bounded paths | F3,F5 | M 800 |
| C2 | 543–550 I:main | size bound all large components, signed large-component work and approximation; deferred assembly L781–1037 | C5,C12,L8,F5 | M 400 |
| C3 | 552–578 I:step,I:lin,I:work | define scaled path errors, impulses, backward orientation; common union S of small components, O_L(p) omitted, speed cap and encounter property, square+linear and work error | C4–C12 | M 400 |
| C4 | 582–606 I:ext | partial prescribed exterior force rows: max pD log^C, square sum ND² log^C, absolute rows O(1) or stated logs; near exceptional separated targets and packing | S1,S2,P4,P5,F5 | H 1100 |
| C5 | 608–639 I:small | connected cube shape count, anchored joint count/speed exp moment; integrate path-length bound, C2 L threshold independent confidence; small component virial/impulse, speed omission | C1,C4,V1,F5,P1 | H 1700 |
| C6 | 641–657 | retained D-ball packing in both arrays, inverse cubic row toward arbitrary omitted sources summed by packing, row integrals and omit whole comps; exterior difference O_L(D²) | C5,P2,F5 | M 800 |
| C7 | 659–674 | reference pair minima r_e, speed u_e, b_e; dyadic bins, conditional encounter probability Dr²u⁴; shared endpoint and disjoint with additional proximity D³ | C5,A02,P3 | M 750 |
| C8 | 675–698 I:prices | impulse, sums b²/u and D b_e b_f/r_e; moment by bins, witnesses and omissions; derived b² and D³ b/r, remove r_e r_f u_f≤L^10 qD | C7,P1,S3 | H 1100 |
| C9 | 700–725 I:self | bootstrap normalized relative error at first 1/2; weighted self double integral, others' impulses and exterior difference; excluded by retained prices | C6,C8,A02 | H 1200 |
| C10 | 727–745 I:intdiff | force secant outside core and weighted inside derivative singularity |bar R|^-sigma; shell residence for y<eps, r_e/u_e; sum force error and radial cutoffs | C8,C9,S1,A02 | M 800 |
| C11 | 747–761 | square error ND⁴+∑b², total errors including omitted; delete components near omitted reference paths both directions, no iteration by separation | C4,C5,C8,C10 | H 950 |
| C12 | 763–779 I:lin,I:work | exterior secant sum D²∑d_i, time integration, near/exterior score and projection differences, Cauchy-Schwarz, endpoint errors | C6,C10,C11,A01 | H 1000 |

### 1.3 Restart of characteristics and summation (L781–1066)
| ID | TeX | claim / target | deps | size |
|---|---|---|---|---|
| L1 | 784–828 I:end | endpoint lists from arrays, primitive sums small, deletion cost o(pD), B on arbitrary almost-full lists; conditional on I:end integrate/telescope, omitted terms and components cost | C3,A03,P2,V1,F5 | H 1150 |
| L2 | 832–853 | smooth dyadic decomposition to N^-5, omitted ball; two lag intervals, a_r,U_r,ell,m, symmetric visit majorant I_{ij}≤C and row mean≤Cm/N | A02,S1,S2,P3,S3 | M 700 |
| L3 | 855–890 I:der | scaled derivative n=0,1,2 on smooth sides; first variation a.e., projections via density; annulus T(w), Taylor M(w), transported segment and kink remainder | L2,S2,A6 | H 1700 |
| L4 | 894–922 I:coeff | both endpoint arrays, clip impulse into R^7 with nonnegative flag; partial sources, max ell+pD² and square ≤D | C4,C8,C11 | M 700 |
| L5 | 923–937 I:gram | G=(scaled first gradient,0) centered, row, Gram and omission on both arrays incl diagonal; finite list intersections | L3,P2 | M 550 |
| L6 | 939–975 I:cap | fixed j absolute bound for partial coefficients; remove diagonal k=j, two-time past/future weighted integral and disjoint tuple sum | L4,L5,P3,P1,S3 | H 1000 |
| L7 | 977–1007 I:linear | conditional X,Y independent for fixed colours and prescribed list, variance and mean small, P5; complement argument for positive term; average with rare bad colours | L4–L6,P5 | H 1150 |
| L8 | 1009–1037 I:end | e vs A_i, forward/back comparison in scaled norm, flagged impulse, small/large increment cases using both arrays, sum shell pieces | L3,L4,L5,L7,C12 | H 1000 |
| E1 | 1039–1066 I:close | mesh to stopping time, Gronwall excludes hit, entropy expectation finite on complement; exchangeability/block superadditivity, Pinsker half TV | A08,C2,B9,F4,F5,A4 | M 800 |

### 1.4 Block selection and impulse (L1068–1422)
| ID | TeX | claim / target | deps | size |
|---|---|---|---|---|
| B1 | 1071–1151 II:eq:absolute,signed,test,occupation,units | deterministic blocks H, k,W,b; growing B and final U, exterior impulse; bump profiles and scaling; score material identity; deterministic target work, uniform in centres and jumps | S3,S2,V1 | H 1000 |
| B2 | 1153–1164 II:thm:block,II:eq:sum | conditional block theorem (proved hypotheses supplied later) | B3–B9 | L 150 |
| B3 | 1174–1206 | initial phase graph large components via spanning forests with r roots, leaf integrations and binomial factors; free-position omissions via disjoint batches on finite grid, velocity/position cap | S2,P1,F5 | H 1100 |
| B4 | 1208–1237 II:eq:regular,occupation | deterministic group entries by thresholds, ties, initial omissions, speed and free-position displacement; occupation logarithm and far force using balls | B3,S3,F3 | H 1100 |
| B5 | 1238–1280 II:eq:regularcross,ext | regular cross-group relative speed projection, encounter grid count for each dyadic speed, impulse/work sum, velocity entry costs ≥H, E_B+E_U≤kH+Y | B4,V1,S3 | H 1200 |
| B6 | 1282–1315 | continue paths linearly after entry; G0 radial log C1 incl origin, cutoff G, J(v), differentiate correction; transport dominates Q, exterior and annulus errors | B4,B5 | H 1000 |
| B7 | 1317–1351 II:eq:Y | pair internal force contributions to derivative, monotone identity part, cutoff and rank-one error, absorption kλL; Y≤o(kH) using absolute work, stop exclusion | B6,S3,B1 | H 1200 |
| B8 | 1355–1388 | bump centres built from actual triggering groups, plateau and zero contributions at entry incl simultaneous order, integrate free derivative and count entries; no overshoot of k, sum bounds and apply likelihood transfer | B7,B1,B4,B5,F5 | H 1000 |
| B9 | 1390–1422 II:eq:sum | compare signed work on large cubes and growing set, small component, mixed and regular group errors, sum blocks/steps; prove conditional B2 | B8,C2,V1,B5 | H 900 |

### 1.5 Deterministic stress (L1424–1871)
| ID | TeX | claim / target | deps | size |
|---|---|---|---|---|
| D1 | 1427–1470 III:eq:data,action | nondimensional dynamics fixed A, kinetic and chord stress, finite test families indexed by frame, dyadic speed choices, positive action sup J | S1,B1 | H 1000 |
| D2 | 1472–1501 III:eq:Y | measurable excursions, deep, endpoint speed, sign-of-r' coarea, bound variation of Y as horizon increases and continuity; integrals B,W,T and Z | D1,V2 | H 1500 |
| D3 | 1503–1510 III:thm:goal,III:eq:input | D3a: J≤C0 Z unconditional; D3b: conditional first-contact result with input on prefixes (same final A) | D3a: D4–D6; D3b: D3a,D10–D12 and supplied prefix input | M 450 |
| D4 | 1514–1548 III:eq:acc,U | weighted acceleration, velocity time scaling, chord Jensen gap and derivative/IBP, kinetic chord term controlled by action and B,W | D1 | H 1000 |
| D5 | 1550–1592 III:eq:C | smooth radial primitive c, radial cancellation for matrix-valued velocity weights, positivity Cauchy-Schwarz, endpoints and external terms | D4,D1 | H 1300 |
| D6 | 1594–1622 | transition coarea, unpaired crossings, shallow excursion, deep fast endpoint discard, freeze n and weights to Y_0,Y_1; absorb action | D2,D4,D5,V2 | H 1300 |
| D7 | 1624–1633 III:eq:slack | chord slack bound for any supporting plane, variation of nonnegative convex function | convex basics | L 150 |
| D8 | 1645–1666 | projected positive space-time stress density by spatial convolution, determinant-integrability from bounded action; **new convex transport / Alexandrov** (X1–X4) | D1,X1–X4 | H 3000 (excluding X nodes) |
| D9 | 1668–1690 III:eq:cube | disjoint cube contributions add on projection overlaps, determinant superadditivity; Schur complement mean identity and empty-cube handling | D8,X5 | H 900 |
| D10 | 1692–1709 III:eq:fast | line determinant, grid translation probability, bin and speed shell, dyadic radius summation; W bound | D9,X5,S3 | M 750 |
| D11 | 1711–1734 III:eq:mix | line pressure count triple incl repeats, slow F and mu row L² via shells; fast mu, mixed split, tiny-r tail using polynomial bounds; B bound | D9,D10 | H 1000 |
| D12 | 1736–1751 III:eq:plane | plane determinant expansion mixed minors, eigenbasis Cauchy-Schwarz and grid; T bound | D9,X5 | M 750 |
| D13 | 1637–1643,1753–1757 III:eq:CIgoals | all three inequalities and closing continuation J≤2C0k | D3,D10,D11,D12 | M 350 |
| D14 | 1761–1817 III:cor:growing,score,scalar | P_B bound using mix + fast + dyadic and work on growing pairs; scalar correction spatial/material derivatives, coarea, endpoint membership | D2,D5,D6,D13 | H 1200 |
| D15 | 1819–1871 III:cor:bumps | separated transported bump packing, positive beta majorant, correction jumps at removals, r>T and r≤T, Q_+ bound, absorption λk | D14,D2 | H 1000 |
| D16 | 2534–2554 | combine fast and long input, full-system negative budget from B occupation, take δ'=δ/4, scale back and prove B1 targets | D13,D14,D15,F8,G13,B1 | M 500 |

### 1.6 Convex and coarea infrastructure (independent tasks)
| ID | TeX | claim / target | deps | size |
|---|---|---|---|---|
| V2 | 1472–1489,1594–1619,1849–1853 | general C1 scalar coarea via monotone components, null critical values; measurable level/excursion enumeration incl endpoint and prefix; weighted sums, removal null levels | calculus | H 2200 |
| X1 | 1653–1666,2491–2496 | finite-site convex dual: minimise over weights on B1, unique winning cell a.e., derivative gives exact masses, construct convex Lipschitz conjugate and prescribed subgradient volumes | finite-dimensional compact convex | H 1300 |
| X2 | 1653–1666 | approximate bounded compactly supported density by finite-site atoms, equi-Lipschitz normalised potentials, compactness, graph limit of subgradients on closed balls; lower bound on their volumes | X1 | H 1100 |
| X3 | 1661–1663 | Alexandrov a.e. quadratic expansion and first-order subgradient approximation; plan via proximal map and Rademacher + area formula, determinant upper bound for local subgradient volume | X2, analysis infra | H 4000 |
| X4 | 1663–1666 | admissible mollification Hessian convergence at good points, positive matrix AM–GM, Fatou, monotone f, finite tests and ∫det bound | X2,X3 | H 1200 |
| X5 | 1680–1689,1736–1748,2329,2472–2487 | PSD matrix determinant superadditivity via trace inf, Schur complement, mixed minors and cross-product projection opnorm identity, determinant widths, random cube translation | linear algebra | H 1800 |

### 1.7 Fast excursions (L1873–2094)
| ID | TeX | claim / target | deps | size |
|---|---|---|---|---|
| F6 | 1876–1924 lem:metric | trim frames, ball B; support conjugate a(ξ), squared gaps sqrt(κ+Dξ), logarithmic softmax test, covariance via differentiate integral, homothetic sublevel volume and variance width, AC chain estimate | D1,X5 | H 1800 |
| F7 | 1926–1938 eq:marked | path and chord square-root metric increments, weighted sum from admissible tests, diagonal c_ii=ell, logarithmic test cost | F6,D1 | M 650 |
| F8a | 1947–1995 IV:fast,IV:ranks | fast duration condition, simultaneous rank bound n-th ≤C/sqrt(ell n), exterior-discard count, oscillation and speed comparable 1/d | D2,D1,D10 | H 1000 |
| F8b | 1997–2037 | impact parameter B_e and endpoint sine, orientation derivative, tiny radius discard, high-speed force and triple weights q_ij, radial shell bound | F8a,D13 | H 1100 |
| F8c | 2039–2064 | weighted triple tensor estimate via row/col ranks and variance identity; project plane estimate, translation/bin coverage and radius sum | F8b,D12,X5 | M 800 |
| F8d | 2066–2089 IV:lem:fast | support at closest approach, square-root gap path integration, slack, frame weights under velocity variation, κ error; conclude uniform level fast tail | F6,F7,F8a–c,D7 | H 1000 |
| F8 | 1958–1965 | headline fast lemma with T≤N^5/12 and sigma≤1/2 | F8a–d | L 100 |

### 1.8 Long excursions (L2096–2556)
| ID | TeX | claim / target | deps | size |
|---|---|---|---|---|
| G1 | 2098–2138 V:ht,long,negative | full force normalized, tent maximal height continuous 1-Lipschitz, lower/upper bounds, not-long implies fast, negative budget | D1,D2 | H 1000 |
| G2 | 2140–2151 V:affineprices | headline long-excursion bound under full repulsive dynamics and V:negative | G3–G12 | L 100 |
| G3 | 2161–2180 | observation finite measure ν mass in [8κ0,1], incidence bound by common segment in cell per anchor/scale | G1 | M 700 |
| G4 | 2182–2215 | exclude boundary cells, exterior impulses, fast observers, and endpoint velocity variations; costs O_L(ell J²), bounded cell overlap | G3,D10,D11,D2 | H 1000 |
| G5 | 2220–2305 V:lower | lower mass bound away from tiny chords: relative acceleration in ball, affine Green bound for leaving label, core radial Hessian lower bound counting nearer neighbours, solve -g''=a M_all g by Green-Neumann, change variable and convex traversal by derivative, dyadic sum | G1,G3,G4,S1 | H 2000 |
| G6 | 2307–2331 | normalize restricted observations, ends mass small, deterministic finite centre chain, adjacent height comparisons, random direction triangle via rank-one projections | G5,G3,X5 | M 750 |
| G7 | 2333–2352 | grouping cells and phase cubes, companion relative position/speed bound via one-sided residence and tent accel, bounded overlap/multiplicity | G1,G6 | H 900 |
| G8 | 2354–2399 V:nG | union extreme tent bases incl predecessors, weighted position/speed compare up to exit, M comparability, ell U² n_G≤Cη, interior velocities, exterior exclusion | G4,G7 | H 1400 |
| G9 | 2401–2434 V:observer,sumA | common observation law dominated by c_jl, frame weight comparable, incidence and κ contribution to action sum | G8,F7,G5 | M 800 |
| G10 | 2435–2450 V:gaps | common supporting plane at barycentre, square-root gap comparison from trajectories and chord; supremum of gaps over subgradients and all incident laws | G9,F6,D7 | H 900 |
| G11 | 2454–2505 V:widths,point,ang | three widths, determinant with time row, average directions, allocate convex subgradient volume via X1; sum scales/planes | G10,X1,X5 | H 1000 |
| G12 | 2507–2530 | gradient term at entry/exit and link, same slope/direction changes, four gaps, frame weights, sum incidences ell U n_G A_G; add discarded excursions | G10,G11,G4 | H 900 |
| G13 | 2532–2556 | every prefix fixed A, full negative budget via occupation, union fast and long estimates and conclude θ/δ' input | G2,F8,B1 | M 350 |

### 1.9 Headline and non-essential assertions
| ID | TeX | claim / target | deps | size |
|---|---|---|---|---|
| T1 | 99–120 I:result | likelihood sup exponential, entropy per particle and uniform TV for all 1≤m≤N; uniform constants, N=1 and finite small N via deterministic derivative/entropy | F3,E1,D16 | M 500 |
| T2 | 129–138 remark | m=o(N^{5/6+δ/8}); extended range sigma*<δ/2 via margin, linear-core example x''=2x long residence; explicit constants possibly blow as sigma*→0 | T1,S3,F8,G5 | M 350 |
| T3 | 142–161 | historical discussion only, not claims required by proof; citations influences no imports | none | no Lean |
| T4 | 165–201 | intuition scales s²/D, k-work signed and relation to pW², pH, constant notation; all used inequalities assigned S3/B1 | S3 | L 100 |

## 2. Reuse table (source-verified, not compiled this cycle)

Part A harness STATUS 23 Dec says full rev4/rev3 audit standard axioms, no placeholders. INVENTORY indexes the two revisions; MATHLIB_COVERAGE identifies APIs. We searched actual source names below; no unverified Mathlib names are given as instructions. Reuse **generic** lemmas, never a theorem with a stronger cutoff, parameter range, or datum. Phase 2 must #check exact types and identify import paths; current phase only looks at sources.

| Tag | Part A or C files and declarations | application / mismatch |
|---|---|---|
| A1 | Setting/PhaseSpace: Pos, Phase, Config; Setting/ParticleSystem: particleForce, particleField; Setting/VlasovPoisson: spatialDensity, selfField | equal physical definitions; IsParticleFlow assumes everywhere flow, not valid for singular derivative, define own restricted version |
| A2 | Infra/Flow/GlobalSolution: IsSolOn, exists_global_solution, exists_local_solution; Liouville: hamFlow_measurePreserving, splitCLM, measurePreserving_of_tendsto; Density: initialLaw_eq_withDensity, map_withDensity_of_measurePreserving; VP/Characteristics: dist_le_of_solutions_Icc, exists_vlasovCharacteristic; Transport: vpSolution_comp_characteristic, measurePreserving_characteristic, map_characteristic_eq | use generic Hamiltonian result for linear-core approximants (not IsCutoffKernel on true force); characteristic field clamped on padded window, prove local transport rather than importing global VP solution assumption |
| A3 | Setting/DatumExample: exists_isShortDatum, integrable_exp_neg_pot, norm_iteratedFDeriv_pot_le; Infra/VP/LocalExistence: vp_local_existence; Bounds: vpSolution_contDiff_two, characteristic_contDiff_two, norm_logGrad_le, norm_selfField_C2_le; NonVacuity: exists_vpSolution_of_isShortDatum | C² and alternative example only, insufficient as-is for exact fourth log gradient derivative and third field derivative; extend local iteration proof, do not assume stronger datum |
| A4 | Infra/Potential/LocalIntegrability: integral_rpow_norm_ball, norm_coulombKernel_eq; Schur: eLpNorm_integral_operator_le_of_schur; CutoffError: norm_kernelConv_sub_cutoffConv_le proof pattern but IsCutoffKernel fails; Infra/Probability/Entropy: klDiv_withDensity_eq_integral_log, pi_map_perm, particleField_comp_perm; Superadditivity: klDiv_marginal_mul_le; Pinsker: tvDist_le_sqrt_klDiv; FubiniMarkov: measure_exceptional_times_le | radial integral + cutoff moment cancellation, measure and likelihood proofs; use exact finite klDiv rather than toReal of infinity |
| A5 | Infra/Probability/Bernstein: bernstein_sum_le_param, bernstein_signed, bernstein_signed_vector; BernsteinRow: bernstein_row_conditional; GLZ: glz_decoupled_moment; Undecouple: glz_undecoupled_moment, pair_sum_colouring; Short/S3Product/Disjoint: disjoint_tuples_bound (measurable weights individually; use universal disjoint witness event for simultaneous weights); Long/S2Law/OmitGeneric: omit_failure_prob_le_gen; Short/S3Product/OmitGreedy: measurable_omitGreedy; Short/S4Average/TwoTime: twoTime_single_le, twoTime_pair_le | adapt to p=N^(1/6−δ/8), not Part A scale hypotheses. Conditional product tests on frozen lists and colours. For reusable GLZ true kernel bounded, all integrability conditions checked |
| A6 | Short/S4Average/Visits: visit_core, visit_duration, visit_projection; Rows: visit_generic, visitTime_L1; Caps: psi_visit_le; Long/S4Pair/RowgAux: rowg_core, rowg_generic, rowg_visit_L1 (last scale-specific); PairTotalAux: glz_tail_exp, pairtotal_glz_of_bounds, pairtotal_weighted_centred; CapAux: pathAt_sub_le_gen, capsDiff_gen; CapCentreAux: capAux_projSecond_lip, capAux_intervalIntegrable_Ukernel | useful patterns for shell, time average and centring, but near-core derivative now singular; adapt with explicit weighted estimates. No copying scale-specific interfaces unchanged. |
| C | VPFPChaos/Infra/ODE/{LocalExistence,Continuation,Measurability,Uniqueness,RegFlow}; Infra/Entropy/{Density,Gibbs,DonskerVaradhan,LowerSemicontinuity}; Infra/Matching/{Partition,PartitionMean} | source patterns for open lifetime, measurable density, exponential moment. Not a dependency under common rules; only copy needed generic proofs into D if A lacks them, with provenance. |

## 3. Packages and writer groups

`RepulsiveChaos/Setting/{Basic,Kernel,Data,Scales,Law,Statement}`; `Infra/{LocalFlow,CollisionNull,Measure,Product,Coarea,ConvexTransport,Matrix,ConvexMetric}` (each split further); `Likelihood/{Identity,Stop,Outer}`; `Step/{CubeGraph,Count,Exterior,Encounter,Relative,Comparison}`; `Restart/{Shells,Taylor,Rows,Conditional,Assembly}`; `Blocks/{Selection,Impulse,Entry,Work}`; `Stress/{Action,Correction,Projection,Continuation,Scalar,Bumps}`; `Fast/{Ranks,Impact,MetricUse}`; `Long/{Tent,Exclusion,Radial,Observers,Grouping,Gaps,Widths,Gradient}`; `Final/{Rescale,Main,NonVacuity}`. Statements in each own module, no elaborate definitions with proof gaps disguised as assumptions.

Critical path: S2/F1–F5 → product tests → C5–C12 → L3–L8 → C2; X1–X4 → D8–D13 → F8/G2 → D16 → B7–B9 → E1/T1. V2 and F6 are shared deterministic dependencies. Do not let the dependency network cycle: D3 first proves J≤C0 Z, then D10–D12 from any finite J, then fast/long estimates use those inequalities *before* D13 continuation; D16 supplies D3's conditional input. B2 assumes two deterministic intermediate estimates only as a lemma and D16 proves them; T1 has none of these assumptions.

Independent groups for writers following D2 approval:
1. Particle flow/density and reference data (S1,S2,F1–F5,S4), reuse A.
2. Product tests/scales and likelihood exterior (S3,P1–P5,A01–A08).
3. Spatial components and physical comparison (V1,C1–C12).
4. Restart Taylor/conditional sums (L1–L8), interfaces L2,L3 independent of step proofs.
5. Convex transport determinant / matrix / coarea (X1–X5,V2,F6). Prioritise X3 and technical audit; this is new central theory.
6. Stress corrections and line/plane estimates (D1–D15); coordinate with 5 at D8.
7. Fast excursions (F7,F8a–d) and long radial/cell selection (G1–G8), independently once D1,D2 declared.
8. Long affine width/gradient (G9–G13) and block selection/impulse (B1–B9) are separable; final endgame E1,T1,T2 after interfaces verified.

Expected 80–105k proof lines (range 55–145k), primarily new deterministic geometric analysis; not a guarantee. In Phase 2 split statement files and detailed blueprint per group, include per-lemma source anchors and verified name/type list, compile all statement modules against pinned toolchain. This document gives the full dependency map, not an approval to write code.

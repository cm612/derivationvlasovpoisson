# Gate D2b Stress — D1–D16 (dimensionless)

Read BLOCKING-D2b.md first for the complete D36 argument (finite family action, coarea, cancellation, continuity); D22,D25,D32 are cross-gate obligations, already expanded before code. This file supplies the remaining proof detail. All declarations OPEN; writer splits proof roadmap into ≤150-line lemmas. Constants fixed from D, Δ, σ_*, B (exterior bound), then confidence/input constants, before N,k,T,λ,paths,fixed list or tests. StressParams stores them, fixedStressParams makes order explicit. n=0 and n=1 can occur: pair sums zero, J=k plus kinetic action; k≥1. No arbitrary global bound on absolute positions. Actual v integral equation plus bounded continuous internal force and integrable exterior gives AC; x' within and continuity ensure x C¹ on interval. Extend functions to compact-window endpoints when using global derivatives; no endpoint modification affects integrals. Pair labels fixed final set, not membership at each prefix.

## D1/D2/D4–D7 (~2500 lines)
The full proof in BLOCKING-D2b §D36 includes all chord Jensen integration-by-parts, correction primitive/transition terms and extended action finiteness. For D4, write V'_i=H^-2 dimAccel(τ/H). Sum μ(r_ij)(|V'_i|+|V'_j|) over ordered endpoints; dτ=H dt and ∑_l F_il internal plus f_i bound, so ≤H^-1(B+kE). Differentiate chord Jensen z twice by product rule on AC velocities, first derivative bounded using gradient≤1 and |W|≤11, second derivative integrable because Hessian bounded and ext integrable. At times where v derivatives exist (a.e., from integral ODE), field actual acceleration; derivative of weight χ controlled by Cχ times velocity derivative. Derivatives of μ as in D36: smoothSwitch fixed in [0,1], derivatives bounded on compact transition, μ=1 for r≤1, 1/r for r≥2, hence all bounds. χ and ψ from exact definitions; uniform lattice sum ∑_b (1+|V−b|)^jχ≤C_j by counting cubes. All integrations over compact τ intervals, finite frame families. Primitive r>0 derivative agrees at r=1; at small r≤1/2 c=−ell r^(2−σ)/(2−σ), at r≥1/2 bound with fixed C. correction_primitive_facts uses |c|≤12 S_H via |c|/S_H≤c0·2^(2−σ)+1/(2−σ)≤9 on [1/2,1], so stated bound 12 is safe. TransitionIntegral uses actual θ' r' from radius differentiability. To avoid sign issues integrate the derivative of total correction and move the transition to RHS absolute; inequalities pair_correction_bound and transition_correction_bound then yield stress_action_bound by absorption. D7: supporting gap ω≥0, convex on line chord. Its derivative along u is (z1−z0)·(grad φ−ξ); convex scalar derivative monotone; integral absolute derivative equals total variation (decreasing to min then increasing), ≤ω(0)+ω(1). No bound on location needed.

## D8 projected stress (~450 lines, X4 already statement-checked)
Spatial kernel spatialBump on Space d (d=1,2) =1 in ball4R, zero outside5R, smooth and ≥0. Normalization via Haar dilation: integral finite positive and comparable R^d, giving lower cR^-d on 4R. Product time/space volume = Space(d+1) Haar via Euclidean orthonormal basis. For fixed τ, z=(τ,y), projectedStress is exactly kinetic rank-one matrices times χ spatial kernel and pressure rank-one matrices times ψ S_H∫χ_u kernel at chord. All nonnegative PSD, entries measurable by parametric integration, absolute integrable: ∫ kernel dy=1, time bounded, paths on finite compact interval, χ≤1, h and p bounded per frame (p≤1), S_H≤ell, finite sums. For smooth admissible φ, Fubini, translate its spatial input by kernel shift; Hessians translate, admissibility unchanged. Then ∫ M:Q equals weighted average of translated action for φ under kernel mass one, at most frameActionSup. Each frameActionSup ≤ J finite by D3a; sum over arbitrary finite bins ≤ J because approximate each independent supremum within ε/m, test family and take ε↓0. Thus countable sum ≤J. Apply X4 determinant_integrability(d), with B=frame sup real and matrix entry integrability/PSD, to get ∫det(M)^(1/d)≤C B^(1+1/d). All conversions toReal after J finite.

## D9 cube pressure (~650 lines)
Cube index floor((x-offset)/R). At each τ partition labels in cubes, within b bin select |V_i−b|≤5 (closed). The bins are finite at a fixed τ because n finite and bounded velocity on compact. For labels same cube, chord project lies within 4R of every point on projected ball radius R about shifted cube centre (diameter≤√3R). |W|≤10 so ψ=1; χ_i,χ_u bounded below by e^-√26. Thus M≥PSD cR^-d D_Q on that projected ball. If balls overlap their matrix contributions still add: within each bin distinct physical cubes use disjoint label sets and disjoint pairs; retain only cube-internal pressure; other addends PSD. X5 determinant_superadditive and monotonicity (PSD difference) give det(M)^(1/d)≥ c R^-(d+1) Σ_Q det(D_Q)^(1/d) 1_ball. Integrate y ball volume ≍R^d gives R^-1 times sum. Integrate τ and sum countable bins via Tonelli, D8 bound Σ_b B_b^(1+1/d)≤(Σ_b B_b)^(1+1/d)≤J^(1+1/d). Determinant identity: time-time entry m>0, subtract mean projected scaled velocity from spatial coordinates using block triangular transformation det1, cross terms vanish, lower block Σ_i(P(V_i−mean))⊗²+P S_Q P^T = P(A_Q/m+S_Q)P^T by pair variance identity (expand finite sums). If m=0 all matrices zero. cube_matrix_identity with explicit nonempty case.

## D10–D12 line, mixed and plane estimates (~1500 lines)
Average cube pressure over uniform offsets in [0,R)^3, use grid_translation_mass (X5): three points within u of anchor have diameter≤2u, choose R=8u; probability ≥1/4. For velocity bin choose integer nearest to anchor (round each coordinate), difference≤√3/2; all retained neighbors with relative scaled speed≤1 or2 hence within5. No random bin selection needed: sum over all bins dominates chosen bin. Sum determinants over three coordinate lines gives tr(A_Q+mS_Q). Kinetic on r≤u, |w|≤1 with H=1 yields ∫|w|² ≤ C u J². On shell H/2<|w|≤H, after time change H|W|²≥|w|/2, same bound. For unweighted fast count on radius u≥1 divide by H/2, sum dyadic H≥2 geometric Σ1/H then radius u=1,2,4,... with μ²≤C/u²; get ∫Σ_fast μ²≤C J². Sum weighted slow/fast by F≤C λ μ², radius dyadic, O(L) speed shells from poly cap, prove W≤CLλ J².
Pressure part: count ordered anchor i, shell slow neighbor j (u/2<r≤u), second slow neighbor l with r≤u (j=l allowed). Same cube/bin event ≥1/4. Each shell edge stress S≈uF(u); m S trace counts arbitrary companion in cube, so F(u)∫Σ a_i(u)b_i(u)≤C J² (dyadic or any u, shell comparability fixed σ). In Hilbert L² counting-label×time norm, a≤b ⇒ ‖a(u)‖≤C J/√F(u). Slow force rows sum over dyadic shells, Minkowski finite partial sums then nonnegative monotone/Fatou, ≤C J∑√F(u)≤C√λ J (geometric small radii exponent (1−σ)/2>0 and far exponent -1). Slow μ row for r>1 ≤C J∑_{1<u≤2N^D} μ(u)/√F(u)≤CLJ/√λ. Fast μ row norm ≤√k (∫Σ_fast μ²)^1/2≤C√k J. Products with slow F rows via C-S cost CL J² because kλ≤1. Fast forces times whole μ row cost C kλ J² using F≲λμ² and row≤k. Remaining both slow, μ-edge at r≤1. Group each pair of neighbors by dyadic larger radius u. If u≤1, F on shorter edge ≤CF(u) by core monotonicity; if u>1 larger edge must be force edge (μ-edge≤1). Bound sum by C F(u) a_i(u)b_i(u) allowing factor2 depending which longer. Number shells above N^{-C_*} O(L); tiny both distances≤N^-C* cost ≤C λ k³ T N^-C*(1−σ)≤C since choose C*(1−σ)>4D+1, λ≤1. Thus B≤CLJ².
For coordinate planes, expand det(P(A/m+S)Pᵀ) × m; mixed part equals sum mixed two-dimensional minors traceA traceS−traceAS, both pure parts nonnegative. Sum square roots dominates square root of sum. Plane cube bound. In eigenbasis of A, transverse_tensor_bound (X5) applied to velocities W_ij and n_ij with weights rF_H: ∑√S_H |W×n|≤√6 sqrt(mixed trace). For shell radius u and slow |w|≤1, H=1, translated grid yields ∫∑_shell √S |w_perp| ≤C u J^{3/2}. Replacing sqrt by F coefficient gives cost C u F(u)/√S(u) J^{3/2}=C√S(u) J^{3/2}. Sum geometric at small/large u (S~λ u^(2−σ), λ/u) ⇒ T≤C√λ J^{3/2}. Continuation D13: Z continuous D2, first contact Z=2k, D3a J≤C0 Z, D10–D12 + prefixInput on contact give k≤C [L+N^{δ'}] (√(kλ)+kλ)k. kλ≤N^-Δ, δ'<Δ/2 so impossible eventually. This also proves finite J bound on all prefixes, not just upon assuming input.

## D14 growing work (~600 lines)
Monotone finite membership m(t) each label enters at most once, each pair membership interval suffix (open/closed endpoints immaterial to integral). Absolute impulse: slow shell integrate pair count ≤C J²/F(u) from mix (b_i≥1 when a_i>0), squared speeds from D10 ∫Σ≤C u J²; C-S with F(u) => C√(uF(u)) J². Sum dyadics gives C√λ J². Fast cost W≤CL λJ²≤C√λ J² since λ≤N^-Δ. D13 yields √λ k².
Signed integral: velocity gradient difference along phase chord, spatial contribution ≤C S/(1+T) because D_xD_v g bound, total ≤Cλ k². Velocity integral F∫D_v²g[n,w] du. On ψ=0 exterior speed part cost W. On pair membership interval add derivative of c(r)ψ(w)∫D_v²g(t,x_u,v_u)[n,n]du. c' radial term cancels; transverse and n-variation terms cost T+W. Velocity derivative D_v³g, ψ' terms cost λ(B+kE) by D4. Free derivative of Hessian at chord t,x_u,v_u: x'_u=v_u so (∂t+v_u·∇x)D_v²g bound C/(1+T); weight c≤Cλ μ, sum over pairs and time ≤Cλk². Each pair membership endpoint once costs Cλk²; transition coarea as D6 with at most two unmatched crossings for membership suffix. Shallow arcs use same derivative costs; deep endpoint speed>1 paid W; remaining freeze n, projector difference cost CY0 (subset of original excursions on full A). Thus total ≤C(λk²+W+T+λB+Y)≤C(L+N^{δ'})(√λ k^{3/2}+λk²). No bound on g or velGrad g necessary because only differences and Hessian used.

## D15 removals (~600 lines)
For b centre separation≥1, free coordinates z=((x-tv)/T,v) in Euclidean six metric. T≥k≥1. Majorant β(z)=e^-√(1+|z|²), all derivatives through3 bounded by Cβ. On support of bump (norm≤20), its derivatives ≤Cβ (since β≥positive constant there; derivatives vanish outside by smoothness); separation yields Σβ(z−zα)≤C by packing balls radius1/3 and counting unit annuli in 6d (polynomial growth times exponential). Free derivative of free coordinate zero along ∂t+v·∇x; partial velocity derivative contains t/T bounded≤1; mixed space derivative adds 1/T, free derivative of Hessian derivative factors t/T adds 1/T. Thus both g and g_+ satisfy score estimates piecewise between removals, with constant C depending only bump bound, no number of centres.
Repeat D14 on pair membership intervals with piecewise smooth tests; at each removal extra jump ≤Cλ μ(r)ψ(w)∫ β(z_u−centre)du, since derivative terms on transition arcs also carry ψ, μ comparable1 on those levels. Each removal intersects at most one excursion per pair per level; levels equal r(removal) finite null. For r>T, μ≤C/T and at most k² pairs per removal×k removals => Cλ k³/T≤Cλk². For r≤T and ψ nonzero |w|≤11, differences in scaled spatial free coordinate ≤r/T+(t/T)|w|≤12 and velocities ≤11, so Euclidean distance≤√265<17; logβ is Lip1, thus β on chord comparable to β at either endpoint. Count ≤k partners: total jumps cost Cλ k Q_+ where Q_+ sum removed majorant values among present labels in ordered events. All removal/entry ties may be ordered arbitrarily as time integrals unaffected by finite instants. Integrate sum_i∈B g_+(t,Z_i) with jump decomposition: Q_+ equals initial + entries + integral derivative −final; nonnegative final, each entry costs bounded g_+, free derivative zero, external acceleration contribution ≤C E_B by bounded velocity gradient, internal contribution signedGrowingWork(g_+) via odd pairing. Therefore Q_+≤C(k+E_B+|Z_B(g_+)|). Both signed works ≤C(workScale+λ k Q_+). Absorb Cλk<1/2 N large, E_B≤Cext k, λk² already in workScale.
## D16 scaling
See LONG.md G13 and Long/Endgame. No additional assumption besides actual full-force occupation and block data approved in B1. λ=s²/W²; multiply dimensionless absolute √λ k² and signed (L+N^{δ/4})(√λ k^{3/2}+λk²) by W² to obtain desired physical bounds.

## Witness conventions for the exact interfaces
Z: n=1, k=1, T=1, zero constant path and zero exterior, fixed D=5, Δ=δ=1/100, 0<σ<δ/2 and λ=N^(-1-Δ), N large; zero or affine test.

S: n=2 straight distinct relative path with constant nonzero impact offset and relative speed 1/2 crossing level 3/4 deeply, exterior cancels bounded internal force; λ=N^(-1-Δ), T=5, k=2, ext bound fixed.

L: a symmetric repulsive two-body radial excursion with minimum 1/16, level 3/4, λ=N^(-δ) / (2N^ε₀) for a fixed tiny ε₀>0; energy gives duration comparable λ^-1/2. Extend before/after by >10√(eta/ell) and put remaining N−2 particles sufficiently far apart/from the pair. Smooth ODE continuous dependence away from zero preserves transverse level crossings, positive minimum, slow speeds, clean cells, small exterior and negative budget; take H=1,D=5,N large. Then rho*<1/32 for fixed small c. This is a nontrivial witness; empty family is also legitimate.

At fixed time/level all sums over actual finite families; any proof-size below is total, to subdivide into ≤150-line lemmas. No witness used as a premise in final statements. For full witness the pair scattering comes from the radial ODE r''=2λ r^(1−σ) up to r=1, energy r'^2=4λ(r^(2−σ)−r_min^(2−σ))/(2−σ), and local extension outside; choose T polynomial and extBound positive. API names checked in lean/Names-D2b.lean, output NAMES-D2b.txt.

## Exact Lean statements

### stress_chord_bound

Size ~300 lines. Nonvacuity: S with smooth convex zero test. Constants: C fixed before p,a,H,s,test.

```lean
theorem stress_chord_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → ∀ (P : CoordinateProj d) H s, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      (∫ τ in Icc 0 (H*s), ∑ i, ∑ j ∈ Finset.Ioi i,
        stressMu (scaledR a H τ i j)*(‖scaledAccel p a H τ i‖+‖scaledAccel p a H τ j‖)) ≤
        C/H*(budgetB p a s+p.k*budgetE a s) ∧
      chordBudgetU p a P H s c ≤
        C*(p.lam*p.k*(actionFamily p a P H s c).toReal +
          p.lam*((p.k:ℝ)^2+budgetB p a s+p.k*budgetE a s)+budgetW p a s)
```

### correction_primitive_facts

Size ~100 lines. Nonvacuity: Z, H=1, arbitrary positive radius. Constants: exact 12 and formula.

```lean
theorem correction_primitive_facts (p : StressParams) (H : ℝ) (hp : p.Valid) (hH : 0 < H) :
    ContDiffOn ℝ 1 (correctionC p H) (Ioi 0) ∧
    ∀ r > 0, |correctionC p H r| ≤ 12*(dimStress p r/H^2) ∧
      deriv (correctionC p H) r = -dimForce p r/H^2 +
        (1+1/(2-p.sigma))*ell p H*deriv stressTheta r
```

### pair_correction_bound

Size ~400 lines. Nonvacuity: S plus affine/zero test. Constants: sigma,B,alpha then C before p,a,H,s,test.

```lean
theorem pair_correction_bound (sigma B alpha : ℝ)
    (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) (halpha : 0 < alpha) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      p.sigma=sigma → p.extBound=B → StressData p a →
      ∀ (P : CoordinateProj d) H s, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      (actionFamily p a P H s c).toReal ≤
      C*(p.k + p.lam*(p.k:ℝ)^2 + budgetW p a s + budgetT p a s +
        p.lam*budgetB p a s + chordBudgetU p a P H s c) +
        alpha*(actionFamily p a P H s c).toReal + |transitionIntegral p a P H s c|
```

### transition_correction_bound

Size ~400 lines. Nonvacuity: S, rho transition crossed; zero test. Constants: sigma,B,alpha then C before p,a,H,s,test.

```lean
theorem transition_correction_bound (sigma B alpha : ℝ)
    (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) (halpha : 0 < alpha) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      p.sigma=sigma → p.extBound=B → StressData p a →
      ∀ (P : CoordinateProj d) H s, (d=1 ∨ d=2) → speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      |transitionIntegral p a P H s c| ≤
        C*(p.lam*(p.k:ℝ)^2 + budgetW p a s + budgetT p a s +
          p.lam*budgetB p a s + chordBudgetU p a P H s c + (excursionBudget p a s).toReal) +
        alpha*(actionFamily p a P H s c).toReal
```

### stress_action_bound

Size ~120 lines. Nonvacuity: Z; any nonzero finite family. Constants: D,Delta,sigma,B then C,N0 before trajectories.

```lean
theorem stress_action_bound (D Delta sigma B : ℝ) (hDelta : 0 < Delta)
    (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      ∀ s ∈ Icc 0 p.T, stressJ p a s ≤ ENNReal.ofReal (C*budgetZ p a s) ∧
        stressJ p a s < ⊤ ∧ (p.k:ℝ) ≤ stressJReal p a s
```

### chord_slack

Size ~70 lines. Nonvacuity: φ=0, any z0,z1,ξ=0. Constants: exact inequality.

```lean
theorem chord_slack {d : ℕ} (φ : Space d → ℝ) (hφ : AdmissibleTest φ)
    (z₀ z₁ ξ z : Space d) (hξ : ξ ∈ supportSlopes φ z) :
    (∫ u in Icc 0 1, |inner ℝ (z₁-z₀) (gradient φ (chord u z₁ z₀)-ξ)|) ≤
      (φ z₀-φ z-inner ℝ ξ (z₀-z))+(φ z₁-φ z-inner ℝ ξ (z₁-z))
```

### projected_stress_facts

Size ~240 lines. Nonvacuity: Z,R=1, H=1, b=0. Constants: R and test fixed, identity no numerical constant.

```lean
theorem projected_stress_facts {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (hd : d=1 ∨ d=2)
    (H s R : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hR : 0 < R)
    (b : Frame) :
    (∀ z, PSD (projectedStress p a P H s R b z)) ∧
    (∀ i j, Measurable (fun z => projectedStress p a P H s R b z i j) ∧
      Integrable (fun z => projectedStress p a P H s R b z i j)) ∧
    ∀ φ : Space (d+1) → ℝ, AdmissibleTest φ →
      ENNReal.ofReal (∫ z, pairTrace (projectedStress p a P H s R b z) (hessianMatrix φ z)) ≤
        frameActionSup p a P H s b
```

### projected_determinant_bound

Size ~130 lines. Nonvacuity: Z,H=1,R=1,J finite. Constants: C universal d∈{1,2}, before parameters and b.

```lean
theorem projected_determinant_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ (P : CoordinateProj d) H s R, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
    ∀ b : Frame,
      (∫⁻ z, ENNReal.ofReal ((projectedStress p a P H s R b z).det^(1/(d:ℝ)))) ≤
        ENNReal.ofReal (C*((frameActionSup p a P H s b).toReal)^(1+1/(d:ℝ)))
```

### cube_matrix_identity

Size ~120 lines. Nonvacuity: Z, m singleton or empty. Constants: exact determinant.

```lean
theorem cube_matrix_identity {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (m : Finset (Fin n)) :
    (m.Nonempty → (cubeMatrix p a P H τ b m).det =
      (m.card:ℝ)*(projectMatrix P ((m.card:ℝ)⁻¹ • cubeVel a H τ m +
        cubeForce p a H τ m)).det) ∧
    (m=∅ → cubeMatrix p a P H τ b m=0)
```

### cube_pressure_bound

Size ~250 lines. Nonvacuity: S or Z,R=1,offset=0. Constants: C universal before p,a,H,R,offset.

```lean
theorem cube_pressure_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ (P : CoordinateProj d) H s R offset, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
    (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^(1+1/(d:ℝ)))
```

### cube_plane_bound

Size ~120 lines. Nonvacuity: S or Z,R=1,offset=0. Constants: C universal before p,a,H,R,offset.

```lean
theorem cube_plane_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ H s R offset, speedScale p H → s ∈ Icc 0 p.T →
    0 < R → stressJ p a s < ⊤ →
    (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal (Real.sqrt (mixedTrace
        (cubeVel a H τ (cubeLabels a H τ R offset b Q))
        (cubeForce p a H τ (cubeLabels a H τ R offset b Q))))) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^(3/2:ℝ))
```

### stress_line_fast

Size ~200 lines. Nonvacuity: S relative speed 1/2, finite J. Constants: C universal before p,a,s,H,u.

```lean
theorem stress_line_fast :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ s, s ∈ Icc 0 p.T → stressJ p a s < ⊤ →
    (∀ u > 0,
      (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
        if relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1 then ‖relV a t i j‖^2 else 0) ≤
        C*u*(stressJReal p a s)^2) ∧
    (∀ H, speedScale p H → ∀ u > 0,
      (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
        if relR a t i j ≤ u ∧ H/2 < ‖relV a t i j‖ ∧ ‖relV a t i j‖ ≤ H then
          ‖relV a t i j‖ else 0) ≤ C*u*(stressJReal p a s)^2) ∧
    (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
      if 1 < ‖relV a t i j‖ then stressMu (relR a t i j)^2 else 0) ≤ C*(stressJReal p a s)^2
```

### stress_line_mix

Size ~160 lines. Nonvacuity: S, slow shell count nonempty. Constants: sigma then C before p,a,s,u.

```lean
theorem stress_line_mix (sigma : ℝ) (hσ : 0 < sigma) (hσ' : sigma < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    p.sigma=sigma → StressData p a → ∀ s, s ∈ Icc 0 p.T → stressJ p a s < ⊤ →
    ∀ u > 0, dimForce p u*(∫ t in Icc 0 s, ∑ i,
      (slowShellCount a t u i:ℝ)*(slowCount a t u i:ℝ)) ≤ C*(stressJReal p a s)^2
```

### stress_three_budgets

Size ~450 lines. Nonvacuity: S or Z. Constants: fixed D,Delta,sigma,B then C,N0 before data.

```lean
theorem stress_three_budgets (D Delta sigma B : ℝ) (hDelta : 0 < Delta)
    (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      ∀ s ∈ Icc 0 p.T,
      budgetB p a s ≤ C*logScale p.N*(stressJReal p a s)^2 ∧
      budgetW p a s ≤ C*logScale p.N*p.lam*(stressJReal p a s)^2 ∧
      budgetT p a s ≤ C*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)
```

### stress_continuation

Size ~90 lines. Nonvacuity: Z with prefixInput=0 excursion. Constants: fixed data and delta',Cinput then C0,N0.

```lean
theorem stress_continuation (D Delta sigma B delta' Cinput : ℝ) (hDelta : 0 < Delta)
    (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B)
    (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2) (hC : 0 < Cinput) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput →
      ∀ s ∈ Icc 0 p.T, budgetZ p a s < 2*p.k ∧ stressJReal p a s ≤ 2*C₀*p.k
```

### action_facts

Size ~120 lines. Nonvacuity: Z, H=1, empty test family. Constants: parameters then actual frame/test; no numerical constant.

```lean
theorem action_facts {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (c : FrameTests d) (hc : c.Valid) :
    (∀ b ∈ c.frames, IntegrableOn (fun τ => actionDensity p a P H τ b (c.test b)) (Icc 0 (H*s)) ∧
      ∀ τ ∈ Icc 0 (H*s), 0 ≤ actionDensity p a P H τ b (c.test b)) ∧
    actionFamily p a P H s c < ⊤
```

### excursion_budget_facts

Size ~400 lines. Nonvacuity: S with nonempty deep excursion or Z empty. Constants: C absolute before p,a,s,t and tests.

```lean
theorem excursion_budget_facts :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      (∀ s ∈ Icc 0 p.T, excursionBudget p a s < ⊤) ∧
      (∀ d : ℕ, d=1 ∨ d=2 → ∀ (P : CoordinateProj d) H s,
        speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d, c.Valid →
        AEMeasurable (fun rho => levelBudget p a P H s rho c (fun _ _ _ => True)) volume ∧
        ∀ rho ∈ Icc (1/2:ℝ) 1, levelBudget p a P H s rho c (fun _ _ _ => True) < ⊤) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ p.T →
        excursionBudget p a s ≤ excursionBudget p a t ∧
        (excursionBudget p a t).toReal-(excursionBudget p a s).toReal ≤
          C*p.lam*(∫ u in Ioc s t, ∑ i, ∑ j ∈ Finset.Ioi i, ‖relV a u i j‖)) ∧
      ContinuousOn (budgetZ p a) (Icc 0 p.T) ∧ budgetZ p a 0 = p.k
```

### growing_work_bound

Size ~450 lines. Nonvacuity: Z,m constant singleton,g=0. Constants: fixed data/input/score then C,N0 before data,list,g.

```lean
theorem growing_work_bound (D Delta sigma B delta' Cinput Cscore : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hscore : 0 ≤ Cscore) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput → ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      growingImpulse p a m ≤ C*Real.sqrt p.lam*(p.k:ℝ)^2 ∧
      ∀ g : ℝ × Phase → ℝ, StressScore p Cscore g →
        |signedGrowingWork p a m g| ≤ C*workScale p delta'
```

### removable_work_bound

Size ~500 lines. Nonvacuity: Z,m singleton,zero bump,one centre at0,T=1. Constants: fixed data/input/bump/ext then C,N0 before removals.

```lean
theorem removable_work_bound (D Delta sigma B delta' Cinput Cbump Cext : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hbump : 0 ≤ Cbump) (hext : 0 ≤ Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      (p.k:ℝ) ≤ p.T → prefixInput p a delta' Cinput →
      ∀ m : ℝ → Finset (Fin n), GrowingList p m → growingExterior p a m ≤ Cext*p.k →
      ∀ b : RemovableBumps, b.Valid p Cbump →
      |signedGrowingWork p a m (removableTest p b)| ≤ C*workScale p delta'
```

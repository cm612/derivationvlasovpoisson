# D2a — Setting, scale arithmetic, headline and non-vacuity (S1–S4, T1–T2)

Lean statements are in RepulsiveChaos/Setting/Basic.lean, Law.lean and Infra/Scales.lean. They are the single source of truth, not duplicated declarations. All proof nodes OPEN except explicitly checked direct reuses. No new premise in T1/T2. Main conclusion speaks about the pushforward, not an unspecified transported density. F3 in FLOW.md proves density version and both facts next to the headline.

## S1 setting and S3 scales

- Exact `coreForce ε σ x` agrees with CoulombCutoff.coulombKernel 1 on r≥ε, vanishes at x=0, equals ε^-3 (r/ε)^(-σ)x for 0<r<ε. `force` and `field` are Part A's off-diagonal finite sums, so no self-force; eps and charge require N≥1. `DistinctPositions` is vacuously true N=1 (one free path); N=0 excluded. F1 proves regularity, not a Lipschitz instance on the true kernel.
- `log_power_small`: fix k,γ>0, let x=log(2N)>0. For k=0 trivial; for positive k, exp(γx)≥(γx)^k/k! by series (or compare x^k/exp γx on compact then monotonic), hence x^k ≤ k! γ^-k (2N)^γ. C before N. 40 lines.
- `primary_scale_gaps`: use exact identities for positive N, `Real.rpow_add`, `Real.rpow_mul`, positivity for sqrt s = N^(-1/6-δ/2). Let p exponent 1/6−δ/8, D −1/3, R −1/6−δ/4, τ −1/6+δ/6, s² −1/3−δ, M 1/3−2δ. Ratio exponents:
  p²D −δ/4; s²/D −δ and τR/D −δ/12; R/(pD) −δ/8; 1/(pτ) −δ/24; p s²/τ −31δ/24; τD/R² −1/6+2δ/3; Mτ³/(pD) −11δ/8 and τ⁴/(pD) −1/2+19δ/24; Mτ/p −41δ/24, τ²/p −1/2+11δ/24, τ³/(εp) −3δ/8. Fix δ≤1/100, choose γ=min of positive opposite exponents per sum, coefficient ≤2 and N₀=1. Explicit inequalities for ratios from real exponent monotonicity N≥1. Split each ratio into a ≤50-line lemma before conjunction. 400 lines.
- `block_scale_gaps`: k=ceil Cstar p ≤(Cstar+1)p as p≥1, λ exponent −1/6−49δ/50; kλ ≤(Cstar+1) N^-221δ/200 ≤N^-δ for N large by strict δ·21/200. T*=HW/eps exponent 5/12−101δ/100, T*/p exponent 1/4−177δ/200>0, k≤T* eventually. σ<δ/2 ensures σ/2<δ/4. Use log-power absorption if needed later. 200 lines.
Nonvacuity of scale statements: N arbitrary integer large, δ=1/200, σ=δ/2000, Cstar=2; constants chosen before N. Extended σ<δ/2 in section lemmas, original headline σ≤δ/1000.

## S2: data and reference ODE

`RepulsiveData` is eq:data in derivative operator norms, joint C⁴ regularity (weaker than the paper's "smooth") on padded open window and probability there, E constructed by convolution and score negative velocity gradient. No extra uniform log/f derivative, no assumed φ. To prove `referenceFlow_exists` in Infra/Flow.lean (350 lines split):
1. f_t≤C exp(-c(|x|+|v|)), ∇_v and ∇_x same. For c>0 radial exponential integral finite; ∫_v bound C' exp(-c|x|). D_x^j rho by dominated differentiation for j≤3, same bound. K locally L1 norm O(r), far bounded; U and field well-defined, E differentiable by moving derivative onto rho after translation, joint continuous by dominated convergence locally in t,x using bounded density and tails. Derive global Lipschitz constant C because supplied ‖DE‖≤C plus differentiability; fderiv being default zero is not enough, prove actual differentiability first. All t in padded interval.
2. Construct auxiliary field E clamped in time to any closed interval strictly inside padded window (joint continuous, uniform Lip). Use CoulombCutoff.exists_global_solution, time-dependent flow construction and `hamFlow_measurePreserving`. Glue over countable closed exhaustion by uniqueness where they agree. If either parameter outside open interval, assign identity (no claim there); inside each compact subwindow flow is the auxiliary global flow, hence ODE, group, local joint continuity. Avoid assuming globally classical VP. Since both endpoints within open interval, compact segment contained in some auxiliary window; maps preserve volume. Chain equation along reference trajectory yields derivative f=0, transport by inverse and volume. Can apply Part A `map_withDensity_of_measurePreserving` after proving actual inverse/measurable embedding.
3. Differentiability wrt initial state: variational ODE with bounded first/second (and third when needed) spatial derivatives of E, use A Flow.Variation and JointC2 or their proofs for clamped fields. Over time u small, velocity-to-position derivative is u Id+O(u³) since J_x''=(DE)J_x, J_x(0)=0,J_x'(0)=Id. Integrate twice; sup ‖J_x‖≤2u for Cu²≤small, remainder ‖J_x-uId‖≤Cu³/3. Global uniform constants independent marked velocities; same proof negative time. This is needed in P3; no new assumptions beyond S2.
Nonvacuity: exact example S4 below. Constants depend only padded T,pad,C,c; flow existence over *open* window uses compact exhaustion, not global f at outside times.

## S4 example high-regularity existence (OPEN, ~2200 lines; separate from headline)

Shape e^{-H(z)} with H=√(1+‖x‖²+‖v‖²). Use Euclidean product norm equivalence; H≥(‖x‖+‖v‖)/√2. Derive derivative tensors orders 1 through 4 from chain expansion of sqrt of quadratic: each term C (1+|z|²)^{1/2−k} times polynomial degree≤2k−j (bounded for j≥1). Finite sums, bounded for all z, smooth H. Thus normalized f0>0 and each derivative through 4 bounded times exp(-H); normalization positive finite. Paper requires only derivative f up to3, grad log up to3 (log up to4).
Use Part A local iteration for classical VP (not its C² theorem alone): choose exponential weighted norm on spatial and velocity derivatives through finite order m=4. For short time, initial smooth decaying fields: if sup weighted derivative bounds ≤B, ρ derivatives have exponential x bound and L1, convolution K*D_x^jρ bounded for 0≤j≤4 by near/far split. Characteristic displacement velocity ≤C_B t, x deviation from x−tv ≤C_B t²; exponential-in-|x|+|v| weight loses factor depending on t times |v|, but choose time-dependent exponent a(t) decreasing so a(t)(|x|+|v|) ≤a(0)(|x0|+|v0|)+C_Bt. Inverse flow derivatives solve variational equations: j=1 homogeneous bounded; j>1 D^j is driven by D^j E and lower orders via finite Faà di Bruno terms, bound by integrating over time and Gronwall. Initial weighted f0 derivatives and chains close ball for T small (choose B>2 bound of initial derivatives; sup J1 close1, Jj j≥2 O(T)). Difference iteration in lower norm via Lipschitz field estimates and flow integral, contraction C_B T, or factorial iteration. Pass via weak compactness/local equicontinuity; to ensure actual C^4, use one additional bounded derivative in approximation (choose m=5 initially) and Arzelà–Ascoli locally, then derivative identities. Smoothness to all finite orders can bootstrap from finite order solution with weighted derivatives: for each higher m, dependence on highest derivative is linear in estimates, Gronwall on same fixed interval (lower order already bounded, not shrinking interval to zero). Derive time smoothness via transport PDE. Extend backward by time reversal, take smaller padded interval. Inverse J_j j≤4 bounded ⇒ log f=constant−H(φ_0,t z) has bounded derivatives 1–4 and f derivatives≤Ce^{-c(|x|+|v|)}. Field derivatives j≤3 from convolution as above. Pick C,c,pad,T after construction. Nonstationarity at t=0: if stationary then ∀x,v v·(x+E_0(x))=0 (divide by positive shape and H), forcing E_0=−x, impossible since E bounded. At one z time derivative nonzero gives f(t,z)≠f0(z) for some t∈(0,T]. This is a proof roadmap, highest-order local iteration and smoothness to be supplied by S4 writer; not a result assumed in headline.
Names inspected in A sources: Setting/DatumExample.exists_isShortDatum (different shape), Infra/VP/LocalExistence.vp_local_existence, LocalIteration, Bounds characteristic_contDiff_two, norm_selfField_C2_le; use their proof patterns and extend rather than claiming existing C^4.

## Main T1/T2

`repulsive_main` and `repulsive_main_extended` are OPEN until D2c/writer assembly. Use F3 to ensure actual `particleLaw` defined by map and density withDensity version. `likelihoodBad` quantifies existence of time with strict threshold; on invariant good set t↦Λ continuous since inverse group and f>0, so bad set equals countable rational mesh events plus endpoints, prove measurable. Off good, Λ=0 and null initial law. Paper KL/N in ENNReal divided by positive finite ofReal N; prove finite from deterministic likelihood bound and ratio before any toReal. Half TV `tvDist / 2` is paper, no factor hidden. For N=1 true particle free, bound |Λ'|≤sup score·sup E, entropy similarly; for all finite N<N0 use force cap and score upper bound to enlarge C and probability threshold. Main constants C,c before f,N,m,t, given data Cdata,cdata,T,pad,δ,σ. Intermediate estimates from D2b/c proven later, never assumed in T1. Extended range strict σ<δ/2; for convergence m=o(N^{5/6+δ/8}), square-root bound tends zero by algebra, explicit corollary later. No arbitrary constant ∞.


## Exact Lean interfaces (D2a checkpoint)

### repulsive_main

Nonvacuity / order: S4 supplies smooth nonstationary datum; δ,σ,T,pad,Cdata,cdata before C,c, then f,N,m,t.

```lean
theorem repulsive_main (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ ≤ δ/1000)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N
```

### repulsive_main_extended

Nonvacuity / order: Same S4 witness, σ strictly inside (0,δ/2); constants as T1.

```lean
theorem repulsive_main_extended (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N
```

### repulsive_example

Nonvacuity / order: Explicit normalized exponential datum; choose T,pad and derivative bounds after local solution construction.

```lean
theorem repulsive_example :
    ∃ T pad C c : ℝ, ∃ f : ℝ → Phase → ℝ,
      RepulsiveData T pad C c f ∧ f 0 = exampleDensity ∧
      (∃ t ∈ Ioc 0 T, ∃ z, f t z ≠ f 0 z)
```

### linear_core_residence

Nonvacuity / order: Free path with nonzero velocity; T fixed before the residence constant.

```lean
theorem linear_core_residence (T : ℝ) (hT : 0 ≤ T) :
    ∃ x v : ℝ → ℝ, 0 < x 0 ∧ v 0 = 0 ∧
      (∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (2*x t) t) ∧
      ∀ t ∈ Icc 0 T, 0 < x t ∧ x t < 1
```

# E2a F1–F3 and path-event measurability (E04, E08)

Complete on-paper route; split into ≤150-line pieces. Use Part A exact global smooth Hamiltonian-flow and volume APIs (Names.lean). Part C VPFPChaos/Infra/ODE/{LocalExistence,Continuation,Measurability,RegFlow,Uniqueness}.lean (main e23cc1d) has the same exhaustion/patch patterns; reuse independently checked source pieces with file and exact commit provenance when copying. Its stochastic-data definitions do not fit the deterministic trap/torus interfaces as-is, so no Part C dependency and no Brownian hypothesis.

## F1 (~650–1000 lines)
Closed singular set (lattice: in each bounded ball only finitely many integer vectors; Euclidean {0}). Distinct set open as finite intersections of complements of continuous difference preimages. Smooth force there by K1. Fix d>0 small (≤1/16 for torus), choose smooth radial cutoff vanishes on r≤d/2, equals 1 on r≥d. Multiply local singular potential 1/r by cutoff (assign zero at 0). For Euclidean this directly defines smooth global G_d coincident with G at distance≥d. For torus replace 1/r near each lattice point using the local representation G=1/r+h, equivariantly by subtracting periodized (1−χ_d)/r on r>0 and using smooth extension h at lattice. Hessian bounded C_d on compact torus cell, and Euclidean Hessian bounded away from zero, smooth compact near region. Evenness; derivative periodic; trap W Hessian constant. Regularized Hamiltonian field F_d=(V,−∇W+σq∑∇G_d) globally Lipschitz (finite N dimension, finite sum Hessian bounds), continuously differentiable. Apply A exists_global_solution and IsSolOn.eq_of_lt (or its group and uniqueness companion) to obtain global regular flow both signs and directions, continuous in (t,Z) via Gronwall on bounded windows. A hamFlow_measurePreserving yields volume preservation; build potential function −σq∑_{i<j}G_d plus ∑W, trace/divergence zero, splitCLM used to identify field.
Given distinct start Z with min pair distance r0>0, choose d<r0/2. By continuity of regularized solution, there exists S>0 such that min r(t)>d on [0,S]. It solves true ODE there. For any two collision-free continuous solutions on compact [0,min S S'], positive min distance on both; choose d smaller, both solve same regularized Lipschitz F_d, uniqueness. Thus any finitely long solutions agree on overlaps. Surviving time set is initial interval, lifetime = supremum in ENNReal; if 0≤t<ζ choose S>t actual local solution by sSup property (including ζ=∞), conversely S>t gives t<ζ. On [0,T] with T<ζ one solution extending past T exists; choice defining liveLift agrees throughout [0,T], so has derivative and continuity there. For N=2 any pair; no N=0 division.
Continuation if ζ finite and all pair distances ≥b>0 until ζ: choose d<b. Actual solution agrees on every compact prefix with the global F_d solution, by uniqueness. Its limit at ζ exists, min distances≥b by continuity. For short additional interval remain above d, extend true solution past ζ. Contradiction. This proves finite_lifetime_close for every b. In particular no arbitrary failure from unbounded velocities/positions: either use global F_d or estimate d/dt(|X|+|V|)≤C_d+C_ω(|X|+|V|) and Gronwall.
For periodic quotient, lift is initially unique, shifts of individual positions by integers leave forces unchanged, so adding respective lattice translations to entire regular/true lift solves equation with shifted initial data; uniqueness proves equivariance and canonical path well-defined. No need for continuous representative across cell discontinuity.

## F2 volume and measurability (~1000–1500 lines)
Fix t≥0. For integer n≥1 set d_n→0 positive dyadic smaller than local singular chart. Define open set A_n(t) of lifted initial data with min pair distance under global F_{d_n} on [0,t] strictly >d_n (if t=0 just initial separation). By joint continuity and compact time, A_n(t) open in Z, and {(t,Z): t≥0,Z∈A_n(t)} relatively open for t≥0 (rescale t u, u∈[0,1], uniform continuity at a point over compact u). Then solution extends a little beyond t since strict margin. Conversely any true surviving t has positive minimum on [0,t], d_n small enough, true solution agrees with regularization; Z∈A_n. Thus survival domain union A_n exactly, measurable joint. For t≥0 each nonempty fibre has least n with membership; define disjoint B_n(t)=A_n(t) minus earlier sets. On B_n(t) flow equals global regular flow, measurable joint (liveLift as well), on complement identity fallback, killedFlow elsewhere all inr. ζ measurable since {ζ>a}=survival at real a≥0, and open threshold a generates Borel ENNReal; derive a.e. collision null from product density. Symmetry by relabeling field and unique paths, preserved through cemetery and survival.
Injectivity at time t: two live lift paths with same projected endpoint, shift each lift of second initial path by fixed lattice vector so endpoints exactly agree. On both compact paths choose small regularization d; backwards uniqueness of autonomous global flow gives initial lifts equal up to those shifts. On canonical reps initial positions coincide, velocities equal. Trap identical argument no shifts.
Volume: for each fixed t, disjoint B_n with survivor regularized graph, global F_{d_n} is bi-measurable homeomorphism (inverse at −t), volume preserving. For E ⊂ B_n measurable on canonical initial cell, lift image through canonical inclusion of E (Borel by measurable embedding); apply global lifted flow image, preserving full-space volume. Partition this image into countably many lattice-shift cells (for N labels, integer vector for each x), disjoint half-open regions; translate each back into canonical cell. Each translation preserves Lebesgue product volume, each resulting image Borel, disjoint because canonical flow injective on B_n. Thus projected image is Borel and same measure. Trap no partition. Across n images disjoint by injectivity; countable additivity gives measure of every measurable E⊂survival equal to projected image measure. Consequently survivalImage Borel and inverse measurable: for any open/ Borel E, inverse preimage on image=liveFlow''(E∩survival); outside identity; proves MeasurePreserving between restricted measures by testing preimages. The same construction handles negative-direction regularized flow as needed for reference.
This volume equality does not claim global preservation for killed flow or attraction beyond ζ. No choice of a safe cutoff depending nonmeasurably on state: least safe index on countable explicit sets.

## F3 law, energy, likelihood (~500–700 lines)
From S2 μ and Maxwell are probability measures and densities; product law is product of individual densities w.r.t. configMeasure (use pi/Fubini; canonical Gibbs representative agrees a.e.). Diagonals null: given other position, singleton has volume zero by Euclidean coordinate measure/cell equivalence; integrate conditioning and union finite pairs. Q is product of one-particle pushforwards Sum.inl, equals all-live embedding of initialLaw by finite product on rectangles, and is probability. F is pushforward by measurable cemetery map so probability for all t≥0.
B algebra: centered pair sum q∑G − ((N−1)/N)∑U +(N−1)/2 meanU. Subtract from B=q∑G−∑U+N/2 meanU gives −q∑U+meanU/2, |.|≤(3/2) sup|U|.
Along surviving smooth lifts, derivative kinetic sum=∑V·(-∇W+σq∑∇G). Derivative trap cancels first part. Derivative pair potential term −σq∑_{i<j}∇G(X_i−X_j)·(V_i−V_j) cancels interaction by oddness of ∇G (from evenness G). Therefore energy constant, chain rule on [0,t]. Periodicity maps energy computed on lift to canonical flow. H+σB=Σ_i(kinetic+W−σU)+σ N/2 meanU; positive canonical product density = const exp(−β(H+σB)), exact pointwise. Divide or cross-multiply; H constant ⇒ initial density=current density×exp(σβ(B_t−B_0)). Ratio real finite on survival.
For measurable initial G⊂survivalDomain, change volume variable by F2 restricted preservation, only on projected image. The image of G is Borel by inverse measurability. For every Borel A integrate canonical initial density over G∩flow⁻¹(A), get ∫_{A∩flow''G} canonicalProductDensity(inverseLive Y) dvol Y, substitute ratio using inverse relations. This proves sublaw_density; dividing by positive mass gives conditional law. No Gibbs invariant distribution for particle dynamics. Actual F includes all initial failure mass in cemetery; conditionalF supported all-live when G⊂survival and F3 applies.
Path event measurability: for t∈[0,T] surviving T, lift path C¹ on compact segment, min pair distance positive; reference lift continuous, periodic distance Lipschitz in coordinates, so both phase distance and r continuous in t even if representative jumps. Sup over time equals sup over countable rational dense mesh including endpoints, measurable as countable sup. Min≤b represented by inf over dense mesh ≤b (not existence rational time satisfying ≤b, which could miss a tangency). For acceleration integral on survival the integrand continuous in t on lift, finite compact interval. Joint measurability from liveLift, gradient smooth off singular, reference; define measurable masked integrand zero outside survivalDomain(T), apply parametric nonnegative integral and toReal (finite on survival). Failure part Borel by lifetime. Thus all three bad sets Borel; no default sup on dead paths affects probability.

## Exact Lean interfaces (E2a checkpoint)

API signatures: see lean/Names.lean and NAMES-E2a.txt; source-specific W2/Part C copying awaits checked provenance.

### local_particle_flow

Size: 300 lines. Nonvacuity / order: N=2 distinct positions, e.g. 0,e₁/4 and zero velocities; local horizon after Z.

```lean
theorem local_particle_flow (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) :
    IsOpen {Z : LiftConfig N | distinct g Z} ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (particleField g s (N := N)) {Z | distinct g Z} ∧
      (∀ Z : LiftConfig N, distinct g Z →
        ∃ S : ℝ, ∃ γ, TrajectoryOn g s Z S γ) ∧
      ∀ (Z : LiftConfig N) (S S' : ℝ) (γ γ' : ℝ → LiftConfig N),
        TrajectoryOn g s Z S γ → TrajectoryOn g s Z S' γ' →
          ∀ t ∈ Icc 0 (min S S'), γ t = γ' t
```

### lifetime_facts

Size: 300 lines. Nonvacuity / order: Same distinct array; lifetime no adjustable constant; local witness after prefix time.

```lean
theorem lifetime_facts (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) :
    (∀ Z : Config g N, distinct g (fun i => lift g (Z i)) → 0 < lifetime g s Z) ∧
    (∀ (Z : Config g N) (t : ℝ), 0 ≤ t →
      (survives g s t Z ↔ ENNReal.ofReal t < lifetime g s Z)) ∧
    ∀ (Z : Config g N) (T : ℝ), 0 < T → survives g s T Z →
      TrajectoryOn g s (fun i => lift g (Z i)) T (fun t => liveLift g s t Z)
```

### finite_lifetime_close

Size: 180 lines. Nonvacuity / order: Conditional on finite lifetime only; no claim it occurs for these data. Under attraction trap two particles initially at rest on a line (symmetric collision by radial ODE) give finite lifetime; all b after fixed Z.

```lean
theorem finite_lifetime_close (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) (Z : Config g N)
    (hd : distinct g (fun i => lift g (Z i))) (hf : lifetime g s Z < ⊤) :
    ∀ b : ℝ, 0 < b → ∃ t : ℝ, survives g s t Z ∧
      ∃ i j : Fin N, i ≠ j ∧
        distance g (liveLift g s t Z i).1 (liveLift g s t Z j).1 < b
```

### flow_measurable

Size: 450 lines. Nonvacuity / order: Distinct start or dead state, e.g. N=2; no adjustable constants.

```lean
theorem flow_measurable (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) :
    Measurable (lifetime g s (N := N)) ∧
    Measurable (fun p : ℝ × Config g N => liveFlow g s p.1 p.2) ∧
    Measurable (fun p : ℝ × Config g N => killedFlow g s p.1 p.2) ∧
    ∀ t : ℝ, 0 ≤ t →
      IsOpen (survivalDomain g s N t) ∧ SymmetricEvent g (survivalDomain g s N t) ∧
      ∀ (π : Equiv.Perm (Fin N)) (Z : Config g N),
        killedFlow g s t (fun i => Z (π i)) = fun i => killedFlow g s t Z (π i)
```

### flow_volume

Size: 550 lines. Nonvacuity / order: At t=0 distinct arrays, identity on domain; every t individually no constants.

```lean
theorem flow_volume (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    MeasurableSet (survivalImage g s N t) ∧
    InjOn (liveFlow g s t) (survivalDomain g s N t) ∧
    Measurable (inverseLive g s N t) ∧
    (∀ Z ∈ survivalDomain g s N t, inverseLive g s N t (liveFlow g s t Z)=Z) ∧
    (∀ Y ∈ survivalImage g s N t, liveFlow g s t (inverseLive g s N t Y)=Y) ∧
    MeasurePreserving (liveFlow g s t)
      ((configMeasure g N).restrict (survivalDomain g s N t))
      ((configMeasure g N).restrict (survivalImage g s N t))
```

### laws_probability

Size: 180 lines. Nonvacuity / order: S3 torus,N=2; law constructed for all t no constants.

```lean
theorem laws_probability (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) :
    IsProbabilityMeasure (initialLaw g β ρ N) ∧ IsProbabilityMeasure (Q g β ρ N) ∧
    (∀ t ≥ 0, IsProbabilityMeasure (F g s β ρ N t)) ∧
    initialLaw g β ρ N {Z | ¬distinct g (fun i => lift g (Z i))}=0 ∧
    Q g β ρ N = (initialLaw g β ρ N).map (fun Z i => Sum.inl (Z i)) ∧
    initialLaw g β ρ N = (configMeasure g N).withDensity
      (fun Z => ENNReal.ofReal (canonicalProductDensity g s β ρ Z))
```

### B_correction

Size: 80 lines. Nonvacuity / order: Torus uniform ρ=1; C before ρ,N,X.

```lean
theorem B_correction (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 1 ≤ N → ∀ X : Fin N → Position g,
      B g ρ X = BG g ρ X - q N*(∑ i, potential g ρ (X i).val) +
        (1/2:ℝ)*(∫ x, potential g ρ x.val ∂mu g ρ) ∧
      |B g ρ X - BG g ρ X| ≤ C
```

### flow_likelihood

Size: 180 lines. Nonvacuity / order: t=0 with distinct start and S3; exact identity.

```lean
theorem flow_likelihood (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) :
    ∀ (t : ℝ) (Z : Config g N), survives g s t Z →
      hamiltonian g s (liveFlow g s t Z)=hamiltonian g s Z ∧
      canonicalProductDensity g s β ρ Z =
        likelihoodFactor g s β ρ Z t *
          canonicalProductDensity g s β ρ (liveFlow g s t Z)
```

### sublaw_density

Size: 200 lines. Nonvacuity / order: t=0,G=distinct set or empty; ratio exact, no constants.

```lean
theorem sublaw_density (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) (G : Set (Config g N)) (hG : MeasurableSet G)
    (hs : G ⊆ survivalDomain g s N t) :
    MeasurableSet (liveFlow g s t '' G) ∧
    ((initialLaw g β ρ N).restrict G).map (liveFlow g s t) =
      ((initialLaw g β ρ N).restrict (liveFlow g s t '' G)).withDensity
        (fun Y => ENNReal.ofReal (likelihoodFactor g s β ρ (inverseLive g s N t Y) t))
```

### path_events_measurable

Size: 180 lines. Nonvacuity / order: S3 data,N=2,T=1,C=b=1; all thresholds after data.

```lean
theorem path_events_measurable (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (T C b : ℝ) (hT : 0 < T) :
    MeasurableSet {Z : Config g N | pathBad g s ρ T C Z} ∧
    MeasurableSet {Z : Config g N | closeBad g s T b Z} ∧
    ∀ i : Fin N, MeasurableSet {Z : Config g N | taggedBad g s i T b Z}
```

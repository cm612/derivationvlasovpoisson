# E2a S2–S4 and headline interfaces

The actual laws are on killed canonical phase space. The law before embedding lives on canonical cell×velocity (or full trap position×velocity). The cemetery singleton is not silently dropped. N≥2 for the main statements, label 0 or any fixed Fin N for tag. Geometry/β/bound Cρ fixed before constants; constants before any qualifying density. Equilibrium is an a.e. Gibbs equality, not a regularity or existence hypothesis beyond the paper. Its normalization is proved, not assumed.

## Density, potential, Gibbs regularity (S2 ~900 lines)
From probabilityDensity and volume.withDensity, toReal/ofReal density agrees with ρ a.e. (nonneg), mass equals integral=1; instantiate IsProbabilityMeasure locally. K1 bounds potential by absolute near/far r^-1. Derivative: for each coordinate integrate distribution convolution with ∂G, whose near absolute integral ∫r^-2 over ball radius ε is O(ε). Away from radius ε smooth kernel derivative uniformly bounded; translate the near contribution and bound via density bound, including near the periodic seam. Derive gradient continuous by splitting near ε and far dominated; distributional differentiation under integral uses compact tests and integration by parts for G on punctured ball; boundary term G~r^-1 surface O(r²)→0. A continuous weak derivative is actual C¹: mollify on lifts, integrate smooth derivative along segments, pass uniformly on compact sets. Obtain uniform gradient bound.
Gibbs shape exponential e^{-β(W−σU)}. Bound U by B, so e^{-βB}e^{-βW} ≤ shape ≤ e^{βB}e^{-βW}; compact cell in torus (W=0), trap Gaussian with βω²>0, finite positive integral. Thus canonicalRho positive C¹, equals input ρ a.e., gradient −βρ_can(∇W−σ∇U). In trap bounds C e^{-c|x|²}, |∇ρ_can|≤C(1+|x|)e^{-c|x|²}; in torus periodic bounded. Hence gradient integrable and bounded. D²U by shifting derivative to canonicalRho, moving derivative through convolution of ∂G with smooth density. Prove continuity and uniform bound by same near/far split: near r^-2 times bounded derivative, far bounded kernel times L1 derivative. For Euclidean moving derivative justified integration by parts in expanding balls (Gaussian decay boundary), torus periodic cancellation. This gives U C² and ρ_can C². E derivative uniformly bounded and E at most linear trap, Lipschitz and globally solvable with Part A exists_global_solution and uniqueness.
Maxwell normalization: under EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp the 3-coordinate Gaussian factors; integral_gaussian(β/2) and finite product Fubini gives (2π/β)^{3/2}; density factor exact inverse. Product mass and all needed Gaussian moments finite. For stationary PDE, derivative of log canonical thermal density is −β(∇W−σ∇U, v) = (βE,−βv); applied to (v,E) vanishes. Reference Hamiltonian h=|v|²/2+W−σU conserved and phase volume preserved (A hamFlow_measurePreserving uses C¹ Lipschitz field; on torus tile image of fundamental cell as in FLOW). Invariance of canonical Gibbs density yields referenceFlow_facts. No absolute velocity bound is imposed.

## S3 exact examples (~700 lines)
Torus: ρ=1, cell volume=1, μ Lebesgue cell, translated integral of G equals zero by periodicity and tiling. W=0, canonicalRho=1.
Trap: choose βω²=1, let γ=maxwell 1 on positions. In Banach L∞(γ dx), closed slice {0≤u/γ≤2, ∫γ(u/γ)=1} of densities, nonempty γ. Weighted sup difference controls |G*(u−v)|≤C‖(u−v)/γ‖∞ by near/far estimates with bounded Gaussian. In particular |G*u|≤2C. Map u↦γ e^{σβ U_u}/Z_u; Z∈[e^{-2Cβ}, e^{2Cβ}], so ratio in [e^{-4Cβ},e^{4Cβ}] and ≤2 for β≤log 2/(4C). For two u,v, numerator change ≤ β e^{2Cβ}‖Uu−Uv‖∞ ≤ Cβ e^{2Cβ}d. Denominator Lipschitz by integrating numerator difference against γ (mass 1). Dividing with Z lower bound gives ratio difference ≤ C'β d uniformly β≤1. Pick β0 smaller so C'β0≤1/2. Completeness: norm L∞ and slice closed by inequalities a.e. and integral continuity; Banach contraction or geometric iteration yields fixed point. Choose its canonical continuous normalized Gibbs version, preserving a.e. equality and pointwise ≤2γ by continuity and full support. Then bound by 2 (γ≤1) proves theorem. ω=β^-1/2. No unconfined trap extension: bounded U in W=0 Euclidean would give positive lower bound on numerator and infinite integral.

## T1/R1/R2/T5/T7 headlines (OPEN; assembly in later gate)
AttractionConclusion gives symmetric measurable initial event G⊂{ζ>T}, positive mass, failure bound, conditional law KL on killed space, marginal TV explicitly tvDist/2. To prove later: A1–A13 stop, nested events select a single G independent of t, and A13 entropy after transfer; T4 mixture+block KL+Pinsker with conditioning probability positive. Use initialLaw restricted and normalized then map; Q is all-live product measure, so conditionalF≪Q on survival. F2 preserves volume on open domains and F3 exact likelihood. Do not assume existence of attractive Gibbs probability. RepulsiveEntropy uses R1 energy: σ=-1, pair G bounded below and tends +∞ at collision, H conserved hence velocities and trap positions bounded and r_ij bounded below for each fixed initial state and N. F1 continuation gives ζ=∞; F3 with survivor mass one gives KL identity β(E B0−E B_t), integrate finite by energy and bounded U, and Jensen-Gibbs with u=-2β B:
-2β E_{F_t}B ≤ KL(F_t||Q)+log E_Q exp(-2βB). Hence KL≤2β E B0 + log E_Q exp(-2βB) (apply half and rearrange). E B0=O(1) from F3 and E BG=0; P5 gives log bound. Derive TV by block entropy superadditivity + Pinsker with explicit half convention; all t≥0.
Paths: actual acceleration and periodic phase distance, pathError on survival uses compact-time sup and integral; F2 shows measurability (FLOW). Failure before/at T is explicitly unioned into every event; no default dead velocities used. Later T1–T7 prove smooth/difference/rare collision bounds. For small N enlarge C only for closeBad/taggedBad (given all N≥2; N^-α supplies positive lower factor), path bound has N0. Constants uniform in ρ given bound and geometry, then sign, β,T.

## Exact Lean interfaces (E2a checkpoint)

API signatures: see lean/Names.lean and NAMES-E2a.txt; source-specific W2/Part C copying awaits checked provenance.

### mu_probability

Size: 40 lines. Nonvacuity / order: Torus ρ=1,C=1; normalization exact.

```lean
theorem mu_probability (g : Geometry) (C : ℝ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) : IsProbabilityMeasure (mu g ρ)
```

### thermalNorm_facts

Size: 100 lines. Nonvacuity / order: Torus ρ=1,β=1; normalizer determined by parameters.

```lean
theorem thermalNorm_facts (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) :
    Integrable (fun x : Position g => thermalShape g s β ρ x.val) (positionMeasure g) ∧
      0 < thermalNorm g s β ρ
```

### potential_bounds

Size: 350 lines. Nonvacuity / order: Torus ρ=1; B after geometry,C before ρ,x.

```lean
theorem potential_bounds (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, probabilityDensity g C ρ →
      ContDiff ℝ 1 (potential g ρ) ∧ (∀ x,
        Integrable (fun y => gradient (green g) (x-y.val)) (mu g ρ) ∧
        gradient (potential g ρ) x = ∫ y, gradient (green g) (x-y.val) ∂mu g ρ) ∧ ∀ x,
        |potential g ρ x| + ‖gradient (potential g ρ) x‖ ≤ B
```

### equilibrium_regular

Size: 400 lines. Nonvacuity / order: S3 uniform torus or constructed trap example; B after geometry,sign,β,C before ρ,x.

```lean
theorem equilibrium_regular (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ, Equilibrium g s β C ρ →
      ContDiff ℝ 2 (canonicalRho g s β ρ) ∧
      (∀ x, 0 < canonicalRho g s β ρ x) ∧
      ContDiff ℝ 2 (potential g ρ) ∧
      (∀ x, ‖fderiv ℝ (E g s ρ) x‖ ≤ B) ∧
      Integrable (maxwell β) volume ∧ (∫ v, maxwell β v) = 1 ∧
      IsProbabilityMeasure (phaseLaw g β ρ) ∧
      (∀ z : LiftPhase,
        fderiv ℝ (fun w : LiftPhase =>
          canonicalRho g s β ρ w.1 * maxwell β w.2) z (z.2,E g s ρ z.1) = 0)
```

### referenceFlow_facts

Size: 300 lines. Nonvacuity / order: Uniform torus flow = free straight line; actual flow no adjustable constants.

```lean
theorem referenceFlow_facts (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β C ρ) :
    (∀ z, ∃! γ, IsReferenceTrajectory g s ρ z γ) ∧
    Continuous (fun p : ℝ × LiftPhase => referenceLift g s ρ p.1 p.2) ∧
    (∀ t, Measurable (referenceFlow g s ρ t) ∧
      MeasurePreserving (referenceFlow g s ρ t) (phaseLaw g β ρ) (phaseLaw g β ρ))
```

### torus_equilibrium

Size: 70 lines. Nonvacuity / order: ρ=1; all β>0 both signs.

```lean
theorem torus_equilibrium (s : Sign) (β : ℝ) (hβ : 0 < β) :
    Equilibrium .torus s β 1 (fun _ => 1)
```

### trap_equilibrium_example

Size: 700 lines. Nonvacuity / order: Contraction on explicit nonempty γ slice; β₀ before β, ω determined by β,ρ constructed afterwards.

```lean
theorem trap_equilibrium_example (s : Sign) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ →
      ∃ ω : ℝ, 0 < ω ∧ β*ω^2=1 ∧
        ∃ ρ : Position (.trap ω) → ℝ, Equilibrium (.trap ω) s β 2 ρ ∧
          ∀ x, ρ x ≤ 2 * maxwell 1 x.val
```

### attraction

Size: later gate, 300 assembly lines. Nonvacuity / order: S3 uniform torus, arbitrary β>0; C,α,N₀ after fixed geometry,β,Cρ,T, before ρ,N,G,t,k.

```lean
theorem attraction (g : Geometry) (hg : ValidGeometry g) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ,
      ∀ ρ, Equilibrium g .attract β Cρ ρ →
        ∀ N ≥ N₀, 2 ≤ N → AttractionConclusion g β T C α ρ N
```

### repulsive_entropy

Size: later gate, 700 lines. Nonvacuity / order: S3 torus; C after geometry,β,Cρ before ρ,N,t,k.

```lean
theorem repulsive_entropy (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ, Equilibrium g .repel β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N →
      (∀ Z : Config g N, distinct g (fun i => lift g (Z i)) → lifetime g .repel Z = ⊤) ∧
      (∀ t ≥ 0, klDiv (F g .repel β ρ N t) (Q g β ρ N) ≤ ENNReal.ofReal C) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ≥ 0,
        tvDist (marginal g hk (F g .repel β ρ N t)) (Q g β ρ k) / 2 ≤
          C * Real.sqrt ((k:ℝ)/N)
```

### paths

Size: later gate, 500 assembly lines. Nonvacuity / order: S3 torus; C,α,N₀ after fixed geometry,sign,β,Cρ,T, before ρ,N,δ,b.

```lean
theorem paths (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ,
      Equilibrium g s β Cρ ρ →
      (∀ N ≥ N₀, 2 ≤ N →
        initialLaw g β ρ N {Z | pathBad g s ρ T C Z} ≤
          ENNReal.ofReal (C*(N:ℝ)^(-α))) ∧
      ∀ N : ℕ, 2 ≤ N →
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          initialLaw g β ρ N {Z | closeBad g s T (δ/N) Z} ≤
            ENNReal.ofReal (C*(δ+(N:ℝ)⁻¹)^α)) ∧
        (∀ (i : Fin N) (b : ℝ), 0 < b →
          initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤
            ENNReal.ofReal (C*((N:ℝ)*b^2+(N:ℝ)^(-α))))
```

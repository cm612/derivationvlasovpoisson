# Part D2c — Restart

All declarations below are OPEN planning statements, not kernel-checked proofs. Reference to F1–F3/P1–P5 and D16 denotes the exact earlier approved statements; no extra hypothesis of T1. Estimates split into lemmas of ≤150 lines. Constants are always chosen in quantifier order, before f,N, initial labels, paths and selections. For product tests nonvacuity is the exact positive smooth datum S4 on a padded short interval (proved separately), independent marks, and sufficiently large N. For conditional geometric/price tests singleton/empty selection of a collision-free set, or separated straight reference paths with no encounters, gives appropriate bounded-data examples; selected actual-path conditions are proved from product laws. No arbitrary finite measure or default integral is used to replace probability.

## canonical_primitive_test (L1, ~600 proof lines)

Route: Primitive sup q/ε, N row L¹ ≤τR; apply P2 to |P|+τ|B| normalized, towards all centres. Removing O_L(p) labels from good list costs o(pD), both-omitted pairs p²s²=o(p) for primitive; same divided by τ o(p) for B. Select deterministic lexicographic list measurable by finite tests, per t. Extend B uniform over prescribed bounded omission count.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Assembly.lean):

```lean
theorem canonical_primitive_test (δ σ T pad Cdata cdata a Cdel : ℝ) (Kdel : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a) (hCdel : 0 < Cdel) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ canon : ℝ → Config N → Finset (Fin N),
        (∀ t, ∀ i, MeasurableSet {Z | i ∈ canon t Z}) ∧
        ∀ t ∈ Icc 0 T,
          ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
          ∀ Z ∈ G,
            ((N-(canon t Z).card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
            CanonicalRows δ σ χ f φ t Z (canon t Z) γ ∧
            (∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
              |pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t) Z| ≤
                likelihoodScale δ N*(N:ℝ)^(-γ))
```

## restart_step_test (L8, ~800 proof lines)

Route: Common tuning/step output C3. For each shell/lag apply L3-L7 on y and z (product under endpoint transfer; arrays not mutually independent). Bi-Lip scaled flow gives comparable forward/back errors. Flag≥ell, otherwise e=sum a+R. ∑(U/ell)I R ≤D(Mτ+τ²)≪pD. Small displacements Taylor M, larger use both endpoint caps and linear gradient term split by |coef|≤ell; monotone linear-growth M sum. Sum O(log N) pieces, tiny residual L2, obtain I:end.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Assembly.lean):

```lean
theorem restart_step_test (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
      (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧
        ab.2-ab.1 ≤ stepLength tuning N) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
      G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
        let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
        ∃ S : Finset (Fin N), GeometricStepOutput s S C K ∧
          (∀ back, (∑ i ∈ S, ((maxStepError s back i)^2+stepRemainder s back i)) ≤
            C*logScale N^K*spacingD N ∧
            stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N) ∧
          |restartEndpointError χ s S| ≤
            likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ)
```

## inner_primitive_comparison (C2/L1, ~800 proof lines)

Route: Deterministic consecutive steps clipped at mesh horizon, transfer polynomial family. Canonical P_t lists fixed at same intermediate endpoints; B integral on reference via transport from start and exceptional time, I:end endpoint comparison/C3 work R≪pD. Deleted small comps virial work p(s²+sD), between components row O(R+pD), projection omissions pDR. Telescoping signed primitive leaves o_B(p) plus uncentred largeStepWork. Counts large components C5; no inner bound on their signed work here.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Assembly.lean):

```lean
theorem inner_primitive_comparison (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ mesh : Finset ℝ, mesh.card ≤ N^meshPower →
      (∀ t ∈ mesh, t ∈ Icc 0 T) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G,
        ∀ t ∈ mesh, t ≤ stopTime δ σ T B f Z →
          (∀ ab ∈ shortIntervals tuning N t,
            ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤
              C*likelihoodScale δ N) ∧
          IntegrableOn (fun u => scoreSum f (nearForce χ δ σ N) u
            (particleFlow δ σ u Z)) (Icc 0 t) volume ∧
          |(∫ u in Icc 0 t, scoreSum f (nearForce χ δ σ N) u
            (particleFlow δ σ u Z))-largeWork χ δ σ t tuning f φ Z| ≤
            likelihoodScale δ N*(N:ℝ)^(-γ)
```

## restart_shell_decompose (L2, ~300 proof lines)

Route: Choose adjacent dyadic radial cutoffs telescoping to nearForce, last N^-5 ball, merge shells crossing ε and assign exact interface radius. Smooth away ε and vanishing inner radius for each; bounds on D^j K on smooth side and Lipschitz across ε from D01/Coulomb; count O(log N). No global derivative at ε.

Nonvacuity: smooth short datum S4 and its reference flow; a positive dyadic shell away from ε, or interface shell as constructed; small increments include zero, and true nonzero increments with norm≤cℓ. Positive τ padded, large N.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Shells.lean):

```lean
theorem restart_shell_decompose (δ σ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ m : ℕ, (m:ℝ) ≤ C*logScale N ∧
      ∃ sh : Fin m → RestartShell, (∀ k, (sh k).Valid δ σ N C) ∧
        ∃ K₀ : Pos → Pos, Continuous K₀ ∧
          (∀ x, K₀ (-x) = -K₀ x) ∧
          (∀ x, 4*(N:ℝ)^(-5:ℝ) < ‖x‖ → K₀ x=0) ∧
          (∀ x, ‖K₀ x‖ ≤ C*(coreRadius δ N)^(-2:ℝ)) ∧
          (∀ x, nearForce χ δ σ N x = K₀ x+∑ k, (sh k).kernel x)
```

## primitive_tiny_ball (L2, ~200 proof lines)

Route: Use visit lemma with radius O(N^-5) and bounded score Lipschitz, force ≤Cε^-2. Sum N² q times tiny visit bound, include centered projections. Strict scale gap in S3.

Nonvacuity: smooth short datum S4 and its reference flow; a positive dyadic shell away from ε, or interface shell as constructed; small increments include zero, and true nonzero increments with norm≤cℓ. Positive τ padded, large N.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Shells.lean):

```lean
theorem primitive_tiny_ball (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCsh : 0 < Csh) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∀ K₀ : Pos → Pos,
    Continuous K₀ → (∀ x, K₀ (-x) = -K₀ x) →
    (∀ x, 4*(N:ℝ)^(-5:ℝ) < ‖x‖ → K₀ x=0) →
    (∀ x, ‖K₀ x‖ ≤ Csh*(coreRadius δ N)^(-2:ℝ)) →
    ∀ Z : Config N, ∀ S : Finset (Fin N),
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
        |primitiveP f φ K₀ N (avgTau δ N) t (Z i) (Z j)|) ≤
          C*likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ)
```

## shell_taylor (L3/D25, ~950 proof lines)

Route: Use complete D25 proof in BLOCKING-D2b §D25. Scaled first/second variation O(lagEnd) in position and O(1) velocity. n=0 and n=1 pointwise enlarged majorant, projection derivatives moved to density. At interface crossing annulus width rw gives T(w), small increments Taylor M(w), genuine derivative a.e. by lag sphere null and Fubini. Larger shifts only endpoint caps in L8.

Nonvacuity: smooth short datum S4 and its reference flow; a positive dyadic shell away from ε, or interface shell as constructed; small increments include zero, and true nonzero increments with norm≤cℓ. Positive τ padded, large N.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Shells.lean):

```lean
theorem shell_taylor (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCsh : 0 < Csh) :
    ∃ B ball small : ℝ, 0 < B ∧ 1 ≤ ball ∧ 0 < small ∧ small ≤ 1 ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∀ late : Bool, ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let U := shellU δ N sh.r
      let ell := shellEll δ N late sh.r
      let m := shellMass δ N late sh.r
      let P := shellPrimitive δ N late sh f φ t
      let I := shellVisit δ N late sh.r ball φ t
      let M := shellTaylorCost δ N late sh ball φ t
      let g := shellGradient δ N late sh f φ t
      (∀ z z', 0 ≤ I z z' ∧ I z z' ≤ B ∧ |P z z'| ≤ B*U*I z z') ∧
      (∀ z z' e : Phase, |g z z' e| ≤ B*U*(‖e‖/ell)*I z z') ∧
      (∀ z, Integrable (I z) (markLaw f t) ∧
        (∫ z', I z z' ∂markLaw f t) ≤ B*m/N) ∧
      (∀ w ∈ Icc 0 1, ∀ z,
        Integrable (fun z' => shellAnnulus δ N late sh ball φ t z z' w) (markLaw f t) ∧
        (∫ z', shellAnnulus δ N late sh ball φ t z z' w ∂markLaw f t) ≤ B*w*m/N) ∧
      (∀ z z' w, 0 ≤ w → 0 ≤ M z z' w ∧ M z z' w ≤ B*U*w*I z z') ∧
      (∀ z w, 0 ≤ w → Integrable (fun z' => M z z' w) (markLaw f t) ∧
        (∫ z', M z z' w ∂markLaw f t) ≤ B*U*w^2*m/N) ∧
      (∀ᵐ zz : Phase × Phase ∂((markLaw f t).prod (markLaw f t)),
        HasFDerivAt (fun e : Phase => P (zz.1+stepUnscale N e) zz.2)
          (g zz.1 zz.2) 0 ∧
        ‖g zz.1 zz.2‖ ≤ B*(U/ell)*I zz.1 zz.2 ∧
        ∀ e e' : Phase, (‖e‖+‖e'‖)/ell ≤ small →
          |P (zz.1+stepUnscale N e) (zz.2+stepUnscale N e') - P zz.1 zz.2 -
              g zz.1 zz.2 e - g zz.2 zz.1 e'| ≤
            B*M zz.1 zz.2 ((‖e‖+‖e'‖)/ell))
```

## clipped_coefficient_test (L4, ~800 proof lines)

Route: Test two-mark endpoint impulse (forward via composition, backward oriented); exterior cap D², signed partial row O_L(pD²), square ND⁴. Reference-only near encounter graph and dyadic pair prices from C7/C8: impose bounded local degree, truncate prices with P1, omit at most O_L(p) incl fast marks and receivers meeting omitted fast sources via reverse packing. Clipping difference exterior part O(ell+D²) and ≤Cb_e including flag, sum square ≤D. Fixed class, separate conditional colour test.

Nonvacuity: smooth short datum S4 and its reference flow; a positive dyadic shell away from ε, or interface shell as constructed; small increments include zero, and true nonzero increments with norm≤cℓ. Positive τ padded, large N.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Variations.lean):

```lean
theorem clipped_coefficient_test (δ σ T pad Cdata cdata a₀ Cstep : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a₀) (hCstep : 0 < Cstep) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N →
    ∀ back : Bool, ∀ ell : ℝ, (N:ℝ)^(-6:ℝ) ≤ ell → ell ≤ 1 →
    ∀ J : Finset (Fin N),
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧
      ∀ Z ∈ G, ∃ S : Finset (Fin N),
        ((N-S.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        (∀ i ∈ S, ‖coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z J i‖ ≤
          C*logScale N^K*(ell+likelihoodScale δ N*(spacingD N)^2)) ∧
        (∑ i ∈ S, ‖coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z J i‖^2) ≤
          C*logScale N^K*spacingD N
```

## shell_gradient_gram (L5, ~500 proof lines)

Route: Differentiate centred integral with DCT via uniform local envelope and fixed-lag sphere-null conditional in fresh mark; bound gradient norm by U/ell and N abs row ≤σ_lag². Gram sup U/ell times row ≤Mσ³, N row integral ≤σ⁴, including diagonal. Use finite CLM Bochner integrability.

Nonvacuity: smooth short datum S4 and its reference flow; a positive dyadic shell away from ε, or interface shell as constructed; small increments include zero, and true nonzero increments with norm≤cℓ. Positive τ padded, large N.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Variations.lean):

```lean
theorem shell_gradient_gram (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ late : Bool,
    ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let g := shellGradient δ N late sh f φ t
      let μ := markLaw f t
      Measurable (Function.uncurry g) ∧
      (∀ z, Integrable (g z) μ ∧ (∫ z', g z z' ∂μ) = 0) ∧
      (∀ z z', ‖g z z'‖ ≤ C*shellU δ N sh.r/shellEll δ N late sh.r) ∧
      (∀ z, Integrable (fun z' => ‖g z' z‖) μ ∧
        (N:ℝ)*((∫ z', ‖g z z'‖ ∂μ)+(∫ z', ‖g z' z‖ ∂μ)) ≤
          C*(lagEnd δ N late)^2) ∧
      (∀ z z', gradGram N μ g z z' ≤ C*coreM δ N*(lagEnd δ N late)^3) ∧
      ∀ z, Integrable (gradGram N μ g z) μ ∧
        (N:ℝ)*(∫ z', gradGram N μ g z z' ∂μ) ≤ C*(lagEnd δ N late)^4
```

## repeated_source_mass (L6, ~500 proof lines)

Route: C27/D27 joint past/future: bound clipped impulse by actual impulse; past shell q/(ε+r)^2 times future ball indicator integral ≤C r³/(r+u+v)^2 by P3 dyadic shell. Divide ell and integrate [0,R] log or [R,τ] cost D/R; constant m/N term Dσ². P1 incidence then pays repeated j=k, not conditional independence.

Nonvacuity: smooth short datum S4 and its reference flow; a positive dyadic shell away from ε, or interface shell as constructed; small increments include zero, and true nonzero increments with norm≤cℓ. Positive τ padded, large N.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Variations.lean):

```lean
theorem repeated_source_mass (δ σ T pad Cdata cdata Csh ball B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCsh : 0 < Csh) (hball : 0 < ball) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ spacingD N →
    ∀ back late : Bool, ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let ell := shellEll δ N late sh.r
      let U := shellU δ N sh.r
      let I := shellVisit δ N late sh.r ball φ b
      let μ := markLaw f b
      (N:ℝ)^2*(∫ z, ∫ z', (U/ell)*I z z' *
        ‖clipImpulse ell (B*(spacingD N)^2) (impulseAtEnd δ σ N back f φ a b z z')‖ ∂μ ∂μ) ≤
        C*logScale N^K*(spacingD N*(lagEnd δ N late)^2+radiusR δ N+
          avgTau δ N*spacingD N/radiusR δ N)
```

## shell_variation_test (L7, ~1000 proof lines)

Route: Use P2 for I,Γ incl diag and L4 clipped row. Incident cap U(1+m)(1+pD²/ell)≪D, repeated source expectation L6 plus incidence. Condition on fixed colour I, X centered, Y nonnegative M(4C1 partial/ell); Gram square C D(Mτ³+τ⁴), positive mean Dτ³/ε. P5 at D, union exp(p log^C N) lists. Complement colors gives positive bound and factor8; discard bad fraction by Fubini. Coefficients over all sources unchanged on further output deletions, choose lists only after union.

Nonvacuity: smooth short datum S4 and its reference flow; a positive dyadic shell away from ε, or interface shell as constructed; small increments include zero, and true nonzero increments with norm≤cℓ. Positive τ padded, large N.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Variations.lean):

```lean
theorem shell_variation_test (δ σ T pad Cdata cdata a₀ Csh ball C₁ Cdel : ℝ) (Kdel : ℕ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a₀) (hCsh : 0 < Csh) (hball : 0 < ball) (hC₁ : 0 < C₁) (hCdel : 0 < Cdel) :
    ∃ B C γ : ℝ, 0 < B ∧ 0 < C ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N →
    ∀ back late : Bool, ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let ell := shellEll δ N late sh.r
      let U := shellU δ N sh.r
      let m := shellMass δ N late sh.r
      let g := shellGradient δ N late sh f φ b
      let I := shellVisit δ N late sh.r ball φ b
      let M := shellTaylorCost δ N late sh ball φ b
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧
      ∀ Z ∈ G, ∃ S₀ : Finset (Fin N),
        ((N-S₀.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), I (Z i) (Z j)) ≤ C*logScale N^K*(1+m)) ∧
        ∀ S ⊆ S₀, ((S₀.card-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
          let coef := coefficient δ σ back ell (B*(spacingD N)^2) f φ a b Z Finset.univ
          ((back = false) →
            |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), g (Z i) (Z j) (coef i).1| ≤
              likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ)) ∧
          (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), M (Z i) (Z j) (C₁*‖coef i‖/ell)) ≤
            likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ) ∧
          (∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i),
            U*I (Z i) (Z j)/ell) ≤ C*logScale N^K*(coreM δ N*avgTau δ N+(avgTau δ N)^2))
```

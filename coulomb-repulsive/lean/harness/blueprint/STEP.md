# Part D2c — Step

All declarations below are OPEN planning statements, not kernel-checked proofs. Reference to F1–F3/P1–P5 and D16 denotes the exact earlier approved statements; no extra hypothesis of T1. Estimates split into lemmas of ≤150 lines. Constants are always chosen in quantifier order, before f,N, initial labels, paths and selections. For product tests nonvacuity is the exact positive smooth datum S4 on a padded short interval (proved separately), independent marks, and sufficiently large N. For conditional geometric/price tests singleton/empty selection of a collision-free set, or separated straight reference paths with no encounters, gives appropriate bounded-data examples; selected actual-path conditions are proved from product laws. No arbitrary finite measure or default integral is used to replace probability.

## geometric_step_tests (C5–C8/C11, ~1900 proof lines)

Route: F5 transfer shape test at endpoints plus time integration; n≤Ck+Cd^-1∫J, choose c1 after η. Large size C2 independent confidence. Virial on small comps gives work s²+sD and drift Ds; remove endpoint fast components. Packing at scale D and inverse-cube row omission reverse counts arbitrary omitted sources; exterior relative difference D². Dyadic pair visits cost D r²u⁴, shared endpoints multiply, disjoint pairs gain D³. Price expectations D, truncate at D/p and witness r_e r_f u_f threshold, delete components by P1. Common two arrays and close-reference omission by flight length, no iteration.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Comparison.lean):

```lean
theorem geometric_step_tests (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K N₀ : ℕ,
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
          ∃ S : Finset (Fin N), GeometricStepOutput s S C K
```

## comparison_from_prices (C11/C12, ~1000 proof lines)

Route: C4 integrated square and Vlasov stability with internal b_e impulses yield ∑ d_i²≤C(ND⁴+∑b²)≤CL^K D. Source and target secant error at endpoints via inverseCubeRow, columns packing; integrate absolute force diff ≤D²∑ all d_i≤CL^K D plus D22 internal. Score difference paired with absolute row O(R) and internal b_e weighted error, projection derivative by translation onto f. Cauchy yields O_L(R). All extra row/sum premises obtained within C11/C12.

Nonvacuity: distinct labels widely separated on a compact short trajectory; singleton retained component (empty edge set) and positive side d, with zero-length endpoint step also allowed. Pair estimates nontrivially applicable to a positive-impact fast pair as in D22.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Comparison.lean):

```lean
theorem comparison_from_prices (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N →
    ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ=δ → s.σ=σ →
    ∀ S : Finset (Fin N), GeometricStepOutput s S Cgeom Kgeom →
    (∀ back : Bool, ∀ Y ∈ ({physical s,refStep s back} : Set (ℝ → Config N)),
      (∫ t in Icc s.a s.b, ∑ i,
        ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖^2) ≤
        Cgeom*logScale N^Kgeom*N*(spacingD N)^3) →
    (∀ back : Bool, (∑ i, maxStepError s back i) ≤ Cgeom*logScale N^Kgeom/(spacingD N)) →
    (∀ back : Bool, ∀ t ∈ Icc s.a s.b, ∀ i ∈ S,
      (∑ j ∈ S.filter (fun j => j ≠ i),
        charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N)
          ((refStep s back t i).1-(refStep s back t j).1) -
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
          ((refStep s back t i).1-(refStep s back t j).1)‖) ≤
        Cgeom*logScale N^Kgeom*radiusR δ N) →
      ∀ back : Bool,
        (∑ i ∈ S, ((maxStepError s back i)^2 + stepRemainder s back i)) ≤
          C*logScale N^K*spacingD N ∧
        stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N
```

## short_step_comparison (C3, ~400 proof lines)

Route: Combine geometric_step_tests with C4 transfer of time integrals for actual and reference transported arrays, C11 square estimate and speed-tail sum for omitted labels, packing intermediate row. Apply comparison_from_prices on common retained full components.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Comparison.lean):

```lean
theorem short_step_comparison (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K N₀ : ℕ,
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
            ∀ back : Bool,
              (∑ i ∈ S, ((maxStepError s back i)^2+stepRemainder s back i)) ≤
                C*logScale N^K*spacingD N ∧
              stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N
```

## component_geometry (C1, ~400 proof lines)

Route: Continuous compact paths touch finitely many integer cubes. Relation.ReflTransGen of symmetric edges gives equivalence. Each particle path's touched cubes connected by path continuity; nonintersecting closed cubes distance≥d; path of cubes diameter bounded by number of cells times 4d. Prove actual componentCubes finite before ncard.

Nonvacuity: distinct labels widely separated on a compact short trajectory; singleton retained component (empty edge set) and positive side d, with zero-length endpoint step also allowed. Pair estimates nontrivially applicable to a positive-impact fast pair as in D22.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Geometry.lean):

```lean
theorem component_geometry {N : ℕ} (γ : ℝ → Config N)
    (a b d : ℝ) (ha : a ≤ b) (hd : 0 < d) (hγ : ContinuousOn γ (Icc a b)) :
    ({c | usedCube γ a b d c} : Set GridCell).Finite ∧
    (∀ i, (componentCubes γ a b d i).Finite ∧ 1 ≤ componentSize γ a b d i) ∧
    Equivalence (sameComponent γ a b d) ∧
    (∀ i j, ¬ sameComponent γ a b d i j → ∀ t ∈ Icc a b,
      d ≤ ‖(γ t i).1-(γ t j).1‖) ∧
    (∀ i j, sameComponent γ a b d i j → ∀ t u, t ∈ Icc a b → u ∈ Icc a b →
      ‖(γ t i).1-(γ u j).1‖ ≤
        4*d*(componentSize γ a b d i:ℝ))
```

## physical_component_measurable (C1, ~350 proof lines)

Route: For fixed cube and label, hit compact interval iff inf continuous distance to cube zero, rational dense times plus endpoints. Physical joint measurability from F3; off good set path constant. Countable finite graph path witnesses, measurable unions; size sum finite by C1 (ncard not default).

Nonvacuity: distinct labels widely separated on a compact short trajectory; singleton retained component (empty edge set) and positive side d, with zero-length endpoint step also allowed. Pair estimates nontrivially applicable to a positive-impact fast pair as in D22.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Geometry.lean):

```lean
theorem physical_component_measurable {N : ℕ} (hN : 1 ≤ N) (δ σ a b d : ℝ)
    (hσ : 0 < σ) (hσ' : σ < 1) (ha : a ≤ b) (hd : 0 < d) :
    (∀ i j : Fin N, MeasurableSet
      {Z : Config N | sameComponent (fun t => particleFlow δ σ t Z) a b d i j}) ∧
    (∀ i : Fin N, Measurable (fun Z : Config N =>
      componentSize (fun t => particleFlow δ σ t Z) a b d i))
```

## exterior_step_test (C4, ~900 proof lines)

Route: Bernstein conditional rows and abs rows; cap C D at d, variance CD², bias O(D). Outside pD row≤O_L(D). For m≈p separated bad centres choose coordinates/signs, condition on fixed centres; source at most one ball, var O(mD²), threshold mDL² beats (6N)^m. Greedy maximal separation covers bad targets by p balls of radius 3pD; binomial O(p³) per ball, square cost p⁶D²≤ND². Fixed source subset only.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Geometry.lean):

```lean
theorem exterior_step_test (δ σ T pad Cdata cdata a c₀ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ J : Finset (Fin N),
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G,
        (∀ i, ‖exteriorStepRow χ δ σ (c₀*spacingD N) f t Z J i‖ ≤
          C*logScale N^K*likelihoodScale δ N*spacingD N) ∧
        (∑ i, ‖exteriorStepRow χ δ σ (c₀*spacingD N) f t Z J i‖^2) ≤
          C*logScale N^K*N*(spacingD N)^2 ∧
        ∀ i, (∑ j ∈ J.filter (fun j => j ≠ i),
          charge N*‖coreForce (coreRadius δ N) σ ((Z i).1-(Z j).1) -
            radialForce χ (coreForce (coreRadius δ N) σ) (c₀*spacingD N/4)
              ((Z i).1-(Z j).1)‖) ≤ C
```

## cube_shape_test (C5, ~900 proof lines)

Route: Connected lattice shapes encode rooted tree traversal C^n, anchors chosen among N^m. Conditional moment exp(lk+cJ) ≤C_l^m exp(C_lNd³n) integrating outside anchors; if boundary issue discard null marks on grid. Choose l big, c₀ small after η, sum n,m. Uniform over arbitrary fixed families; measurable countable union, no actual-path independence.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Geometry.lean):

```lean
theorem cube_shape_test (δ T pad Cdata cdata η : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hη : 0 < η) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < C ∧
    ∀ a : ℝ, 1 ≤ a → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G, ∀ m : ℕ, ∀ cells : Fin m → Finset GridCell,
        (∀ l, CubeConnected (c₀*spacingD N) (cells l) ∧
          (occupiedLabels (c₀*spacingD N) (cells l) Z).Nonempty) →
        (∀ l l', l ≠ l' → Disjoint (cells l) (cells l')) →
        let n := ∑ l, (cells l).card
        let S := Finset.univ.filter (fun i : Fin N =>
          ∃ l : Fin m, inCubes (c₀*spacingD N) (cells l) (Z i).1)
        (S.card:ℝ) ≤ η*n + C*(m*logScale N+a*likelihoodScale δ N) ∧
        (∑ i ∈ S, ‖(Z i).2‖) ≤ C*(n+m*logScale N+a*likelihoodScale δ N)
```

## step_extrema_facts (C7, ~200 proof lines)

Route: Use compact Icc, continuous actual and transported paths, ε>0. Extreme值 exists; all denominators positive. Separate max impulse ratios from minima; zero interval included.

Nonvacuity: distinct labels widely separated on a compact short trajectory; singleton retained component (empty edge set) and positive side d, with zero-length endpoint step also allowed. Pair estimates nontrivially applicable to a positive-impact fast pair as in D22.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Prices.lean):

```lean
theorem step_extrema_facts {N : ℕ} (T pad C c : ℝ)
    (s : PhysicalStep N) (hs : s.Valid T pad C c) :
    ∀ back : Bool, ∀ e : EdgeLabel N, e.1 ≠ e.2 →
      IsLeast (edgeRho s back e '' Icc s.a s.b) (edgeRadius s back e) ∧
      coreRadius s.δ N ≤ edgeRadius s back e ∧ 0 < edgeSpeed s back e ∧
      IsGreatest ((fun t => ‖((physical s t e.1).1-(physical s t e.2).1)-
        ((refStep s back t e.1).1-(refStep s back t e.2).1)‖/edgeRho s back e t) ''
          Icc s.a s.b) (relativeError s back e) ∧
      (∀ i, IsGreatest ((fun t => ‖scaledError s back t i‖) '' Icc s.a s.b)
        (maxStepError s back i))
```

## relative_pair_comparison (C9/C10, ~900 proof lines)

Route: Full D22 proof in BLOCKING-D2b §D22 is mandatory: simultaneous first hit, co-moving projection and weighted self double integral, external relative budget and C8 pair cross prices; integrate core singular derivative using tiny-radius visits and σ<1. Radial cutoffs add annulus derivative only. No bound on common velocity.

Nonvacuity: distinct labels widely separated on a compact short trajectory; singleton retained component (empty edge set) and positive side d, with zero-length endpoint step also allowed. Pair estimates nontrivially applicable to a positive-impact fast pair as in D22.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Prices.lean):

```lean
theorem relative_pair_comparison (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N →
    ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom →
    ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
      (∀ e ∈ internalEdges s S,
        relativeError s back e < 1/2 ∧
        relativeError s back e ≤ C*logScale N^K*(spacingD N)^3/edgeRadius s back e +
          C*logScale N*edgeImpulse s back e/edgeSpeed s back e +
          C*(∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),
            spacingD N*edgeImpulse s back f/edgeRadius s back e)) ∧
      ∀ F ∈ ({coreForce (coreRadius δ N) σ,
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4),
          nearForce χ δ σ N} : Set (Pos → Pos)),
        (∀ e ∈ internalEdges s S, IntegrableOn (fun t =>
          charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
            F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖)
              (Icc s.a s.b) volume) ∧
        (∑ e ∈ internalEdges s S, ∫ t in Icc s.a s.b,
          charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
            F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) ≤
            C*logScale N^K*spacingD N
```

## projected_virial (V1, ~1200 proof lines)

Route: TeX 484–523: smooth monotone sign φ, ψ=U tanh(u/U). Differentiate pair potential; transport covers speeds≥s, direct force covers slow. Third-particle bracket monotone part nonnegative, ψ' difference ≤C|w|/U absorbed after U=Cks. Endpoints/entry jumps O(k³s), exterior CkE; dominated convergence sign approximants and integral membership.

Nonvacuity: distinct labels widely separated on a compact short trajectory; singleton retained component (empty edge set) and positive side d, with zero-length endpoint step also allowed. Pair estimates nontrivially applicable to a positive-impact fast pair as in D22.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Virial.lean):

```lean
theorem projected_virial (δ σ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ Z : Config N, Z ∈ goodInitial δ σ →
    ∀ a b : ℝ, a ≤ b → ∀ k : ℕ, 1 ≤ k →
    ∀ entry : Fin N → ℝ, (∀ t ∈ Icc a b, (activeLabels entry t).card ≤ k) →
      physicalWeightedWork δ σ (fun t => particleFlow δ σ t Z) (activeLabels entry) a b ≤
        C*((k:ℝ)^3*scatterS δ N +
          k*physicalExterior δ σ (fun t => particleFlow δ σ t Z) (activeLabels entry) a b)
```

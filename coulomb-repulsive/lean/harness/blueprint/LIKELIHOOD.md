# Part D2c — Likelihood

All declarations below are OPEN planning statements, not kernel-checked proofs. Reference to F1–F3/P1–P5 and D16 denotes the exact earlier approved statements; no extra hypothesis of T1. Estimates split into lemmas of ≤150 lines. Constants are always chosen in quantifier order, before f,N, initial labels, paths and selections. For product tests nonvacuity is the exact positive smooth datum S4 on a padded short interval (proved separately), independent marks, and sufficiently large N. For conditional geometric/price tests singleton/empty selection of a collision-free set, or separated straight reference paths with no encounters, gives appropriate bounded-data examples; selected actual-path conditions are proved from product laws. No arbitrary finite measure or default integral is used to replace probability.

## radialCutoff_exists (A01, ~100 proof lines)

Route: Use fixed smooth switch 1-smoothSwitch(r-1), or standard smooth bump plateau; prove C∞ with explicit top : ℕ∞, range and endpoint equalities.

Nonvacuity: fixed smooth plateau from smoothSwitch; ε=W=1 for radialLog. No distributional assumptions.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Average.lean):

```lean
theorem radialCutoff_exists : ∃ χ : ℝ → ℝ, RadialCutoff χ
```

## primitive_transport (A01, ~300 proof lines)

Route: Separate centering at every lag by mark law pushforward. Measurability, symmetry, integrability use bounded score and K. Along paired reference flows composition turns future lag integral into ∫_t^{t+τ}(1-(s-t)/τ) U_s; differentiate moving endpoints, B term. No derivative of K.

Nonvacuity: smooth short datum S4 and its reference flow; a positive dyadic shell away from ε, or interface shell as constructed; small increments include zero, and true nonzero increments with norm≤cℓ. Positive τ padded, large N.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Average.lean):

```lean
theorem primitive_transport {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ)
    (K : Pos → Pos) (hK : Continuous K) (hodd : ∀ x, K (-x) = -K x)
    (hKb : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖K x‖ ≤ B)
    (N : ℕ) (τ t : ℝ) (ht : averagingWindow T pad τ t) :
    (∀ Q ∈ ({primitiveP f φ K N τ t, primitiveB f φ K N τ t} :
        Set (Phase → Phase → ℝ)), Measurable (Function.uncurry Q) ∧
        (∀ z z', Q z z' = Q z' z) ∧
        ∀ z, Integrable (Q z) (markLaw f t) ∧
          (∫ z', Q z z' ∂markLaw f t) = 0) ∧
    ∀ z z', HasDerivAt (fun u =>
      primitiveP f φ K N τ u (φ u t z) (φ u t z'))
      (-charge N * centredScore f K t z z' + primitiveB f φ K N τ t z z') t
```

## characteristic_visit (A02, ~300 proof lines)

Route: At visit |relative position|≤Cr. Bound sup relative velocities via Gronwall; variation O(τ(r+τ|w0|)). If |w0|≥r projection on initial direction positive ≥|w0|/2, duration ≤Cr/|w0|, otherwise integrand O(r). Uniform in common speed, τ small.

Nonvacuity: smooth short datum S4 and its reference flow; a positive dyadic shell away from ε, or interface shell as constructed; small increments include zero, and true nonzero increments with norm≤cℓ. Positive τ padded, large N.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Average.lean):

```lean
theorem characteristic_visit (T pad C c Cball : ℝ) (hb : 0 < Cball) :
    ∃ Cvis τ₀ : ℝ, 0 < Cvis ∧ 0 < τ₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ t τ r : ℝ, averagingWindow T pad τ t → τ ≤ τ₀ → 0 < r → r ≤ τ →
      ∀ z z' : Phase,
        (∫ u in Icc 0 τ, (if ‖(φ (t+u) t z).1-(φ (t+u) t z').1‖ ≤ Cball*r then
          min 1 (r+‖(φ (t+u) t z).2-(φ (t+u) t z').2‖) else 0)) ≤ Cvis*r
```

## primitive_shell_bounds (A03, ~400 proof lines)

Route: Visit times weight score diff≤C min(1,r+relative speed). Sup q/r (centre projections same). Absolute row integral by transport and spatial volume r³ times force cap and τ. Symmetry supplies both rows. Use support Cr; all integrals on compact lag.

Nonvacuity: smooth short datum S4 and its reference flow; a positive dyadic shell away from ε, or interface shell as constructed; small increments include zero, and true nonzero increments with norm≤cℓ. Positive τ padded, large N.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Average.lean):

```lean
theorem primitive_shell_bounds (T pad C c Cball CK : ℝ)
    (hb : 0 < Cball) (hCK : 0 < CK) :
    ∃ B τ₀ : ℝ, 0 < B ∧ 0 < τ₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ t τ r : ℝ, averagingWindow T pad τ t → τ ≤ τ₀ → 0 < r → r ≤ τ →
      ∀ K : Pos → Pos, Continuous K → (∀ x, K (-x) = -K x) →
        (∀ x, Cball*r < ‖x‖ → K x = 0) → (∀ x, ‖K x‖ ≤ CK/r^2) →
      ∀ N : ℕ, 1 ≤ N →
      ∀ Q ∈ ({primitiveP f φ K N τ t, fun z z' => τ*primitiveB f φ K N τ t z z'} :
          Set (Phase → Phase → ℝ)),
        (∀ z z', |Q z z'| ≤ B*charge N/r) ∧
        (∀ z, Integrable (fun z' => |Q z z'|) (markLaw f t) ∧
          (∫ z', |Q z z'| ∂markLaw f t) ≤ B*charge N*τ*r)
```

## primitive_product_test (A03, ~500 proof lines)

Route: Dyadic shells r≥ε and ball ε, sum norms: NP/τ and NB sup≤C/(τε), row²≤CL/τ, op≤Cτ via Schur. GLZ P4 with m≈2 a p, strict S3 gaps; Markov e^-ap. P stronger pτ, B p. Pad τ<T neighborhood eventually.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Average.lean):

```lean
theorem primitive_product_test (δ σ T pad Cdata cdata confidence : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < confidence) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ t ∈ Icc 0 T, averagingWindow T pad (avgTau δ N) t ∧
      ∃ G : Set (Config N), SampleGood δ confidence 1 (productLaw f t N) G ∧
        ∀ Z ∈ G,
          ∀ K ∈ ({nearForce χ δ σ N,middleForce χ δ σ N} : Set (Pos → Pos)),
            |pairSum Finset.univ (primitiveP f φ K N (avgTau δ N) t) Z| ≤
              likelihoodScale δ N * avgTau δ N * (N:ℝ)^(-γ) ∧
            |pairSum Finset.univ (primitiveB f φ K N (avgTau δ N) t) Z| ≤
              likelihoodScale δ N * (N:ℝ)^(-γ)
```

## markLaw_facts (F4, ~150 proof lines)

Route: Unfold initialMeasure and productLaw; density exponential integrable positive with integral 1, finite product pi; use exact existing Part A density definitions.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Identity.lean):

```lean
theorem markLaw_facts {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) :
    ∀ t ∈ paddedWindow T pad, IsProbabilityMeasure (markLaw f t) ∧
      (∀ N : ℕ, productLaw f t N = Measure.pi (fun _ : Fin N => markLaw f t))
```

## score_velocity_cancel (F4, ~350 proof lines)

Route: At fixed x positivity converts f score=-∇v f. Integrate each coordinate by one-dimensional derivative fundamental theorem on [-R,R], boundary tends zero exponentially; integrate remaining two coordinates by Fubini dominated by exp tail. Show vector Bochner integrability first.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Identity.lean):

```lean
theorem score_velocity_cancel {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) :
    ∀ t ∈ paddedWindow T pad, ∀ x : Pos,
      Integrable (fun v : Pos => f t (x,v) • score f t (x,v)) volume ∧
      (∫ v : Pos, f t (x,v) • score f t (x,v)) = 0
```

## centredScore_facts (F4, ~350 proof lines)

Route: Odd K implies pairScore symmetric. Integrate source velocities first using score_velocity_cancel; remaining projection is score(z)·forceMean. Integral projection zero via same cancellation. Each term bounded and measurable, Fubini; finite sum counts each mark N-1 times, giving displayed exact formula including N=1.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Identity.lean):

```lean
theorem centredScore_facts {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (K : Pos → Pos)
    (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖K x‖ ≤ M) :
    ∀ t ∈ paddedWindow T pad,
      Measurable (Function.uncurry (centredScore f K t)) ∧
      (∀ z, Integrable (pairScore f K t z) (markLaw f t) ∧
        (∫ z', pairScore f K t z z' ∂markLaw f t) =
          inner ℝ (score f t z) (forceMean K f t z.1)) ∧
      (∫ z, ∫ z', pairScore f K t z z' ∂markLaw f t ∂markLaw f t) = 0 ∧
      (∀ z z', centredScore f K t z z' = centredScore f K t z' z) ∧
      (∀ z, Integrable (centredScore f K t z) (markLaw f t) ∧
        (∫ z', centredScore f K t z z' ∂markLaw f t) = 0) ∧
      (∀ {N : ℕ} (Z : Config N), 1 ≤ N →
        scoreSum f K t Z =
          (charge N * ∑ i, ∑ j ∈ Finset.Ioi i, pairScore f K t (Z i) (Z j)) -
          (1-charge N) * ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1))
```

## cutoff_mean_bias (F4, ~300 proof lines)

Route: Use local r^-2 integrability and bounds on coreForce, change variable y=x-x' and velocity integral. Difference vanishes outside ε, odd, subtract spatial density at x. Bound ∇ρ uniformly by integrating given density derivatives in v, then ∫_{r≤ε} r*r^-2 dy≤C ε². No derivative at core origin.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Identity.lean):

```lean
theorem cutoff_mean_bias (T pad C c : ℝ) :
    ∃ B : ℝ, 0 < B ∧
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
    ∀ t ∈ paddedWindow T pad, ∀ ε σ : ℝ, 0 < ε → ε ≤ 1 → 0 < σ → σ < 1 →
      ∀ x, Integrable (fun z => coreForce ε σ (x-z.1)) (markLaw f t) ∧
        ‖forceMean (coreForce ε σ) f t x-E f t x‖ ≤ B*ε^2
```

## likelihood_identity (F4, ~500 proof lines)

Route: particleLaw_density and particleFlow_facts give log F constant; score and VP material chain log f (positive). Differentiate sum, odd coreForce formula, centredScore_facts projection; multiply mean error Nε²≤1 plus q factor. Integrate uniform rate cap across t; off good set likelihood zero. N=1 same formula.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Identity.lean):

```lean
theorem likelihood_identity (δ σ T pad C c : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ B : ℝ, 0 < B ∧
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
    ∀ N : ℕ, 1 ≤ N →
      (∀ Z : Config N, likelihood δ σ f 0 Z = 0) ∧
      (∀ (Z : Config N), Z ∈ goodInitial δ σ →
        ∀ t ∈ Icc 0 T,
          HasDerivAt (fun u => likelihood δ σ f u Z)
            (likelihoodRate δ σ f t (particleFlow δ σ t Z)) t) ∧
      (∀ t ∈ Icc 0 T, ∀ Z : Config N,
        |likelihoodRate δ σ f t Z -
           scoreSum f (coreForce (coreRadius δ N) σ) t Z| ≤ B) ∧
      (∀ (Z : Config N), ∀ t ∈ Icc 0 T,
        |likelihood δ σ f t Z| ≤ B * (N:ℝ) * (coreRadius δ N)⁻¹^2 * t)
```

## outermost_test (A04, ~350 proof lines)

Route: Shell exterior r≥τ gives row L² ≤Cτ^-1/2, op≤C and sup≤Cτ^-2. GLZ moments with m=2ap; strict exponents and N₀ may depend on fixed a but leading C independent. Markov.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Outer.lean):

```lean
theorem outermost_test (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a → ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t ∈ Icc 0 T,
        productLaw f t N {Z | C*a*likelihoodScale δ N <
          |scoreSum f (outerForce χ δ σ N) t Z|} ≤
          ENNReal.ofReal (Real.exp (-a*likelihoodScale δ N))
```

## middleGrad_bounds (A05, ~550 proof lines)

Route: Middle support r≥R≫ε smooth. D_v x[lag]=O(lag), visit estimate → sup qτ/r². Row integral ∫|DK| on shell bounded; projections translated derivative onto f and score; sum logarithmic. Differentiate under integral, G second-mark centring remains exact.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Outer.lean):

```lean
theorem middleGrad_bounds (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ t ∈ Icc 0 T,
      let g := middleGrad χ δ σ N f φ t
      Measurable (Function.uncurry g) ∧
      (∀ z z', ‖g z z'‖ ≤ C*logScale N^K*charge N*avgTau δ N/(radiusR δ N)^2) ∧
      (∀ z, Integrable (g z) (markLaw f t) ∧ (∫ z', g z z' ∂markLaw f t) = 0 ∧
        Integrable (fun z' => ‖g z' z‖) (markLaw f t) ∧
        (∫ z', ‖g z z'‖ ∂markLaw f t) + (∫ z', ‖g z' z‖ ∂markLaw f t) ≤
          C*logScale N^K*charge N*(avgTau δ N)^2)
```

## middle_primitive_chain (A05, ~350 proof lines)

Route: Primitive transport material derivative, smooth middle kernel derivative genuine. Actual path derivative different from reference only velocity component; sum paired gradients, sum_k forceRow = F-E for N≥2. Finite ordered index expansion gives tripleForceError.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Outer.lean):

```lean
theorem middle_primitive_chain (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ t ∈ Icc 0 T,
      let K := middleForce χ δ σ N
      let Zt := particleFlow δ σ t Z
      HasDerivAt (fun u => pairSum Finset.univ
        (primitiveP f φ K N (avgTau δ N) u) (particleFlow δ σ u Z))
        (-scoreSum f K t Zt +
          pairSum Finset.univ (primitiveB f φ K N (avgTau δ N) t) Zt +
          tripleForceError χ δ σ f φ t Zt) t
```

## middle_near_repeated_test (A06, ~550 proof lines)

Route: Bernstein signed g row and absolute g,D rows in both directions. Disjoint tuples for small separations y=s²,τ, expected Ny + p²M ≤ O_L(Ny). Factor signed g row before abs on small force; for j=k remaining split at τ, use sup g below and abs g row above. S3 exponents.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Outer.lean):

```lean
theorem middle_near_repeated_test (δ σ T pad Cdata cdata a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G,
        let g := middleGrad χ δ σ N f φ t
        let D := forceRow δ σ f t Z
        let s2 := (scatterS δ N)^2
        |∑ i, inner ℝ
          (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), g (Z i) (Z j))
          (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ ‖(Z i).1-(Z k).1‖ ≤ s2), D i k)| +
        (∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ s2 < ‖(Z i).1-(Z j).1‖),
          |inner ℝ (g (Z i) (Z j)) (D i j)|) ≤ likelihoodScale δ N*(N:ℝ)^(-γ)
```

## middle_distinct_test (A07, ~700 proof lines)

Route: For fixed colour I sources, truncate r>s², conditional bias O(s²), variance q/s², cap 1/M; sampled δ_i≤O_L(p/M). Gram g with sup qτ³/R², row τ⁴. For j fresh conditional X centred, variance Nτ⁴ p²/M²≪p, cap pτ²/M≪1. P5 on conditioned good fibres; colour average factor 8 and bad colour fraction chosen polynomially small.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Outer.lean):

```lean
theorem middle_distinct_test (δ σ T pad Cdata cdata a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G,
        |∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
            ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j ∧
              (scatterS δ N)^2 < ‖(Z i).1-(Z k).1‖),
              inner ℝ (middleGrad χ δ σ N f φ t (Z i) (Z j)) (forceRow δ σ f t Z i k)|
            ≤ likelihoodScale δ N*(N:ℝ)^(-γ)
```

## exterior_integral (A08, ~500 proof lines)

Route: Transfer A03/A06/A07 up to stop via F5. Integrate middle chain, endpoint primitive sup o_B(p), interpolate from grid using polynomial derivative cap. Outermost confidence slices l≤Λ+/p<l+1, a=3+l: density cost e^{(l+1)p}; integrate bound C(3p+Λ+), bad length contribution o_B(p). C independent of B, choose B only after C.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Outer.lean):

```lean
theorem exterior_integral (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B →
      ∃ C_B c_B γ : ℝ, 0 < C_B ∧ 0 < c_B ∧ 0 < γ ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∃ G : Set (Config N), SampleGood δ c_B C_B (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ t ∈ Icc 0 (stopTime δ σ T B f Z),
          IntegrableOn (fun u =>
            scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x)
              u (particleFlow δ σ u Z)) (Icc 0 t) volume ∧
          |∫ u in Icc 0 t,
            scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x)
              u (particleFlow δ σ u Z)| ≤
            C_B*likelihoodScale δ N*(N:ℝ)^(-γ) +
              C*(∫ u in Icc 0 t, likelihoodEnvelope δ σ f Z u)
```

## stopTime_facts (F5, ~450 proof lines)

Route: Continuous Λ on good paths and constant zero elsewhere, measurable joint. Compact hit set with T inserted bounded below. First hit by continuity and Λ(0)=0; measurability via rational grid approximating sup on [0,r] (including equality as intersection of thresholds Bp-1/n). No use of random-time product law.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Stop.lean):

```lean
theorem stopTime_facts (δ σ T pad C c B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    (hB : 0 < B) {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    (N : ℕ) (hN : 1 ≤ N) :
    Measurable (stopTime (N := N) δ σ T B f) ∧
    (∀ Z : Config N, stopTime δ σ T B f Z ∈ Icc 0 T) ∧
    (∀ Z : Config N, ∀ t ∈ Icc 0 (stopTime δ σ T B f Z),
      likelihood δ σ f t Z ≤ B*likelihoodScale δ N) ∧
    (∀ Z : Config N, stopTime δ σ T B f Z < T →
      likelihood δ σ f (stopTime δ σ T B f Z) Z = B*likelihoodScale δ N)
```

## likelihood_transfer (F5, ~350 proof lines)

Route: Pushforward and inverse on conull good set; before stop actual density≤e^{Bp} product density on image. For all measurable A use restricted measure, inverse shows pre-stop predicate measurable. Integral gives inequality; null complements ignored.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Stop.lean):

```lean
theorem likelihood_transfer {δ σ T pad C c B : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    (hB : 0 < B) {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (A : Set (Config N)) (hA : MeasurableSet A) :
    productLaw f 0 N {Z | t ≤ stopTime δ σ T B f Z ∧ particleFlow δ σ t Z ∈ A}
      ≤ ENNReal.ofReal (Real.exp (B*likelihoodScale δ N)) * productLaw f t N A
```

## transferred_tests (F5, ~400 proof lines)

Route: Transfer at each deterministic grid point, union ≤N^K e^{-(a-B)p}. Fubini expectation of length of pre-stop bad set ≤Te^{-(a-B)p}; Markov at e^-p. Prove joint measurable via stopTime and particleFlow. Constants before f,N.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Stop.lean):

```lean
theorem transferred_tests (δ σ T pad Cdata cdata B a : ℝ) (K : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    (hB : 0 < B) (ha : B+3 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ times : Finset ℝ, (∀ t ∈ times, t ∈ Icc 0 T) → times.card ≤ N^K →
      ∀ A : Set (ℝ × Config N), MeasurableSet A →
      (∀ t ∈ Icc 0 T, productLaw f t N {Z | (t,Z) ∈ A} ≤
        ENNReal.ofReal (Real.exp (-a*likelihoodScale δ N))) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        ∀ Z ∈ G,
          (∀ t ∈ times, t ≤ stopTime δ σ T B f Z →
            (t,particleFlow δ σ t Z) ∉ A) ∧
          volume {t ∈ Icc 0 (stopTime δ σ T B f Z) |
            (t,particleFlow δ σ t Z) ∈ A} ≤
              ENNReal.ofReal (Real.exp (-likelihoodScale δ N))
```

## preStop_path_caps (F5, ~350 proof lines)

Route: Initial exp tail gives position≤N and speed tails at deterministic N^-4 mesh cost exp(-a p); transfer only before stop then use previous mesh point and cap Cε^-2 on acceleration. Good conull paths, position bound integrate speed/fixed initial; all exponents polynomial.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Stop.lean):

```lean
theorem preStop_path_caps (δ σ T pad Cdata cdata B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ t ∈ Icc 0 (stopTime δ σ T B f Z),
          ∀ i, ‖(particleFlow δ σ t Z i).2‖ ≤ C*likelihoodScale δ N ∧
            ‖(particleFlow δ σ t Z i).1‖ ≤ C*(N:ℝ)^3
```

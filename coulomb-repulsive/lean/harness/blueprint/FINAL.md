# Part D2c — Final

All declarations below are OPEN planning statements, not kernel-checked proofs. Reference to F1–F3/P1–P5 and D16 denotes the exact earlier approved statements; no extra hypothesis of T1. Estimates split into lemmas of ≤150 lines. Constants are always chosen in quantifier order, before f,N, initial labels, paths and selections. For product tests nonvacuity is the exact positive smooth datum S4 on a padded short interval (proved separately), independent marks, and sufficiently large N. For conditional geometric/price tests singleton/empty selection of a collision-free set, or separated straight reference paths with no encounters, gives appropriate bounded-data examples; selected actual-path conditions are proved from product laws. No arbitrary finite measure or default integral is used to replace probability.

## likelihood_stop_removed (E1, ~500 proof lines)

Route: Choose radialCutoff, reference flow F3, outer_integral constant C before B. Choose tuning from inner_primitive_comparison and call large_work_test on same mesh; union events. Λ bound on N^-10 deterministic mesh ≤o_B(p)+C∫(p+Λ+). F4 derivative cap allows interpolate via preceding point to stop, Gronwall B>2e^{CT} rules out first positive hit even at endpoint by strict improvement. Gives sup absolute too.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Main.lean):

```lean
theorem likelihood_stop_removed (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        MeasurableSet (likelihoodBad (N := N) δ σ T C f) ∧
        productLaw f 0 N (likelihoodBad δ σ T C f) ≤
          ENNReal.ofReal (C*Real.exp (-c*likelihoodScale δ N))
```

## entropy_likelihood_identity (E1, ~400 proof lines)

Route: F3 density version, pushforward identity, positivity on conull set, F4 bounded Λ; klDiv_withDensity_eq_integral_log from A with finite absolute integrability and probability laws. Pull density log back to initial marks, entropy finite nonnegative.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Main.lean):

```lean
theorem entropy_likelihood_identity {δ σ T pad Cdata cdata : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cdata cdata f)
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ∈ Icc 0 T,
      Integrable (likelihood δ σ f t) (productLaw f 0 N) ∧
      klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) =
        ENNReal.ofReal (∫ Z, likelihood δ σ f t Z ∂productLaw f 0 N)
```

## entropy_to_marginals (E1, ~350 proof lines)

Route: F3 equivariance exchangeable, partition floor(N/m) disjoint equal blocks plus remainder. Entropy superadditivity from A and nonnegativity remainder; finite full KL implies finite each block, then Mathlib/A Pinsker tvDist full L1 /2. No toReal infinity.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Main.lean):

```lean
theorem entropy_to_marginals {δ σ T pad Cdata cdata : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cdata cdata f)
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ∈ Icc 0 T, ∀ m : ℕ, ∀ hm₁ : 1 ≤ m, ∀ hm : m ≤ N,
      klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) < ⊤ ∧
      klDiv (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m) < ⊤ ∧
      (ENNReal.ofReal ((N/m:ℕ):ℝ)) *
        klDiv (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m) ≤
          klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) ∧
      (tvDist (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m)/2)^2 ≤
        (klDiv (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m)).toReal
```

## repulsive_main_from_plan (T2, ~450 proof lines)

Route: Use likelihood_stop_removed, entropy identity and deterministic polynomial rate cap on exceptional set ⇒ EΛ≤Cp. For finite small N enlarge constants with same cap, probability bound trivial ≥1. Divide by N, floor(N/m)≥N/(2m) for m≤N; half-TV. Obtain DensityVersion from F3, conclusion identical to Law. Restrict σ≤δ/1000 for T1. Original Law declaration remains OPEN until chief relocates proof to avoid import cycle.

Nonvacuity: smooth positive probability data S4 and its constructed reference/particle flow; positive fixed confidence, N large after constants. Deterministic grids may include zero, and the launch law is product. No nonempty-good-set assertion is obtained from choosing an empty measure.
Constants: fixed data/parameters (and fixed confidence or prescribed prefix bounds when present) precede the existential constants, then f,N and paths/lists; special B-independence and C0-independence are explicit in the statement.

Exact statement (Main.lean):

```lean
theorem repulsive_main_from_plan (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N
```

# S3 — strict powers and logarithms

Use the exact rational exponent ledger in AUDIT-TEX.md. For sums use the worst exponent, choosing half the smallest positive gap for the resulting gain; for products and quotients combine Real.rpow_add and Real.rpow_mul on N≥1. The ceiling is ≤ Cstar p+1; after N₀ the bound follows from the strict gap. For log powers use log x ≤ x^a/a on x≥1 with a=γ/(2 max(1,k)); handle 1+log N by (1+1/a)^k and choose C≥1. Finite algebra by ring, norm_num, linarith on rational affine exponents; no asymptotic assumption or variable constant. Split each conjunction into independent ≤100-line sublemmas; ~450 lines total.


## Exact Lean interfaces (D2a checkpoint)

### log_power_small

Nonvacuity / order: k=1,γ=1; C after k,γ before N.

```lean
theorem log_power_small (k : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → logScale N ^ k ≤ C * (N : ℝ) ^ γ
```

### primary_scale_gaps

Nonvacuity / order: δ=1/100; gains and C,N₀ depend on δ alone.

```lean
theorem primary_scale_gaps (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    PowerSmall (fun N => likelihoodScale δ N ^ 2 * spacingD N) (fun _ => 1) ∧
    PowerSmall (fun N => scatterS δ N ^ 2 + avgTau δ N * radiusR δ N) spacingD ∧
    PowerSmall (radiusR δ) (fun N => likelihoodScale δ N * spacingD N) ∧
    PowerSmall (fun _ => 1) (fun N => likelihoodScale δ N * avgTau δ N) ∧
    PowerSmall (fun N => likelihoodScale δ N * scatterS δ N ^ 2) (avgTau δ) ∧
    PowerSmall (fun N => avgTau δ N * spacingD N) (fun N => radiusR δ N ^ 2) ∧
    PowerSmall (fun N => coreM δ N * avgTau δ N ^ 3 + avgTau δ N ^ 4)
      (fun N => likelihoodScale δ N * spacingD N) ∧
    PowerSmall (fun N => coreM δ N * avgTau δ N + avgTau δ N ^ 2 +
      avgTau δ N ^ 3 / coreRadius δ N) (likelihoodScale δ)
```

### block_scale_gaps

Nonvacuity / order: δ=1/100,σ=δ/1000,Cstar=1; N₀ after parameters.

```lean
theorem block_scale_gaps (δ σ Cstar : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hC : 0 < Cstar) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((Nat.ceil (Cstar * likelihoodScale δ N)) : ℝ) * localLambda δ N ≤
        (N : ℝ) ^ (-δ) ∧
      localTime δ N ≤ (N : ℝ) ^ (5/12 : ℝ) ∧
      (Nat.ceil (Cstar * likelihoodScale δ N) : ℝ) ≤ localTime δ N ∧
      (N : ℝ) ^ (σ/2) ≤ (N : ℝ) ^ (δ/4)
```

### secondary_scale_gaps

Nonvacuity / order: δ=1/100; gains and C,N₀ depend on δ alone.

```lean
theorem secondary_scale_gaps (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    PowerSmall (fun N => Real.sqrt (likelihoodScale δ N * charge N * avgTau δ N ^ 3 /
      radiusR δ N ^ 2)) (fun N => likelihoodScale δ N * coreRadius δ N) ∧
    PowerSmall (fun N => likelihoodScale δ N * charge N)
      (fun N => avgTau δ N * radiusR δ N ^ 2) ∧
    PowerSmall (fun N => charge N * avgTau δ N)
      (fun N => radiusR δ N ^ 2 * coreRadius δ N) ∧
    PowerSmall (fun N => (N : ℝ) * likelihoodScale δ N * avgTau δ N ^ 4)
      (fun N => coreM δ N ^ 2) ∧
    PowerSmall (fun N => likelihoodScale δ N * avgTau δ N ^ 2) (coreM δ) ∧
    PowerSmall (fun N => spacingD N ^ 2)
      (fun N => likelihoodScale δ N * coreRadius δ N) ∧
    PowerSmall (fun N => spacingD N / likelihoodScale δ N)
      (fun N => charge N ^ 2 * spacingD N ^ 3 / coreRadius δ N ^ 5) ∧
    PowerSmall (fun N => likelihoodScale δ N ^ 2 * scatterS δ N ^ 2) (fun _ => 1) ∧
    PowerSmall (fun N => avgTau δ N * spacingD N / radiusR δ N)
      (fun N => likelihoodScale δ N * spacingD N) ∧
    PowerSmall (fun N => bumpW δ N ^ 2) blockH ∧
    PowerSmall blockH (bumpW δ) ∧ PowerSmall (scatterS δ) (bumpW δ) ∧
    PowerSmall (fun N => scatterS δ N ^ 2) (fun N => bumpW δ N * blockH N)
```

**PROVED checkpoint:** all four unchanged statements now refer to Infra/Scales/Proofs.lean. The proof normalizes true real-power expressions (including square roots, inverse and integer powers); strict gaps are solved by rational arithmetic. Sum gains use min; log bound chooses gamma/k for k>0; ceil threshold explicit via powers. See AXIOMS-S3.txt and AXIOMS-S3-helpers.txt: only standard axioms.

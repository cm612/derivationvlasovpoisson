module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import CoulombCutoff.Infra.Fluct.Sobolev
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# The central limit theorem in a separable Hilbert space (infrastructure I7)

Realises the "Hilbert space central limit theorem" used in rev3 §7 (L2307-2308: "At finitely many
times the independent summands defining `Y^♯` satisfy the Hilbert space central limit theorem by
the uniform Fourier bound"); node B.I7.2. The finite-dimensional multivariate CLT is in Mathlib
(`tendstoInDistribution_inv_sqrt_smul_sum_sub`, used for rev4 Remark 7; B.I7.5 is superseded,
DECISIONS 2026-12-17); the Hilbert-space version is not.

Lean form, in Mathlib terms: for a real separable Hilbert space `H` (Borel `σ`-algebra) and
i.i.d. centred square-integrable `X_k : Ω → H`, the laws of `n^{-1/2} ∑_{k<n} X_k` converge
weakly (`TendstoInDistribution`, with limit variable `id` on `(H, γ)`) to a Gaussian measure `γ`
(`ProbabilityTheory.IsGaussian`) on `H` with mean `0` and the covariance of `X_0`
(`covarianceBilin`). The limit is produced, not given.

Also stated: `H^{-r}(ℝ⁶)` (`HNeg r`, B.I7.1) is separable, so the theorem applies to it (as a real
Hilbert space by restriction of scalars; the `MeasurableSpace` instance of `HNeg r` is the Borel
one, `hNegMeasurableSpace` below).

Differs from the paper: the paper cites the theorem without statement; the covariance of the limit
is the covariance of the summand (`covarianceBilin`), which is how the paper identifies it.

Finite products (G50): the application in §7 is to the vector `(𝒴_N(t))_{t ∈ I}` in `I → H^{-r}`,
which carries the sup norm (the product structure used by `restrictTimes` in `convergence_in_law_C`
and by `fluct_clt_fidi`), not an inner product; and `H^{-r}` is a complex Hilbert space. The bridge
`hilbert_clt_pi` states the theorem directly on `ι → H` (`ι` finite, sup norm) for a Hilbert space
`H` over `𝕜 = ℝ` or `ℂ`: `ι → H` is linearly homeomorphic (`PiLp.continuousLinearEquiv`) to
`PiLp 2 (fun _ => H)`, a real Hilbert space for `re ⟪·,·⟫` (`InnerProductSpace.rclikeToReal`), and
convergence in distribution, Gaussianity, the mean and the covariance (`covarianceBilinDual`, on
the dual, which needs no inner product) transfer along a continuous linear equivalence.
`hNeg_separableSpace` is registered as an instance, so that `I → HNeg r` is a Borel space.

Main declarations: `hilbert_clt`, `hNeg_separableSpace`, `hilbert_clt_pi`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Filter Topology

/-- The Borel `σ`-algebra of `H^{-r}(ℝ⁶)` (Mathlib has no instance; B.I7.2). -/
noncomputable instance hNegMeasurableSpace (r : ℝ) : MeasurableSpace (HNeg r) := borel _

instance hNegBorelSpace (r : ℝ) : BorelSpace (HNeg r) := ⟨rfl⟩

/-- `H^{-r}(ℝ⁶)` (Fourier side, `L²((1 + |ξ|²)^{-r} dξ)`) is separable (B.I7.2). -/
theorem hNeg_separableSpace (r : ℝ) : TopologicalSpace.SeparableSpace (HNeg r) := by
  have h2 : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have h1 : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have hs : SFinite (hNegWeight r) := by unfold hNegWeight; infer_instance
  have : SecondCountableTopology (HNeg r) := by
    unfold HNeg
    infer_instance
  infer_instance

/-- `H^{-r}(ℝ⁶)` is separable, as an instance (B.I7.2, G50; from `hNeg_separableSpace`). -/
instance hNeg_separableSpace_inst (r : ℝ) : TopologicalSpace.SeparableSpace (HNeg r) :=
  hNeg_separableSpace r

/-- **Central limit theorem in a separable Hilbert space** (rev3 L2307-2308; B.I7.2): for `X_k`
independent, identically distributed, centred and square-integrable with values in a separable
real Hilbert space `H`, there is a Gaussian probability measure `γ` on `H` with mean `0` and the covariance of
`X_0` such that `n^{-1/2} ∑_{k<n} X_k` converges in distribution to `γ`. -/
theorem hilbert_clt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → H} (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) :
    ∃ γ : ProbabilityMeasure H, IsGaussian (γ : Measure H) ∧ (∫ x, x ∂(γ : Measure H) = 0) ∧
      covarianceBilin (γ : Measure H) = covarianceBilin (P.map (X 0)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : Ω) => (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop
        (id : H → H) (fun _ => P) (γ : Measure H) := by
  sorry

/-- **Central limit theorem in a finite product of Hilbert spaces with the sup norm** (rev3
L2307-2308; B.I7.2, G50): for `H` a separable Hilbert space over `𝕜 ∈ {ℝ, ℂ}` (`RCLike`), `ι`
finite and `X_k : Ω → (ι → H)` independent, identically distributed, centred and
square-integrable, there is a Gaussian probability measure `γ` on `ι → H` with mean `0` and the
covariance of `X_0` (on the dual) such that `n^{-1/2} ∑_{k<n} X_k` converges in distribution to
`γ`. Bridge to `hilbert_clt` through `PiLp 2 (fun _ => H)` (module docstring). -/
theorem hilbert_clt_pi {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → (ι → H)} (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) :
    ∃ γ : ProbabilityMeasure (ι → H), IsGaussian (γ : Measure (ι → H)) ∧
      (∫ x, x ∂(γ : Measure (ι → H)) = 0) ∧
      covarianceBilinDual (γ : Measure (ι → H)) = covarianceBilinDual (P.map (X 0)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : Ω) => (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop
        (id : (ι → H) → (ι → H)) (fun _ => P) (γ : Measure (ι → H)) := by
  sorry

end CoulombCutoff

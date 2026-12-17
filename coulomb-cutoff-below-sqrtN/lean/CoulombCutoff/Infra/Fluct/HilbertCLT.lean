module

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

Main declarations: `hilbert_clt`, `hNeg_separableSpace`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Filter Topology

/-- The Borel `σ`-algebra of `H^{-r}(ℝ⁶)` (Mathlib has no instance; B.I7.2). -/
noncomputable instance hNegMeasurableSpace (r : ℝ) : MeasurableSpace (HNeg r) := borel _

instance hNegBorelSpace (r : ℝ) : BorelSpace (HNeg r) := ⟨rfl⟩

/-- `H^{-r}(ℝ⁶)` (Fourier side, `L²((1 + |ξ|²)^{-r} dξ)`) is separable (B.I7.2). -/
theorem hNeg_separableSpace (r : ℝ) : TopologicalSpace.SeparableSpace (HNeg r) := by
  sorry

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

end CoulombCutoff

module

public import RieszChaos.Soft.GaussianDefs
public import RieszChaos.ProofsB.SoftGaussianLimitProof
public import RieszChaos.ProofsB.SoftGaussianLimitUnique

/-! # Existence and uniqueness of the Gaussian limit model for `theo:soft` (B19, TeX 3020–3039)

The definitions are in `Soft/GaussianDefs.lean`; proof files import that file only. -/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace RieszChaos

/-- **Existence of the Gaussian limit model.**  Under `SoftSetup`, for every
`0 < T ≤ T0` and `0 < M`, independent standard Brownian motions and continuous
paths `t ↦ B(2β(t))` and `u ↦ κ u + B̃(2κ u)` exist on a probability space.
The proof uses the product Wiener space and `continuousOn_softBeta`. -/
theorem exists_softGaussianLimit {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {T M : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hMpos : 0 < M) :
    Nonempty (SoftGaussianLimit (softBeta f) (softKappa f) T M) := by
  apply ProofsB.nonempty_softGaussianLimit_of_continuousOn ?_ hTpos hMpos
  exact (continuousOn_softBeta h.limiting.toSoftProfileCoulomb).mono
    (fun t ht => ⟨ht.1, ht.2.trans hT⟩)

/-- **Uniqueness of the Gaussian limit law.**  Any two models
`SoftGaussianLimit β κ T M` have the same law on
`C([0,T],ℝ) × C([0,M],ℝ)`: their tagged-time finite-dimensional distributions
agree, and these determine the law on continuous paths. -/
theorem softGaussianLimit_measure_unique {β : ℝ → ℝ} {κ T M : ℝ}
    (L₁ L₂ : SoftGaussianLimit β κ T M) :
    softGaussianLaw L₁ = softGaussianLaw L₂ :=
  ProofsB.softGaussianLimit_measure_unique L₁ L₂

end RieszChaos

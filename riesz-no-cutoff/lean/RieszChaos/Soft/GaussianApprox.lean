module

public import RieszChaos.Soft.GaussianDefs

/-! # Existence and uniqueness of the Gaussian limit model for `theo:soft` (B19, TeX 3020–3039)

The definitions are in `Soft/GaussianDefs.lean`; proof files import that file only. -/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace RieszChaos

/-- **OPEN analytic node (existence of the Gaussian limit model).**  Under
`SoftSetup`, for every `0 < T ≤ T0` and `0 < M`, independent standard
Brownian motions and continuous modifications of `t ↦ B(2β(t))` and
`u ↦ κ u + B̃(2κ u)` exist on a probability space.  The proof combines
`continuousOn_softBeta`, `SoftSetup.softBeta_nonneg`,
`SoftSetup.softKappa_nonneg`, Kolmogorov extension for the finite-dimensional
Brownian family and the Kolmogorov continuity theorem (Mathlib
`Probability.Process.Kolmogorov`), and then takes a product of two copies
for independence.  It is not proved here. -/
theorem exists_softGaussianLimit {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {T M : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hMpos : 0 < M) :
    Nonempty (SoftGaussianLimit (softBeta f) (softKappa f) T M) := by
  sorry

/-- **OPEN analytic node (uniqueness of the Gaussian limit law).**  Any two
models `SoftGaussianLimit β κ T M` have the same law on
`C([0,T],ℝ) × C([0,M],ℝ)`: finite-dimensional distributions on dense
rational times determine the law of a continuous path, and independent
Brownian motions have uniquely determined joint finite-dimensional
distributions with covariances `2β(min t t')`, `2κ min u u'`.  It is not
proved here. -/
theorem softGaussianLimit_measure_unique {β : ℝ → ℝ} {κ T M : ℝ}
    (L₁ L₂ : SoftGaussianLimit β κ T M) :
    softGaussianLaw L₁ = softGaussianLaw L₂ := by
  sorry

end RieszChaos

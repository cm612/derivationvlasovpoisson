module

public import RieszChaos.Soft.Trajectory
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Gaussian limit models for `theo:soft` (B19, TeX 3020–3039)

This module defines the limiting Gaussian pair of Theorem 19: two independent
standard Brownian motions `B`, `B̃` on a probability space together with
continuous paths in `C([0,T],ℝ) × C([0,M],ℝ)` which are almost surely

* `t ↦ B(2β(t))` on `0 ≤ t ≤ T`,
* `u ↦ κ u + B̃(2κ u)` on `0 ≤ u ≤ M`.

The structure `SoftGaussianLimit` carries the probability space, both
Brownian motions, their independence, the continuous-path random variables,
measurability of the pair, and the a.e. path identities.  The theorem
`theorem_soft` quantifies over all such models, so no Brownian space or
continuous modification is chosen silently.  Existence of a model
(`exists_softGaussianLimit`) and uniqueness of its law
(`softGaussianLimit_measure_unique`) are explicit open nodes; they use
continuity of `β` (`continuousOn_softBeta`) and the standard Kolmogorov
extension/continuity construction of independent Brownian motions.

Degenerate parameters are respected: `t ↦ B(Real.toNNReal (2 β t))` and
`u ↦ B̃(Real.toNNReal (2 κ u))` are total continuous paths; on `[0,T]` and
`[0,M]` with `β,κ ≥ 0` the `Real.toNNReal` is the identity.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace RieszChaos

/-- Finite-dimensional independence of two processes `B, B̃ : ℝ≥0 → Ω → ℝ`:
for every pair of finite time sets `I, J`, the restricted finite-dimensional
random vectors are independent under `μ`.  This is the standard
finite-dimensional meaning of independence of two Brownian motions and
avoids choosing a product-measurable structure on all of `ℝ≥0 → ℝ`. -/
def softIndependentBrownian {Ω : Type} {mΩ : MeasurableSpace Ω}
    (B Btilde : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ I J : Finset ℝ≥0,
    @IndepFun Ω (↥I → ℝ) (↥J → ℝ) mΩ inferInstance inferInstance
      (fun ω => I.restrict (fun t => B t ω))
      (fun ω => J.restrict (fun t => Btilde t ω)) μ

/-- A probability-space model for the joint Gaussian limit of Theorem 19
(TeX 3023–3027): independent standard Brownian motions `B`, `B̃` and
continuous paths realizing `B(2β(t))` and `κ u + B̃(2κ u)` almost surely. -/
structure SoftGaussianLimit (β : ℝ → ℝ) (κ T M : ℝ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  μ : Measure Ω
  prob : @IsProbabilityMeasure Ω mΩ μ
  B : ℝ≥0 → Ω → ℝ
  Btilde : ℝ≥0 → Ω → ℝ
  brownian_B : @IsBrownianReal Ω mΩ B μ
  brownian_Btilde : @IsBrownianReal Ω mΩ Btilde μ
  independent : @softIndependentBrownian Ω mΩ B Btilde μ
  pathFirst : Ω → C(softTimeInterval T, ℝ)
  pathSecond : Ω → C(softTimeInterval M, ℝ)
  measurable_pair :
    @Measurable Ω (C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ))
      mΩ inferInstance (fun ω => (pathFirst ω, pathSecond ω))
  ae_pathFirst : ∀ᵐ ω ∂μ, ∀ t : softTimeInterval T,
    pathFirst ω t = B (Real.toNNReal (2 * β t.1)) ω
  ae_pathSecond : ∀ᵐ ω ∂μ, ∀ u : softTimeInterval M,
    pathSecond ω u = κ * u.1 + Btilde (Real.toNNReal (2 * κ * u.1)) ω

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

/-- The pair of continuous paths attached to a Gaussian limit model. -/
noncomputable def softGaussianPair {β : ℝ → ℝ} {κ T M : ℝ}
    (L : SoftGaussianLimit β κ T M) (ω : L.Ω) :
    C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ) :=
  (L.pathFirst ω, L.pathSecond ω)

/-- The law of the Gaussian limit pair on
`C([0,T],ℝ) × C([0,M],ℝ)`. -/
noncomputable def softGaussianLaw {β : ℝ → ℝ} {κ T M : ℝ}
    (L : SoftGaussianLimit β κ T M) :
    Measure (C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ)) := by
  letI : MeasurableSpace L.Ω := L.mΩ
  exact L.μ.map (softGaussianPair L)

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

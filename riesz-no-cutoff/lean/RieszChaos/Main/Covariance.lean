module

public import RieszChaos.ProofsB.VarSup.LossStrict
public import RieszChaos.Main.TheoremProcess
public import RieszChaos.Main.CentredSigma
public import RieszChaos.ProofsB.EqUClosing
public import RieszChaos.Infra.Gaussian
public import RieszChaos.Infra.Schatten
public import RieszChaos.Infra.TV
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Centred covariance and Gaussian laws for `theo:main`

This module defines the centred operator and Gaussian-law layer of
`Coulomb-subcritical-rev1.tex`, TeX 130–194.  `Sigma_t` is `U_t U_t^*` and is
restricted to `L²₀(f_0)` using the average-preservation fields of
`LinearisedData`.  `centredCovariance` is `I + (k/N)(Sigma_t - I)`.
`CountableCentredBasis` records an orthonormal basis of the actual closed
zero-average subspace, and `gaussianLaw` chooses the corresponding coordinate
law through the proved Kolmogorov-extension theorem.  `mainTVError` is the
absolute difference in `eq:TV` between the particle-marginal distance and the
Gaussian covariance-shift distance.

The definitions of `centredSigmaOperator` and of the centred basis are in `Main/CentredSigma.lean`.
`sigma_sub_one_hilbertSchmidt` is proved (`ProofsB/EqUClosing.lean`).  Open node: `strict_loss_of_independence`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal

set_option linter.style.haveILetI false

namespace RieszChaos

universe u

variable {X : Type u} [MeasurableSpace X]

/-- `Sigma_t - I` is Hilbert–Schmidt on the centred space under the
assumptions of `theo:main` (TeX 140–146). -/
theorem sigma_sub_one_hilbertSchmidt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) :=
  ProofsB.sigma_closed hα1 hαmax hbase hstrong D t ht

/-- Strict loss of independence at every positive time in `(0,T]`
(TeX 152–154, 734–825): `Sigma_t ≠ I` under the assumptions of
`theo:main`. -/
theorem strict_loss_of_independence {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    centredSigmaOperator D t (mem_profileTimeInterval_of_mem_processTimeInterval ⟨ht.1.le, ht.2⟩) ≠ 1 := by
  exact ProofsB.varSup_strict_loss_of_independence hα1 hαmax hbase hstrong D ht

/-- The Gaussian law `N_C` on the countable product of real lines, with mean
zero and covariance `C` in the coordinates of the chosen centred basis
(TeX 132–138).  The covariance proof `hC` is explicit so the law can be
chosen through `exists_gaussianCoordinateLaw`. -/
noncomputable def gaussianLaw {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (B : CountableCentredBasis μ)
    (C : centredL2 μ →L[ℝ] centredL2 μ) (hC : IsCovarianceOperator C) :
    Measure (ℕ → ℝ) :=
  Classical.choose (exists_gaussianCoordinateLaw B.b B.orthonormal C hC)

/-- The chosen Gaussian coordinate law satisfies `GaussianCoordinateLaw`
(TeX 132–138). -/
theorem gaussianLaw_spec {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (B : CountableCentredBasis μ)
    (C : centredL2 μ →L[ℝ] centredL2 μ) (hC : IsCovarianceOperator C) :
    GaussianCoordinateLaw B.b C (gaussianLaw B C hC) :=
  Classical.choose_spec (exists_gaussianCoordinateLaw B.b B.orthonormal C hC)

/-- The standard normal coordinate law `N_I` on `ℕ → ℝ` (TeX 132–138). -/
noncomputable def gaussianIdentityLaw {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (B : CountableCentredBasis μ) :
    Measure (ℕ → ℝ) :=
  gaussianLaw B (ContinuousLinearMap.id ℝ (centredL2 μ)) isCovarianceOperator_id

/-- The Gaussian total-variation distance `‖N_C - N_I‖_TV` in the paper's
normalisation (TeX 146–151). -/
noncomputable def covarianceDistance {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (B : CountableCentredBasis μ)
    (C : centredL2 μ →L[ℝ] centredL2 μ) (hC : IsCovarianceOperator C) : ℝ :=
  tvDistPaper (gaussianLaw B C hC) (gaussianIdentityLaw B)

/-- The absolute difference in `eq:TV` between the particle-marginal TV
distance and the Gaussian covariance-shift distance (TeX 146–151). -/
noncomputable def mainTVError {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact |tvDistPaper (marginalLaw S (f 0) t k hk) (productLaw f t k) -
    covarianceDistance B (centredCovariance D k hk t ht)
      (isCovarianceOperator_scaledSigma D k hk t ht)|

end RieszChaos

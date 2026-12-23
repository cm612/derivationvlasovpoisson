module

public import RieszChaos.Main.TheoremProcess
public import RieszChaos.Infra.Gaussian
public import RieszChaos.Infra.Schatten
public import RieszChaos.Infra.TV
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Analysis.InnerProductSpace.Adjoint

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

Open nodes: `exists_countableCentredBasis` (existence of a countable centred
Hilbert basis), `isCovarianceOperator_scaledSigma` (positivity of the scaled
covariance), `sigma_sub_one_hilbertSchmidt` (the Hilbert–Schmidt assertion of
`theo:main`), and `strict_loss_of_independence` (non-triviality at positive
time).  These are paper assertions, not hidden hypotheses of the distance
functional or the Gaussian-law construction.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos

universe u

variable {X : Type u} [MeasurableSpace X]

/-- Restrict a bounded operator to the closed zero-average subspace, using a
proof that it preserves the average (TeX 132–138, 168–180). -/
noncomputable def centredRestriction {μ : Measure X} [IsFiniteMeasure μ]
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hA : ∀ x, integralCLM₂ μ (A x) = integralCLM₂ μ x) :
    centredL2 μ →L[ℝ] centredL2 μ :=
  A.restrict (p := centredL2 μ) (q := centredL2 μ) (fun x hx => by
    rw [mem_centredL2_iff] at hx ⊢
    rw [← integralCLM₂_apply, hA x, integralCLM₂_apply, hx])

/-- `Sigma_t = U_t U_t^*` preserves the average, by the two propagator
average-preservation fields (TeX 168–194). -/
lemma average_sigma {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    integralCLM₂ (vlasovMeasure f 0) (Sigma_t D.Ufam t x) = integralCLM₂ (vlasovMeasure f 0) x := by
  unfold Sigma_t U_t
  simp only [ContinuousLinearMap.comp_apply]
  exact (D.preserves_average t ht (((D.Ufam t 0)†) x)).trans
    (D.adjoint_preserves_average t ht x)

/-- `Sigma_t` restricted to the zero-average Hilbert space `L²₀(f_0)`
(TeX 140–146, 168–194). -/
noncomputable def centredSigmaOperator {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0) := by
  letI := D.finiteMeasure
  exact centredRestriction (Sigma_t D.Ufam t) (average_sigma D ht)

/-- The covariance `I + (k/N)(Sigma_t - I)` on the centred Hilbert space
(TeX 146–151).  The hypothesis `hk : k ≤ N` gives `0 ≤ k/N ≤ 1`. -/
noncomputable def centredCovariance {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (k : ℕ) (_hk : k ≤ N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0) := by
  letI := D.finiteMeasure
  exact (1 : centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0)) +
    ((k : ℝ) / (N : ℝ)) • (centredSigmaOperator D t ht - 1)

/-- A countable orthonormal basis of the actual zero-average Hilbert space
`L²₀(μ)` (TeX 132–138).  The closure condition makes this a Hilbert basis,
not merely an orthonormal list. -/
structure CountableCentredBasis {X : Type u} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] where
  /-- Basis vectors in `L²₀(μ)` (TeX 132–138). -/
  b : ℕ → centredL2 μ
  /-- The basis is orthonormal (TeX 132–138). -/
  orthonormal : Orthonormal ℝ b
  /-- The span of the basis vectors is dense (TeX 132–138). -/
  dense : ⊤ ≤ Submodule.topologicalClosure (Submodule.span ℝ (Set.range b))

/-- Existence of a countable orthonormal basis of `L²₀(f_0)` under
`eq:base` (TeX 106–114, 132–138).  The positive continuous density gives a
separable infinite-dimensional centred Hilbert space, so a basis indexed by
`ℕ` exists.  This is a separate separability/basis proof node, not an
implicit basis hypothesis of the Gaussian law. -/
theorem exists_countableCentredBasis {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := isProbabilityMeasure_vlasovMeasure_zero hbase
      infer_instance
    Nonempty (CountableCentredBasis (vlasovMeasure f 0)) := by
  sorry

/-- The chosen countable orthonormal basis of `L²₀(f_0)` under `eq:base`
(TeX 132–138). -/
noncomputable def chosenCentredBasis {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := isProbabilityMeasure_vlasovMeasure_zero hbase
      infer_instance
    CountableCentredBasis (vlasovMeasure f 0) :=
  Classical.choice (exists_countableCentredBasis hbase)

/-- Positivity of `I + (k/N)(Sigma_t - I)` for `k ≤ N` (TeX 146–151 and
184–194).  This is the covariance well-formedness proof for the Gaussian
expression in `eq:TV`. -/
theorem isCovarianceOperator_scaledSigma {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (k : ℕ) (_hk : k ≤ N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    IsCovarianceOperator (centredCovariance D k _hk t ht) := by
  sorry

/-- `Sigma_t - I` is Hilbert–Schmidt on the centred space under the
assumptions of `theo:main` (TeX 140–146). -/
theorem sigma_sub_one_hilbertSchmidt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) := by
  sorry

/-- Strict loss of independence at every positive time in `(0,T]`
(TeX 152–154, 734–825): `Sigma_t ≠ I` under the assumptions of
`theo:main`. -/
theorem strict_loss_of_independence {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    centredSigmaOperator D t (mem_profileTimeInterval_of_mem_processTimeInterval ⟨ht.1.le, ht.2⟩) ≠ 1 := by
  sorry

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
    (hbase : BaseProfile α T f) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact |tvDistPaper (marginalLaw S (f 0) t k hk) (productLaw f t k) -
    covarianceDistance (chosenCentredBasis hbase)
      (centredCovariance D k hk t ht)
      (isCovarianceOperator_scaledSigma D k hk t ht)|

end RieszChaos

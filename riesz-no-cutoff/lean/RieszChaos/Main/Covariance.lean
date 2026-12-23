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
Hilbert basis), `sigma_sub_one_hilbertSchmidt` (the Hilbert–Schmidt assertion
of `theo:main`), and `strict_loss_of_independence` (non-triviality at positive
time). Scaled-covariance positivity is proved. These are paper assertions,
not hidden hypotheses of the distance functional or the Gaussian-law
construction.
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

/-- Positivity of `I + (k/N)(Sigma_t - I)` for `k ≤ N` (TeX 146–151 and
184–194).  Its quadratic form is the convex combination
`(1-k/N) ‖x‖² + (k/N) ‖U_t^*x‖²`; this also covers `N = 0`. -/
theorem isCovarianceOperator_scaledSigma {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    IsCovarianceOperator (centredCovariance D k hk t ht) := by
  letI := D.finiteMeasure
  let c : ℝ := (k : ℝ) / (N : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    by_cases hN : N = 0
    · simp [c, hN]
    · have hNpos : (0 : ℝ) < (N : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      exact (div_le_one hNpos).2 (by exact_mod_cast hk)
  have hUS : IsSelfAdjoint (Sigma_t D.Ufam t) := by
    rw [isSelfAdjoint_iff_adjoint_eq]
    simp [Sigma_t, U_t]
  have hCS : IsSelfAdjoint (centredSigmaOperator D t ht) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hUS ⊢
    intro x y
    exact hUS (x : Lp ℝ 2 (vlasovMeasure f 0)) (y : Lp ℝ 2 (vlasovMeasure f 0))
  have hsigma (x : centredL2 (vlasovMeasure f 0)) :
      ⟪centredSigmaOperator D t ht x, x⟫_ℝ =
        ‖((D.Ufam t 0)†) (x : Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2 := by
    change ⟪(D.Ufam t 0) (((D.Ufam t 0)†) (x : Lp ℝ 2 (vlasovMeasure f 0))),
      (x : Lp ℝ 2 (vlasovMeasure f 0))⟫_ℝ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  constructor
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hCS ⊢
    intro x y
    have h := hCS x y
    change ⟪centredSigmaOperator D t ht x, y⟫_ℝ =
      ⟪x, centredSigmaOperator D t ht y⟫_ℝ at h
    change ⟪x + ((k : ℝ) / (N : ℝ)) • (centredSigmaOperator D t ht x - x), y⟫_ℝ =
      ⟪x, y + ((k : ℝ) / (N : ℝ)) • (centredSigmaOperator D t ht y - y)⟫_ℝ
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [h]
  · intro x
    have hcov : ⟪centredCovariance D k hk t ht x, x⟫_ℝ =
        (1 - c) * ‖x‖ ^ 2 +
          c * ‖((D.Ufam t 0)†) (x : Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2 := by
      change ⟪x + ((k : ℝ) / (N : ℝ)) • (centredSigmaOperator D t ht x - x), x⟫_ℝ = _
      rw [inner_add_left, inner_smul_left, inner_sub_left, hsigma,
        real_inner_self_eq_norm_sq]
      simp only [starRingEnd_apply, star_trivial]
      change _ = (1 - (k : ℝ) / (N : ℝ)) * ‖x‖ ^ 2 +
        (k : ℝ) / (N : ℝ) * ‖((D.Ufam t 0)†) (x : Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2
      ring
    rw [hcov]
    have hx : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hUx : 0 ≤ ‖((D.Ufam t 0)†) (x : Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2 := sq_nonneg _
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hc1) hx) (mul_nonneg hc0 hUx)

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

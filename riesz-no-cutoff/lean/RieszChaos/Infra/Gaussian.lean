module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Probability.ProductMeasure

/-!
# Gaussian coordinate laws on the countable product of real lines

Gaussian-law layer for `Coulomb-subcritical-rev1.tex` (TeX 130–138).

The paper writes `𝒩_C` for the Gaussian law in the coordinates of an orthonormal
basis of `HH := L²₀(f_in)`, with mean zero and covariance `C` (TeX 132–137), and
works on the countable product of real lines because white noise does not take
values in `HH` (TeX 135–137).

What this module implements:

* `IsCovarianceOperator C`: the operator predicate for a bounded self-adjoint
  covariance operator on a real Hilbert space `H`, with nonnegative quadratic
  form (so the finite covariance matrices are positive semidefinite)
  (TeX 132–137).
* `covMatrix b C I`: the finite covariance matrix
  `(i, j) ↦ ⟪C (b i), b j⟫_ℝ` on a finite coordinate set `I : Finset ℕ`, with
  the empty set giving the well-formed `n = 0` case (TeX 132–137).
* `GaussianCoordinateLaw b C ν`: a probability measure `ν` on `ℕ → ℝ` is the
  Gaussian coordinate law with covariance `C` when, for every finite
  coordinate set `J : Finset ℕ`, the law of the finite coordinate map
  `ω ↦ (ω i)_{i ∈ J}` is exactly Mathlib's
  `multivariateGaussian 0 (covMatrix b C J)` transported to `J → ℝ`
  (TeX 132–137).  The mean-zero parameter and the explicit covariance entries
  are visible in the definition; `GaussianCoordinateLaw.integral_coordinate_eq_zero`
  and `GaussianCoordinateLaw.covariance_coordinate_eq` expose them as lemmas.
* `exists_gaussianCoordinateLaw`: existence of such a coordinate law on
  `ℕ → ℝ` for every orthonormal coordinate family `b : ℕ → H` and every
  covariance operator `C`; the proof uses Mathlib's Kolmogorov extension
  theorem `projectiveLimit` (TeX 132–137).  No measure is chosen without this
  existence proof.
* `stdNormalProduct`: the independent standard-normal product measure on
  `ℕ → ℝ`.  `gaussianCoordinateLaw_id` proves that identity covariance
  `C = I` gives independent standard normal coordinates for orthonormal `b`
  (TeX 132–137).

Relation to the paper's basis-indexed formulation.  The paper takes
`HH := L²₀(f_in)` and indexes the Gaussian law by an orthonormal basis of `HH`.
Here the statement is generic over an arbitrary real Hilbert space `H` (a
complete real inner product space) and an orthonormal family `b : ℕ → H`; no
`L²₀` construction is imported or assumed, so the centred-space module is
independent.  If `b` is only an orthonormal family rather than a Hilbert basis,
the finite-coordinate law is still the same cylinder law (finite-dimensional
distributions along `b` do not require choosing an extension to a basis); when
`H = HH` and `b` is a Hilbert basis this is exactly the paper's `𝒩_C`.  The
covariance operator is taken bounded and self-adjoint positive; no
Hilbert–Schmidt or trace-class hypothesis is needed for the coordinate law.
White noise remains on the countable product `ℕ → ℝ`, never on `H` (TeX
135–137).

Not defined in this module: the centred Gaussian quadratic form `I₂(A)` and
the trace-log functional (TeX 184–194), and the isonormal process; those belong
to separate modules.  All declarations use only standard axioms.

Open proof nodes (`sorry`): none.  The only existence statement,
`exists_gaussianCoordinateLaw`, is proved from Mathlib's Kolmogorov extension
theorem; there are no hidden existence or covariance assumptions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProduct InnerProductSpace

noncomputable section

namespace RieszChaos

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded self-adjoint covariance operator on a real Hilbert space: a bounded
linear map that is self-adjoint and has nonnegative quadratic form. (TeX 132–137.) -/
structure IsCovarianceOperator (C : H →L[ℝ] H) : Prop where
  /-- The covariance operator is self-adjoint. (TeX 132–137.) -/
  isSelfAdjoint : IsSelfAdjoint C
  /-- The covariance operator has nonnegative quadratic form. (TeX 132–137.) -/
  nonneg : ∀ x : H, 0 ≤ ⟪C x, x⟫_ℝ

/-- A covariance operator is a positive operator in Mathlib's sense.
(TeX 132–137.) -/
lemma IsCovarianceOperator.isPositive {C : H →L[ℝ] H} (hC : IsCovarianceOperator C) :
    C.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  exact ⟨hC.isSelfAdjoint, fun x => by simpa using hC.nonneg x⟩

/-- The identity operator is a bounded self-adjoint positive covariance operator.
(TeX 132–137.) -/
lemma isCovarianceOperator_id : IsCovarianceOperator (ContinuousLinearMap.id ℝ H) where
  isSelfAdjoint := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp
  nonneg x := by simp

/-- The zero operator is a bounded self-adjoint positive covariance operator.
(TeX 132–137.) -/
lemma isCovarianceOperator_zero : IsCovarianceOperator (0 : H →L[ℝ] H) where
  isSelfAdjoint := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp
  nonneg x := by simp

/-- Identity and zero are non-vacuous examples of `IsCovarianceOperator`
(TeX 132–137). -/
theorem exists_isCovarianceOperator :
    ∃ C : H →L[ℝ] H, IsCovarianceOperator C :=
  ⟨ContinuousLinearMap.id ℝ H, isCovarianceOperator_id⟩

/-- The covariance matrix of the coordinates `b i` for a finite set `I ⊆ ℕ`,
with entries `⟪C (b i), b j⟫_ℝ`. (TeX 132–137.) -/
def covMatrix (b : ℕ → H) (C : H →L[ℝ] H) (I : Finset ℕ) : Matrix I I ℝ :=
  fun i j => ⟪C (b (i : ℕ)), b (j : ℕ)⟫_ℝ

omit [CompleteSpace H] in
/-- The covariance matrix on the empty finite coordinate set is the unique empty
matrix; this is the `n = 0` well-formedness case. (TeX 132–137.) -/
lemma covMatrix_empty (b : ℕ → H) (C : H →L[ℝ] H) :
    covMatrix b C (∅ : Finset ℕ) = 0 := by
  ext i
  exact (Finset.notMem_empty (i : ℕ) i.2).elim

omit [CompleteSpace H] in
/-- Restricting the finite covariance matrix along `J ⊆ I` gives the matrix of
the subfamily `J`. (TeX 132–137.) -/
lemma covMatrix_submatrix (b : ℕ → H) (C : H →L[ℝ] H) {I J : Finset ℕ} (hJI : J ⊆ I) :
    (covMatrix b C I).submatrix (fun i : J => ⟨i.val, hJI i.property⟩)
      (fun j : J => ⟨j.val, hJI j.property⟩) = covMatrix b C J := by
  rfl

/-- A positive self-adjoint covariance operator has positive semidefinite finite
coordinate covariance matrices `(i, j) ↦ ⟪C (b i), b j⟫`. (TeX 132–137.) -/
lemma covMatrix_posSemidef (b : ℕ → H) (C : H →L[ℝ] H) (hC : IsCovarianceOperator C)
    (I : Finset ℕ) : (covMatrix b C I).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, covMatrix, star_trivial]
    have hs : ⟪C (b (j : ℕ)), b (i : ℕ)⟫_ℝ = ⟪b (j : ℕ), C (b (i : ℕ))⟫_ℝ :=
      hC.isSelfAdjoint.isSymmetric _ _
    rw [hs, real_inner_comm]
  · intro x
    simp only [star_trivial]
    simp only [dotProduct, Matrix.mulVec]
    have hmul : (∑ i : I, x i * ∑ j : I, covMatrix b C I i j * x j)
        = ∑ i : I, ∑ j : I, x i * (⟪C (b (i : ℕ)), b (j : ℕ)⟫_ℝ * x j) := by
      simp [covMatrix, Finset.mul_sum]
    rw [hmul]
    have hinner : (∑ i : I, ∑ j : I, x i * (⟪C (b (i : ℕ)), b (j : ℕ)⟫_ℝ * x j))
        = ⟪∑ i : I, x i • C (b (i : ℕ)), ∑ j : I, x j • b (j : ℕ)⟫_ℝ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hinner]
    have hCsum : (∑ i : I, x i • C (b (i : ℕ))) = C (∑ j : I, x j • b (j : ℕ)) := by
      rw [map_sum]
      simp [map_smul]
    rw [hCsum]
    simpa using hC.nonneg (∑ j : I, x j • b (j : ℕ))

/-- The finite-dimensional Gaussian coordinate law with mean zero and covariance
matrix `covMatrix b C I`, transported to `I → ℝ`. (TeX 132–137.) -/
def gaussianProj (b : ℕ → H) (C : H →L[ℝ] H) (I : Finset ℕ) : Measure (I → ℝ) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix b C I)).map
    (EuclideanSpace.equiv I ℝ)

omit [CompleteSpace H] in
/-- Each finite-dimensional Gaussian coordinate law is a probability measure.
(TeX 132–137.) -/
instance isProbabilityMeasure_gaussianProj (b : ℕ → H) (C : H →L[ℝ] H) (I : Finset ℕ) :
    IsProbabilityMeasure (gaussianProj b C I) := by
  unfold gaussianProj
  have hmeas : AEMeasurable (⇑(EuclideanSpace.equiv I ℝ))
      (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix b C I)) :=
    (EuclideanSpace.equiv I ℝ).continuous.measurable.aemeasurable
  rw [Measure.isProbabilityMeasure_map_iff hmeas]
  infer_instance

/-- The finite-dimensional Gaussian laws `gaussianProj` form a projective measure
family over `ℕ`: restriction of coordinates agrees with the submatrix covariance.
(TeX 132–137.) -/
lemma isProjectiveMeasureFamily_gaussianProj (b : ℕ → H) (C : H →L[ℝ] H)
    (hC : IsCovarianceOperator C) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ) (gaussianProj b C) := by
  intro I J hJI
  nth_rw 2 [gaussianProj]
  rw [Measure.map_map]
  · have hcomp : (Finset.restrict₂ (π := fun _ : ℕ => ℝ) hJI) ∘ (EuclideanSpace.equiv I ℝ) =
        (EuclideanSpace.equiv J ℝ) ∘ (EuclideanSpace.restrict₂ hJI) := by
      ext x j
      simp [EuclideanSpace.restrict₂_apply]
    rw [hcomp]
    have hmp_e : MeasurePreserving (EuclideanSpace.equiv J ℝ)
        (multivariateGaussian (0 : EuclideanSpace ℝ J) (covMatrix b C J))
        (gaussianProj b C J) :=
      ⟨(EuclideanSpace.equiv J ℝ).continuous.measurable, rfl⟩
    have hmp_r : MeasurePreserving (EuclideanSpace.restrict₂ hJI)
        (multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix b C I))
        (multivariateGaussian (0 : EuclideanSpace ℝ J) (covMatrix b C J)) := by
      have h := measurePreserving_restrict₂_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ I)) (S := covMatrix b C I)
        (covMatrix_posSemidef b C hC I) hJI
      simpa [covMatrix_submatrix b C hJI] using h
    rw [(hmp_e.comp hmp_r).map_eq]
  · exact Finset.measurable_restrict₂ _
  · exact (EuclideanSpace.equiv I ℝ).continuous.measurable

/-- For an orthonormal coordinate family `b : ℕ → H`, a bounded self-adjoint
positive covariance operator `C` (witnessed by `IsCovarianceOperator C`), and a
measure `ν` on the countable product of real lines, `GaussianCoordinateLaw b C ν`
says that `ν` is a probability measure whose every finite-dimensional coordinate
marginal (`J : Finset ℕ`, with `J = ∅` the `n = 0` empty-family case) is exactly
the multivariate Gaussian with mean zero and covariance matrix
`(i, j) ↦ ⟪C (b i), b j⟫_ℝ`. (TeX 132–137.) -/
def GaussianCoordinateLaw (b : ℕ → H) (C : H →L[ℝ] H) (ν : Measure (ℕ → ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧
  IsCovarianceOperator C ∧
  ∀ J : Finset ℕ,
    ν.map (fun x : ℕ → ℝ => fun i : J => x (i : ℕ)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ J) (covMatrix b C J)).map
        (EuclideanSpace.equiv J ℝ)

/-- The `n = 0` / empty-family marginal of a Gaussian coordinate law: the law on
`∅ → ℝ` is the unique probability measure, namely the multivariate Gaussian with
the empty covariance matrix. (TeX 132–137.) -/
lemma GaussianCoordinateLaw.empty (b : ℕ → H) (C : H →L[ℝ] H) (ν : Measure (ℕ → ℝ))
    (hν : GaussianCoordinateLaw b C ν) :
    ν.map (fun x : ℕ → ℝ => fun i : (∅ : Finset ℕ) => x (i : ℕ)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (∅ : Finset ℕ))
        (covMatrix b C ∅)).map (EuclideanSpace.equiv (∅ : Finset ℕ) ℝ) :=
  hν.2.2 ∅

/-- The coordinate mean of a mapped multivariate Gaussian with zero mean is zero.
(TeX 132–137.) -/
lemma integral_eval_map_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i : ι) :
    ∫ y : ι → ℝ, y i ∂
      ((multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (EuclideanSpace.equiv ι ℝ)) = 0 := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  set e := EuclideanSpace.equiv ι ℝ
  rw [integral_map e.continuous.measurable.aemeasurable
    (measurable_pi_apply i).aestronglyMeasurable]
  have hcoord : (fun x : EuclideanSpace ℝ ι => (e x) i) =
      fun x : EuclideanSpace ℝ ι => (EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    ext x
    simp [e, EuclideanSpace.equiv]
  rw [hcoord]
  have hint0 : (∫ x : EuclideanSpace ℝ ι, id x ∂μ) = 0 := by
    simp [id, μ]
  have hlin : ∫ x : EuclideanSpace ℝ ι, (EuclideanSpace.proj (𝕜 := ℝ) i) (id x) ∂μ = 0 := by
    rw [(EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm IsGaussian.integrable_id, hint0]
    simp
  simpa [Function.comp_def] using hlin

/-- The coordinate covariance of a mapped multivariate Gaussian with covariance
matrix `S` is `S i j`, under positive semidefiniteness of `S`. (TeX 132–137.) -/
lemma covariance_eval_map_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (i j : ι) :
    cov[fun y : ι → ℝ => y i, fun y : ι → ℝ => y j;
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (EuclideanSpace.equiv ι ℝ)] = S i j := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  set e := EuclideanSpace.equiv ι ℝ
  have hfi : AEStronglyMeasurable (fun y : ι → ℝ => y i) (μ.map e) :=
    (measurable_pi_apply i).aestronglyMeasurable
  have hfj : AEStronglyMeasurable (fun y : ι → ℝ => y j) (μ.map e) :=
    (measurable_pi_apply j).aestronglyMeasurable
  rw [covariance_map hfi hfj e.continuous.measurable.aemeasurable]
  have hcoord : (fun x : EuclideanSpace ℝ ι => (e x) i) =
      fun x : EuclideanSpace ℝ ι => x.ofLp i := by
    ext x
    simp [e, EuclideanSpace.equiv]
  have hcoord' : (fun x : EuclideanSpace ℝ ι => (e x) j) =
      fun x : EuclideanSpace ℝ ι => x.ofLp j := by
    ext x
    simp [e, EuclideanSpace.equiv]
  simp only [Function.comp_def, hcoord, hcoord']
  exact covariance_eval_multivariateGaussian hS i j

/-- Every coordinate of a Gaussian coordinate law has mean zero. (TeX 132–137.) -/
lemma GaussianCoordinateLaw.integral_coordinate_eq_zero (b : ℕ → H) (C : H →L[ℝ] H)
    (ν : Measure (ℕ → ℝ)) (hν : GaussianCoordinateLaw b C ν) (J : Finset ℕ) (j : J) :
    ∫ x : ℕ → ℝ, x (j : ℕ) ∂ν = 0 := by
  have hJ := hν.2.2 J
  have hmeas : Measurable (fun x : ℕ → ℝ => fun i : J => x (i : ℕ)) :=
    Finset.measurable_restrict J
  have hcomp : (fun x : ℕ → ℝ => x (j : ℕ)) =
      (fun y : J → ℝ => y j) ∘ (fun x : ℕ → ℝ => fun i : J => x (i : ℕ)) := rfl
  rw [hcomp]
  change ∫ x : ℕ → ℝ, (fun y : J → ℝ => y j) (fun i : J => x (i : ℕ)) ∂ν = 0
  rw [← integral_map hmeas.aemeasurable (measurable_pi_apply j).aestronglyMeasurable, hJ]
  exact integral_eval_map_multivariateGaussian (covMatrix b C J) j

/-- Every coordinate covariance of a Gaussian coordinate law is the corresponding
entry `⟪C (b i), b j⟫_ℝ` of the covariance matrix. (TeX 132–137.) -/
lemma GaussianCoordinateLaw.covariance_coordinate_eq (b : ℕ → H) (C : H →L[ℝ] H)
    (ν : Measure (ℕ → ℝ)) (hν : GaussianCoordinateLaw b C ν) (J : Finset ℕ) (i j : J) :
    cov[fun x : ℕ → ℝ => x (i : ℕ), fun x : ℕ → ℝ => x (j : ℕ); ν] =
      ⟪C (b (i : ℕ)), b (j : ℕ)⟫_ℝ := by
  have hJ := hν.2.2 J
  have hmeas : AEMeasurable (fun x : ℕ → ℝ => fun i : J => x (i : ℕ)) ν :=
    (Finset.measurable_restrict J).aemeasurable
  have hcovmap : cov[fun y : J → ℝ => y i, fun y : J → ℝ => y j;
      ν.map (fun x : ℕ → ℝ => fun i : J => x (i : ℕ))] =
      cov[fun x : ℕ → ℝ => x (i : ℕ), fun x : ℕ → ℝ => x (j : ℕ); ν] := by
    simpa [Function.comp_def] using covariance_map (μ := ν)
      (Z := fun x : ℕ → ℝ => fun i : J => x (i : ℕ))
      (X := fun y : J → ℝ => y i) (Y := fun y : J → ℝ => y j)
      ((measurable_pi_apply i).aestronglyMeasurable)
      ((measurable_pi_apply j).aestronglyMeasurable) hmeas
  rw [← hcovmap, hJ]
  exact covariance_eval_map_multivariateGaussian (covMatrix b C J)
    (covMatrix_posSemidef b C hν.2.1 J) i j

/-- Existence of the Gaussian coordinate law on the countable product of real
lines: for any real Hilbert space `H`, orthonormal coordinate family `b : ℕ → H`,
and bounded self-adjoint positive covariance operator `C`, there is a probability
measure `ν` on `ℕ → ℝ` satisfying `GaussianCoordinateLaw b C ν`. The proof uses
Mathlib's Kolmogorov extension theorem for the finite-dimensional Gaussian laws.
The orthonormality hypothesis `Orthonormal ℝ b` records the paper's coordinate
setting; the Kolmogorov extension proof itself only needs the positivity of
`C`. (TeX 132–137.) -/
theorem exists_gaussianCoordinateLaw (b : ℕ → H) (_hb : Orthonormal ℝ b)
    (C : H →L[ℝ] H) (hC : IsCovarianceOperator C) :
    ∃ ν : Measure (ℕ → ℝ), GaussianCoordinateLaw b C ν := by
  let P := gaussianProj b C
  have hP : IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ) P :=
    isProjectiveMeasureFamily_gaussianProj b C hC
  let ν : Measure (ℕ → ℝ) := projectiveLimit P hP
  have hνprob : IsProbabilityMeasure ν := isProbabilityMeasure_projectiveLimit hP
  refine ⟨ν, hνprob, hC, ?_⟩
  intro J
  have hlim : ν.map J.restrict = P J := isProjectiveLimit_projectiveLimit hP J
  have hmarg : (fun x : ℕ → ℝ => fun i : J => x (i : ℕ)) = J.restrict := rfl
  rw [hmarg, hlim]
  rfl

/-- The independent standard-normal product law on `ℕ → ℝ` (the white-noise
coordinate space, never `H`). (TeX 135–137.) -/
def stdNormalProduct : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

/-- The independent standard-normal product law is a probability measure.
(TeX 132–137.) -/
instance isProbabilityMeasure_stdNormalProduct : IsProbabilityMeasure stdNormalProduct := by
  unfold stdNormalProduct
  infer_instance

/-- The finite-dimensional marginals of the independent standard-normal product
law are the standard multivariate Gaussians with identity covariance matrices.
(TeX 132–137.) -/
lemma stdNormalProduct_map_restrict (J : Finset ℕ) :
    stdNormalProduct.map (fun x : ℕ → ℝ => fun i : J => x (i : ℕ)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ J) (1 : Matrix J J ℝ)).map
        (EuclideanSpace.equiv J ℝ) := by
  have hrestrict : (fun x : ℕ → ℝ => fun i : J => x (i : ℕ)) = J.restrict := rfl
  rw [stdNormalProduct, hrestrict, Measure.infinitePi_map_restrict]
  rw [multivariateGaussian_zero_one]
  have hpi : (Measure.pi (fun _ : J => gaussianReal 0 1)).map
      (MeasurableEquiv.toLp 2 (J → ℝ)) = stdGaussian (EuclideanSpace ℝ J) :=
    map_pi_eq_stdGaussian
  have hcomp : (⇑(EuclideanSpace.equiv J ℝ) ∘ ⇑(MeasurableEquiv.toLp 2 (J → ℝ))) = id := by
    ext x i
    rfl
  rw [← hpi, Measure.map_map]
  · rw [hcomp, Measure.map_id]
  · exact (EuclideanSpace.equiv J ℝ).continuous.measurable
  · exact (MeasurableEquiv.toLp 2 (J → ℝ)).measurable

/-- Identity covariance `C = I` gives independent standard normal coordinates:
for an orthonormal family `b : ℕ → H`, the independent standard-normal product law
on `ℕ → ℝ` satisfies `GaussianCoordinateLaw b (ContinuousLinearMap.id ℝ H)`.
(TeX 132–137.) -/
theorem gaussianCoordinateLaw_id (b : ℕ → H) (hb : Orthonormal ℝ b) :
    GaussianCoordinateLaw b (ContinuousLinearMap.id ℝ H) stdNormalProduct := by
  have hmat : covMatrix b (ContinuousLinearMap.id ℝ H) = (fun J : Finset ℕ => (1 : Matrix J J ℝ)) := by
    funext J
    ext i j
    unfold covMatrix
    simp only [ContinuousLinearMap.id_apply]
    rw [orthonormal_iff_ite.mp hb (i : ℕ) (j : ℕ), Matrix.one_apply]
    by_cases h : (i : ℕ) = (j : ℕ)
    · have hij : i = j := Subtype.ext h
      simp [hij]
    · have hij : i ≠ j := fun hij => h (congrArg Subtype.val hij)
      simp [h, hij]
  refine ⟨inferInstance, isCovarianceOperator_id, ?_⟩
  · intro J
    rw [stdNormalProduct_map_restrict]
    have hmatJ : covMatrix b (ContinuousLinearMap.id ℝ H) J = (1 : Matrix J J ℝ) := by
      simpa using congrFun hmat J
    rw [hmatJ]

end RieszChaos

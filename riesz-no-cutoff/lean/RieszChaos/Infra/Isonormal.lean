module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-!
# Isonormal Gaussian process on a real Hilbert space

This module implements the isonormal process `W` on a real Hilbert space `H`
from `Coulomb-subcritical-rev1.tex`, lines 184–188, together with the Gaussian
coordinate-law convention of lines 132–138.  For a probability space `(Ω, μ)`
and a map `W : H → Ω → ℝ`, `IsonormalProcess μ W` asserts that every coordinate
`W a` is measurable and that for every finite family `a : Fin n → H` the joint
law of `ω ↦ (W (a i) ω)_i` is `ProbabilityTheory.multivariateGaussian 0` with
the explicit covariance matrix `Matrix.of (fun i j => ⟪a i, a j⟫_ℝ)`.

## Main definitions and results

* `IsonormalProcess`: the isonormal-process predicate (TeX 132–138, 181–188).
* `IsonormalProcess.joint_law`: the defining `Measure.map` equality.
* `IsonormalProcess.joint_law_pi`: the same law in raw product coordinates
  `Fin n → ℝ`, obtained by pushing `multivariateGaussian` along `WithLp.ofLp`.
* `IsonormalProcess.integral_coord` and `IsonormalProcess.covariance_coord`:
  zero means and covariance `⟪a, b⟫_ℝ`.
* `map_fin_zero`: the empty-family (`n = 0`) law is automatic.
* `exists_isonormalProcess`: existence of a probability space and an isonormal
  process on every real Hilbert space, proved from Mathlib's Kolmogorov
  extension theorem `MeasureTheory.projectiveLimit` for the finite-coordinate
  centred Gaussian laws.
* `isIsonormalProcess_stdGaussian` and `exists_isonormalProcess_euclidean`:
  proved finite-dimensional non-vacuity using `ProbabilityTheory.stdGaussian`.

The white-noise countable product of real lines (TeX 135–137) and the centred
Gaussian quadratic form `I_2(A)` (TeX 184–188) are not defined here; the latter
is outside this module's scope.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace RieszChaos

universe u

section General

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An isonormal Gaussian process on a real Hilbert space `H`
(`Coulomb-subcritical-rev1.tex`, lines 184–188; Gaussian coordinate law of
lines 132–138).  It consists of measurable coordinates `W a`, `a : H`, on a
probability space `(Ω, μ)` whose every finite-dimensional joint law is the
centred multivariate Gaussian with covariance matrix entries
`⟪a i, a j⟫_ℝ`.  The law is stated with `Measure.map` and
`ProbabilityTheory.multivariateGaussian 0`, so the zero mean and the covariance
entries are explicit. -/
structure IsonormalProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : H → Ω → ℝ) : Prop where
  /-- Every coordinate `W a` is measurable (TeX 184–188). -/
  measurable_coord : ∀ a : H, Measurable (W a)
  /-- For every finite family `a : Fin n → H`, the joint law of
  `ω ↦ (W (a i) ω)_i` is the centred multivariate Gaussian with covariance
  matrix `fun i j => ⟪a i, a j⟫_ℝ` (TeX 132–138, 184–188). -/
  joint_law : ∀ {n : ℕ} (a : Fin n → H),
    Measure.map (fun ω => WithLp.toLp 2 (fun i : Fin n => W (a i) ω)) μ =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Matrix.of fun i j : Fin n => ⟪a i, a j⟫_ℝ)

/-- `ProbabilityTheory.multivariateGaussian 0 S` is a probability measure for
every finite covariance matrix `S` (TeX 132–138). -/
lemma multivariateGaussian_isProbabilityMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    IsProbabilityMeasure (ProbabilityTheory.multivariateGaussian μ S) :=
  IsGaussian.toIsProbabilityMeasure _

/-- The joint map `ω ↦ (W (a i) ω)_i` of a finite family is measurable; here
`WithLp.toLp 2` views the tuple as an element of `EuclideanSpace ℝ (Fin n)`
(`Coulomb-subcritical-rev1.tex`, lines 184–188). -/
lemma IsonormalProcess.measurable_joint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : H → Ω → ℝ} (hW : IsonormalProcess μ W)
    {n : ℕ} (a : Fin n → H) :
    Measurable (fun ω => WithLp.toLp 2 (fun i : Fin n => W (a i) ω)) := by
  have hfun : Measurable (fun ω => (fun i : Fin n => W (a i) ω)) :=
    measurable_pi_iff.2 fun i => hW.measurable_coord (a i)
  exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp hfun

/-- Any two probability measures on a subsingleton measurable space coincide;
used for the empty coordinate family `Fin 0` (`Coulomb-subcritical-rev1.tex`,
lines 132–138). -/
lemma measure_eq_of_subsingleton {E : Type*} [MeasurableSpace E] [Subsingleton E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  by_cases hs : s = ∅
  · simp [hs]
  · have hne : s.Nonempty := Set.ne_empty_iff_nonempty.mp hs
    obtain ⟨x, hx⟩ := hne
    have huniv : s = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      simpa [Subsingleton.elim y x] using hx
    simp [huniv]

/-- For the empty index family `Fin 0`, every probability measure pushed to
`EuclideanSpace ℝ (Fin 0)` equals the centred multivariate Gaussian with any
`0 × 0` covariance matrix; in particular the `n = 0` clause of
`IsonormalProcess.joint_law` is automatic
(`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
lemma map_fin_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → EuclideanSpace ℝ (Fin 0)) (S : Matrix (Fin 0) (Fin 0) ℝ) :
    Measure.map f μ =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0)) S := by
  have hprob : IsProbabilityMeasure
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0)) S) :=
    multivariateGaussian_isProbabilityMeasure _ S
  exact @measure_eq_of_subsingleton (EuclideanSpace ℝ (Fin 0)) _ _
    (Measure.map f μ)
    (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0)) S)
    inferInstance hprob

/-- Every coordinate `W a` of an isonormal process has zero mean
(`Coulomb-subcritical-rev1.tex`, lines 132–134, 184–186). -/
lemma IsonormalProcess.integral_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) (a : H) :
    ∫ ω, W a ω ∂μ = 0 := by
  let a1 : Fin 1 → H := fun _ => a
  let φ : Ω → EuclideanSpace ℝ (Fin 1) :=
    fun ω => WithLp.toLp 2 (fun i : Fin 1 => W (a1 i) ω)
  have hφ : Measurable φ := hW.measurable_joint a1
  have hlaw : μ.map φ = ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
      (Matrix.of fun i j : Fin 1 => ⟪a1 i, a1 j⟫_ℝ) := hW.joint_law a1
  have h0 : (fun ω => W a ω) = fun ω => (φ ω) 0 := rfl
  rw [h0]
  rw [← integral_map hφ.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) => x 0) (μ.map φ))]
  rw [hlaw]
  have hG : IsGaussian (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
      (Matrix.of fun i j : Fin 1 => ⟪a1 i, a1 j⟫_ℝ)) :=
    ProbabilityTheory.isGaussian_multivariateGaussian
  change ∫ y : EuclideanSpace ℝ (Fin 1), EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) y ∂_ = 0
  rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id]
  change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    (∫ x : EuclideanSpace ℝ (Fin 1), x ∂(ProbabilityTheory.multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 1)) (Matrix.of fun i j : Fin 1 => ⟪a1 i, a1 j⟫_ℝ))) = 0
  rw [integral_id_multivariateGaussian]
  simp

/-- The covariance of two coordinates `W a` and `W b` of an isonormal process is
`⟪a, b⟫_ℝ` (`Coulomb-subcritical-rev1.tex`, lines 132–134, 184–186). -/
lemma IsonormalProcess.covariance_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) (a b : H) :
    cov[W a, W b; μ] = ⟪a, b⟫_ℝ := by
  let a2 : Fin 2 → H := fun i => if i = 0 then a else b
  let φ : Ω → EuclideanSpace ℝ (Fin 2) :=
    fun ω => WithLp.toLp 2 (fun i : Fin 2 => W (a2 i) ω)
  have hφ : Measurable φ := hW.measurable_joint a2
  have hlaw : μ.map φ = ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (Matrix.of fun i j : Fin 2 => ⟪a2 i, a2 j⟫_ℝ) := hW.joint_law a2
  have h0 : (fun ω => (φ ω) 0) = W a := by
    ext ω; simp [φ, a2]
  have h1 : (fun ω => (φ ω) 1) = W b := by
    ext ω; simp [φ, a2]
  have hmap := covariance_map_fun (μ := μ) (Z := φ)
    (X := fun x : EuclideanSpace ℝ (Fin 2) => x 0)
    (Y := fun x : EuclideanSpace ℝ (Fin 2) => x 1)
    (by fun_prop) (by fun_prop) hφ.aemeasurable
  change cov[W a, W b; μ] = ⟪a, b⟫_ℝ
  rw [← h0, ← h1, ← hmap, hlaw]
  have hpos : (Matrix.of fun i j : Fin 2 => ⟪a2 i, a2 j⟫_ℝ).PosSemidef :=
    Matrix.posSemidef_gram ℝ a2
  rw [covariance_eval_multivariateGaussian hpos 0 1]
  simp [a2]

/-- The empty-family (`n = 0`) joint law of an isonormal process is automatic
once `μ` is a probability measure: the target `EuclideanSpace ℝ (Fin 0)` is a
subsingleton (`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
lemma IsonormalProcess.joint_law_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : H → Ω → ℝ} (_hW : IsonormalProcess μ W)
    (a : Fin 0 → H) :
    Measure.map (fun ω => WithLp.toLp 2 (fun i : Fin 0 => W (a i) ω)) μ =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0))
        (Matrix.of fun i j : Fin 0 => ⟪a i, a j⟫_ℝ) :=
  map_fin_zero μ _ _

/-- The defining covariance matrix `Matrix.of (fun i j => ⟪a i, a j⟫_ℝ)` is the
Gram matrix `Matrix.gram ℝ a` (`Coulomb-subcritical-rev1.tex`, lines 132–134,
184–188). -/
lemma covarianceMatrix_eq_gram {n : ℕ} (a : Fin n → H) :
    (Matrix.of fun i j : Fin n => ⟪a i, a j⟫_ℝ) = Matrix.gram ℝ a := rfl

/-- The covariance matrix of a finite family is positive semidefinite, as
required for a centred Gaussian law to exist
(`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
lemma covarianceMatrix_posSemidef {n : ℕ} (a : Fin n → H) :
    (Matrix.of fun i j : Fin n => ⟪a i, a j⟫_ℝ).PosSemidef :=
  Matrix.posSemidef_gram ℝ a

/-- The defining joint law with the covariance matrix written as a Gram matrix
(`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
lemma IsonormalProcess.joint_law_gram {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : H → Ω → ℝ} (hW : IsonormalProcess μ W)
    {n : ℕ} (a : Fin n → H) :
    Measure.map (fun ω => WithLp.toLp 2 (fun i : Fin n => W (a i) ω)) μ =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Matrix.gram ℝ a) := by
  rw [hW.joint_law a]
  rfl

/-- The joint law in raw product coordinates `Fin n → ℝ`: pushing the centred
multivariate Gaussian forward along `WithLp.ofLp` gives the law of
`ω ↦ (W (a i) ω)_i` (`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
lemma IsonormalProcess.joint_law_pi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : H → Ω → ℝ} (hW : IsonormalProcess μ W)
    {n : ℕ} (a : Fin n → H) :
    Measure.map (fun ω (i : Fin n) => W (a i) ω) μ =
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Matrix.of fun i j : Fin n => ⟪a i, a j⟫_ℝ)).map (fun x => x.ofLp) := by
  rw [← hW.joint_law a, Measure.map_map]
  · rfl
  · exact WithLp.measurable_ofLp 2 (Fin n → ℝ)
  · exact hW.measurable_joint a

/-- The joint law of any finite family is Gaussian
(`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
lemma IsonormalProcess.isGaussian_joint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : H → Ω → ℝ} (hW : IsonormalProcess μ W)
    {n : ℕ} (a : Fin n → H) :
    ProbabilityTheory.IsGaussian
      (Measure.map (fun ω => WithLp.toLp 2 (fun i : Fin n => W (a i) ω)) μ) := by
  rw [hW.joint_law a]
  exact ProbabilityTheory.isGaussian_multivariateGaussian

/-- The joint law of any finite family is a probability measure
(`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
lemma IsonormalProcess.isProbabilityMeasure_joint {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : H → Ω → ℝ} (hW : IsonormalProcess μ W)
    {n : ℕ} (a : Fin n → H) :
    IsProbabilityMeasure
      (Measure.map (fun ω => WithLp.toLp 2 (fun i : Fin n => W (a i) ω)) μ) := by
  rw [hW.joint_law a]
  exact multivariateGaussian_isProbabilityMeasure _ _


section CoordinatePullback

/-- The continuous linear map `x ↦ (x (f k))_k` from `EuclideanSpace ℝ ι` to
`EuclideanSpace ℝ κ` obtained by pulling back coordinates along `f : κ → ι`
(`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
noncomputable def coordPullbackCLM {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ → ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun k : κ => x (f k))
      map_add' := by
        intro x y
        ext k
        simp [PiLp.add_apply]
      map_smul' := by
        intro c x
        ext k
        simp [PiLp.smul_apply] }

/-- The value of `coordPullbackCLM f` in coordinate `k` is `x (f k)`
(`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
lemma coordPullbackCLM_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ → ι)
    (x : EuclideanSpace ℝ ι) (k : κ) :
    coordPullbackCLM f x k = x (f k) := rfl

/-- The `i`-th basis vector of `EuclideanSpace ℝ ι` pairs with `x` as the
`i`-th coordinate of `x` (`Coulomb-subcritical-rev1.tex`, lines 132–138). -/
lemma euclideanBasisFun_inner_right {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (x : EuclideanSpace ℝ ι) :
    ⟪(EuclideanSpace.basisFun ι ℝ).toBasis i, x⟫_ℝ = x i := by
  rw [show (EuclideanSpace.basisFun ι ℝ).toBasis i = EuclideanSpace.basisFun ι ℝ i from rfl]
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp

/-- Pushing a centred multivariate Gaussian forward along the coordinate pullback
`coordPullbackCLM f` gives the centred multivariate Gaussian with the submatrix
covariance `S.submatrix f f` (`Coulomb-subcritical-rev1.tex`, lines 132–138,
184–188). -/
lemma map_multivariateGaussian_submatrix {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : κ → ι) (S : Matrix ι ι ℝ) (hS : S.PosSemidef) :
    (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map
      (coordPullbackCLM f) =
    ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ κ) (S.submatrix f f) := by
  apply ProbabilityTheory.IsGaussian.ext
  · simp only [id_eq]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
      ProbabilityTheory.integral_id_multivariateGaussian, map_zero,
      ProbabilityTheory.integral_id_multivariateGaussian]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun κ ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply]
    let bi := (EuclideanSpace.basisFun κ ℝ).toBasis i
    let bj := (EuclideanSpace.basisFun κ ℝ).toBasis j
    have hLHS : covarianceBilin
        ((ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map
          (coordPullbackCLM f)) bi bj = (S.submatrix f f) i j := by
      rw [ProbabilityTheory.covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id)]
      rw [ProbabilityTheory.covariance_map]
      · have hi : (fun u : EuclideanSpace ℝ κ => ⟪bi, u⟫_ℝ) ∘ (coordPullbackCLM f) =
            fun x : EuclideanSpace ℝ ι => x (f i) := by
          ext x
          rw [Function.comp_apply]
          change ⟪(EuclideanSpace.basisFun κ ℝ).toBasis i, (coordPullbackCLM f) x⟫_ℝ = x (f i)
          rw [euclideanBasisFun_inner_right, coordPullbackCLM_apply]
        have hj : (fun u : EuclideanSpace ℝ κ => ⟪bj, u⟫_ℝ) ∘ (coordPullbackCLM f) =
            fun x : EuclideanSpace ℝ ι => x (f j) := by
          ext x
          rw [Function.comp_apply]
          change ⟪(EuclideanSpace.basisFun κ ℝ).toBasis j, (coordPullbackCLM f) x⟫_ℝ = x (f j)
          rw [euclideanBasisFun_inner_right, coordPullbackCLM_apply]
        rw [hi, hj]
        exact ProbabilityTheory.covariance_eval_multivariateGaussian hS (f i) (f j)
      · exact Measurable.aestronglyMeasurable (by fun_prop)
      · exact Measurable.aestronglyMeasurable (by fun_prop)
      · exact (coordPullbackCLM f).continuous.measurable.aemeasurable
    have hRHS : covarianceBilin
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ κ) (S.submatrix f f))
        bi bj = (S.submatrix f f) i j := by
      rw [ProbabilityTheory.covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id)]
      have hi : (fun u : EuclideanSpace ℝ κ => ⟪bi, u⟫_ℝ) =
          fun u : EuclideanSpace ℝ κ => u i := by
        ext u
        exact euclideanBasisFun_inner_right i u
      have hj : (fun u : EuclideanSpace ℝ κ => ⟪bj, u⟫_ℝ) =
          fun u : EuclideanSpace ℝ κ => u j := by
        ext u
        exact euclideanBasisFun_inner_right j u
      rw [hi, hj]
      exact ProbabilityTheory.covariance_eval_multivariateGaussian (hS.submatrix f) i j
    rw [hLHS, hRHS]

end CoordinatePullback

section Existence

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [DecidableEq H]

/-- The covariance matrix on a finite set `J ⊆ H` with entries
`⟪(i : H), (j : H)⟫_ℝ` (`Coulomb-subcritical-rev1.tex`, lines 132–138,
184–188). -/
def covarianceSetMatrix (J : Finset H) : Matrix J J ℝ :=
  Matrix.of fun i j : J => ⟪(i : H), (j : H)⟫_ℝ

omit [DecidableEq H] in
/-- Restricting `covarianceSetMatrix` to a subset gives the covariance matrix of
the subset (`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
lemma covarianceSetMatrix_submatrix {I J : Finset H} (hJI : J ⊆ I) :
    (covarianceSetMatrix I).submatrix (fun i : J => ⟨i.val, hJI i.property⟩)
      (fun j : J => ⟨j.val, hJI j.property⟩) = covarianceSetMatrix J := rfl

omit [DecidableEq H] in
/-- `covarianceSetMatrix J` is positive semidefinite, being the Gram matrix of the
inclusion `J → H` (`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
lemma covarianceSetMatrix_posSemidef (J : Finset H) :
    (covarianceSetMatrix J).PosSemidef :=
  Matrix.posSemidef_gram ℝ (fun i : J => (i : H))

/-- The finite-dimensional centred Gaussian law with covariance
`covarianceSetMatrix J`, transported to `J → ℝ`
(`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
noncomputable def finiteGaussianMeasure (J : Finset H) : Measure (J → ℝ) :=
  (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ J) (covarianceSetMatrix J)).map
    (EuclideanSpace.equiv J ℝ)

/-- Each finite-dimensional Gaussian measure `finiteGaussianMeasure J` is a
probability measure (`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
instance isProbabilityMeasure_finiteGaussianMeasure (J : Finset H) :
    IsProbabilityMeasure (finiteGaussianMeasure J) := by
  unfold finiteGaussianMeasure
  have hmeas : AEMeasurable (⇑(EuclideanSpace.equiv J ℝ))
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ J) (covarianceSetMatrix J)) :=
    (EuclideanSpace.equiv J ℝ).continuous.measurable.aemeasurable
  rw [Measure.isProbabilityMeasure_map_iff hmeas]
  exact multivariateGaussian_isProbabilityMeasure _ _

/-- The finite-dimensional Gaussian measures `finiteGaussianMeasure J` form a
projective measure family indexed by finite subsets of `H`
(`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
lemma isProjectiveMeasureFamily_finiteGaussianMeasure :
    MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : H => ℝ) finiteGaussianMeasure := by
  intro I J hJI
  nth_rw 2 [finiteGaussianMeasure]
  rw [Measure.map_map]
  · have hcomp : (Finset.restrict₂ (π := fun _ : H => ℝ) hJI) ∘ (EuclideanSpace.equiv I ℝ) =
        (EuclideanSpace.equiv J ℝ) ∘ (EuclideanSpace.restrict₂ hJI) := by
      ext x j
      simp [EuclideanSpace.restrict₂_apply]
    rw [hcomp]
    have hmp_e : MeasurePreserving (EuclideanSpace.equiv J ℝ)
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ J) (covarianceSetMatrix J))
        (finiteGaussianMeasure J) :=
      ⟨(EuclideanSpace.equiv J ℝ).continuous.measurable, rfl⟩
    have hmp_r : MeasurePreserving (EuclideanSpace.restrict₂ hJI)
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ I) (covarianceSetMatrix I))
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ J) (covarianceSetMatrix J)) := by
      have h := measurePreserving_restrict₂_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ I)) (S := covarianceSetMatrix I)
        (covarianceSetMatrix_posSemidef I) hJI
      simpa [covarianceSetMatrix_submatrix hJI] using h
    rw [(hmp_e.comp hmp_r).map_eq]
  · exact Finset.measurable_restrict₂ _
  · exact (EuclideanSpace.equiv I ℝ).continuous.measurable

/-- The Kolmogorov-extension Gaussian measure on `H → ℝ` whose finite-coordinate
marginals are `finiteGaussianMeasure` (`Coulomb-subcritical-rev1.tex`, lines
132–138, 184–188). -/
noncomputable def isonormalLimitMeasure : Measure (H → ℝ) :=
  MeasureTheory.projectiveLimit (α := fun _ : H => ℝ) finiteGaussianMeasure
    isProjectiveMeasureFamily_finiteGaussianMeasure

/-- The projective-limit Gaussian measure on `H → ℝ` is a probability measure
(`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
instance isProbabilityMeasure_isonormalLimitMeasure :
    IsProbabilityMeasure (isonormalLimitMeasure (H := H)) := by
  unfold isonormalLimitMeasure
  exact MeasureTheory.isProbabilityMeasure_projectiveLimit
    isProjectiveMeasureFamily_finiteGaussianMeasure

end Existence
end General

/-- Existence of an isonormal process on any real Hilbert space `H`: there exist
a probability space `(Ω, μ)` and a map `W : H → Ω → ℝ` satisfying
`IsonormalProcess μ W` (`Coulomb-subcritical-rev1.tex`, lines 184–188).  The
proof uses Mathlib's Kolmogorov extension theorem `projectiveLimit` on the
product `H → ℝ`; for every finite `J : Finset H` the coordinate law is the
centred multivariate Gaussian with covariance
`fun i j => ⟪(i : H), (j : H)⟫_ℝ`. -/
theorem exists_isonormalProcess (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (hμ : IsProbabilityMeasure μ)
      (W : H → Ω → ℝ), @IsonormalProcess H _ _ Ω mΩ μ hμ W := by
  classical
  let ν : Measure (H → ℝ) := isonormalLimitMeasure (H := H)
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_isonormalLimitMeasure
  refine ⟨H → ℝ, inferInstance, ν, hν, fun a ω => ω a, ?_⟩
  constructor
  · intro a
    exact measurable_pi_apply a
  · intro n a
    let J : Finset H := Finset.univ.image a
    let f : Fin n → J := fun i => ⟨a i, by simp [J]⟩
    let eJ : EuclideanSpace ℝ J ≃L[ℝ] (J → ℝ) := EuclideanSpace.equiv J ℝ
    let g : (J → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (coordPullbackCLM f).comp (eJ.symm : (J → ℝ) →L[ℝ] EuclideanSpace ℝ J)
    have hfac : (fun ω : H → ℝ => WithLp.toLp 2 (fun i : Fin n => (fun a ω => ω a) (a i) ω)) =
        g ∘ J.restrict := by
      funext ω
      ext i
      change (WithLp.toLp 2 (fun i : Fin n => ω (a i))).ofLp i =
        (coordPullbackCLM f ((EuclideanSpace.equiv J ℝ).symm (J.restrict ω))).ofLp i
      rw [coordPullbackCLM_apply]
      simp [f, J]
    rw [hfac, ← Measure.map_map g.continuous.measurable (Finset.measurable_restrict J)]
    have hmarg : ν.map J.restrict = finiteGaussianMeasure (H := H) J :=
      MeasureTheory.isProjectiveLimit_projectiveLimit (α := fun _ : H => ℝ)
        (P := finiteGaussianMeasure (H := H))
        isProjectiveMeasureFamily_finiteGaussianMeasure J
    rw [hmarg]
    unfold finiteGaussianMeasure
    rw [Measure.map_map g.continuous.measurable (EuclideanSpace.equiv J ℝ).continuous.measurable]
    have hge : (g ∘ EuclideanSpace.equiv J ℝ) = coordPullbackCLM f := by
      funext x
      change g (eJ x) = coordPullbackCLM f x
      simp [g]
    rw [hge, map_multivariateGaussian_submatrix f (covarianceSetMatrix J)
      (covarianceSetMatrix_posSemidef J)]
    rfl

section Euclidean

variable (m : ℕ)

/-- The continuous linear map `x ↦ (⟪a i, x⟫_ℝ)_i` associated to a finite family
`a : Fin n → EuclideanSpace ℝ (Fin m)`
(`Coulomb-subcritical-rev1.tex`, lines 184–188). -/
noncomputable def familyInnerCLM {n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin n => ⟪a i, x⟫_ℝ)
      map_add' := by
        intro x y
        ext i
        simp [PiLp.add_apply, inner_add_right]
      map_smul' := by
        intro c x
        ext i
        simp [PiLp.smul_apply, inner_smul_right] }

/-- The action of `familyInnerCLM` is coordinatewise inner product with `a`
(`Coulomb-subcritical-rev1.tex`, lines 184–188). -/
lemma familyInnerCLM_apply {n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    familyInnerCLM m a x = WithLp.toLp 2 (fun i : Fin n => ⟪a i, x⟫_ℝ) := by
  simp [familyInnerCLM]

/-- The adjoint of `familyInnerCLM a` is `u ↦ ∑ i, u i • a i`
(`Coulomb-subcritical-rev1.tex`, lines 184–188). -/
lemma familyInnerCLM_adjoint {n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) :
    (familyInnerCLM m a).adjoint u = ∑ i : Fin n, u i • a i := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, familyInnerCLM_apply]
  rw [PiLp.inner_apply]
  rw [sum_inner]
  simp only [real_inner_smul_left]
  simp [RCLike.inner_apply, mul_comm]

/-- The finite-dimensional standard Gaussian on `EuclideanSpace ℝ (Fin m)` gives
an isonormal process via `W a x = ⟪a, x⟫_ℝ`
(`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
theorem isIsonormalProcess_stdGaussian :
    IsonormalProcess (H := EuclideanSpace ℝ (Fin m))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m)))
      (fun a x => ⟪a, x⟫_ℝ) where
  measurable_coord := by
    intro a
    fun_prop
  joint_law := by
    intro n a
    let T := familyInnerCLM m a
    have hfun : (fun x : EuclideanSpace ℝ (Fin m) =>
        WithLp.toLp 2 (fun i : Fin n => (fun a x => ⟪a, x⟫_ℝ) (a i) x)) = T := by
      funext x
      exact (familyInnerCLM_apply m a x).symm
    rw [hfun]
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ⟪a i, a j⟫_ℝ
    have hS : S.PosSemidef := Matrix.posSemidef_gram ℝ a
    -- Both sides are Gaussian; compare means and covariances.
    apply ProbabilityTheory.IsGaussian.ext
    · -- means
      simp only [id_eq]
      rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id T,
        ProbabilityTheory.integral_id_stdGaussian, map_zero,
        ProbabilityTheory.integral_id_multivariateGaussian]
    · -- covariance bilinear forms
      ext u v
      rw [ProbabilityTheory.covarianceBilin_map IsGaussian.memLp_two_id T u v]
      rw [ProbabilityTheory.covarianceBilin_multivariateGaussian hS]
      rw [ProbabilityTheory.covarianceBilin_stdGaussian]
      rw [familyInnerCLM_adjoint m a u, familyInnerCLM_adjoint m a v]
      rw [innerSL_apply_apply]
      rw [sum_inner]
      simp only [real_inner_smul_left, inner_sum, real_inner_smul_right]
      simp [dotProduct, Matrix.mulVec, S, Matrix.of_apply, Finset.mul_sum,
        mul_comm, mul_left_comm]

end Euclidean

/-- Non-vacuity in finite dimensions: for every `m : ℕ`, the standard Gaussian
measure on `EuclideanSpace ℝ (Fin m)` together with the coordinates
`W a x = ⟪a, x⟫_ℝ` provides an isonormal process
(`Coulomb-subcritical-rev1.tex`, lines 132–138, 184–188). -/
theorem exists_isonormalProcess_euclidean (m : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (hμ : IsProbabilityMeasure μ)
      (W : EuclideanSpace ℝ (Fin m) → Ω → ℝ),
        @IsonormalProcess (EuclideanSpace ℝ (Fin m)) _ _ Ω mΩ μ hμ W := by
  refine ⟨EuclideanSpace ℝ (Fin m), inferInstance,
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m)), ?_, fun a x => ⟪a, x⟫_ℝ, ?_⟩
  · infer_instance
  · exact isIsonormalProcess_stdGaussian m

end RieszChaos

module

public import RieszChaos.ProofsB.GaussianLawIdentities
public import RieszChaos.ProofsB.GaussianMatrixTail

/-!
# Covariance of the tube matrix and of `eigenGaussianLaw`

The tube matrix `B = (⟪φ_a, (U_τ U_τ^* - 1) φ_b⟫)` is Hermitian and
`1 + B` is positive semidefinite.  The spectral Gaussian law
`eigenGaussianLaw B hB` has covariance `1 + B`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

open PathLossMixture

noncomputable section

set_option linter.style.haveILetI false

section TubeMatrix

variable {T : ℝ} {f : ℝ → Phase → ℝ}
  (D : LinearisedPropagatorData 2 T f) {l : ℕ} (τ : ℝ)
  (φ : Fin l → Phase → ℝ)
  (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
  [hfin : IsFiniteMeasure (vlasovMeasure f 0)]

/-- Entry unfolding of the tube covariance matrix. -/
lemma gaussPLTubeCovMatrix_apply (a b : Fin l) :
    gaussPLTubeCovMatrix D τ φ hφ a b =
      ⟪(centredTestClass (vlasovMeasure f 0) (φ a) (hφ a) : Lp ℝ 2 (vlasovMeasure f 0)),
        (D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0)) - 1)
          (centredTestClass (vlasovMeasure f 0) (φ b) (hφ b) :
            Lp ℝ 2 (vlasovMeasure f 0))⟫_ℝ := by
  simp [gaussPLTubeCovMatrix, tubeOperator, Sigma_t, U_t]

/-- `U U^* - 1` is symmetric for the `L²` inner product. -/
lemma sigma_sub_one_symmetric (u v : Lp ℝ 2 (vlasovMeasure f 0)) :
    ⟪u, (D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0)) - 1) v⟫_ℝ =
      ⟪v, (D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0)) - 1) u⟫_ℝ := by
  let T : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) := D.Ufam τ 0
  have hcomp : ∀ a b : Lp ℝ 2 (vlasovMeasure f 0),
      ⟪a, (T ∘L (ContinuousLinearMap.adjoint T)) b⟫_ℝ =
        ⟪b, (T ∘L (ContinuousLinearMap.adjoint T)) a⟫_ℝ := by
    intro a b
    have h1 : ⟪a, (T ∘L (ContinuousLinearMap.adjoint T)) b⟫_ℝ =
        ⟪(ContinuousLinearMap.adjoint T) a, (ContinuousLinearMap.adjoint T) b⟫_ℝ := by
      rw [ContinuousLinearMap.comp_apply]
      calc ⟪a, T ((ContinuousLinearMap.adjoint T) b)⟫_ℝ
          = ⟪a, (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T))
              ((ContinuousLinearMap.adjoint T) b)⟫_ℝ := by
                rw [ContinuousLinearMap.adjoint_adjoint]
        _ = ⟪(ContinuousLinearMap.adjoint T) a,
              (ContinuousLinearMap.adjoint T) b⟫_ℝ :=
            ContinuousLinearMap.adjoint_inner_right _ _ _
    have h2 : ⟪b, (T ∘L (ContinuousLinearMap.adjoint T)) a⟫_ℝ =
        ⟪(ContinuousLinearMap.adjoint T) b, (ContinuousLinearMap.adjoint T) a⟫_ℝ := by
      rw [ContinuousLinearMap.comp_apply]
      calc ⟪b, T ((ContinuousLinearMap.adjoint T) a)⟫_ℝ
          = ⟪b, (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T))
              ((ContinuousLinearMap.adjoint T) a)⟫_ℝ := by
                rw [ContinuousLinearMap.adjoint_adjoint]
        _ = ⟪(ContinuousLinearMap.adjoint T) b,
              (ContinuousLinearMap.adjoint T) a⟫_ℝ :=
            ContinuousLinearMap.adjoint_inner_right _ _ _
    rw [h1, h2, real_inner_comm]
  have hsub : ∀ w : Lp ℝ 2 (vlasovMeasure f 0),
      (T ∘L (ContinuousLinearMap.adjoint T) - 1) w =
        (T ∘L (ContinuousLinearMap.adjoint T)) w - w := fun w => rfl
  rw [hsub v, hsub u, inner_sub_right, inner_sub_right, hcomp u v, real_inner_comm u v]

/-- The tube covariance matrix is Hermitian. -/
lemma gaussPLTubeCovMatrix_isHermitian :
    (gaussPLTubeCovMatrix D τ φ hφ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  rw [star_trivial]
  rw [gaussPLTubeCovMatrix_apply D τ φ hφ b a, gaussPLTubeCovMatrix_apply D τ φ hφ a b]
  exact (sigma_sub_one_symmetric D τ _ _).symm

/-- The quadratic form of `1 + B` is the squared norm of `U_τ^* v_x`, where
`v_x = ∑ a, x_a φ_a` is the `L²` vector with coordinates `x`. -/
lemma matQuad_one_add_gaussPLTubeCovMatrix
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    (x : EuclideanSpace ℝ (Fin l)) :
    matQuad (1 + gaussPLTubeCovMatrix D τ φ hφ) x =
      ‖(ContinuousLinearMap.adjoint (D.Ufam τ 0))
        (∑ a : Fin l, x.ofLp a •
          (centredTestClass (vlasovMeasure f 0) (φ a) (hφ a) :
            Lp ℝ 2 (vlasovMeasure f 0)))‖ ^ 2 := by
  let e : Fin l → Lp ℝ 2 (vlasovMeasure f 0) :=
    fun a => (centredTestClass (vlasovMeasure f 0) (φ a) (hφ a) : Lp ℝ 2 (vlasovMeasure f 0))
  let T : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) := D.Ufam τ 0
  let v : Lp ℝ 2 (vlasovMeasure f 0) := ∑ a : Fin l, x.ofLp a • e a
  let P : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    T ∘L (ContinuousLinearMap.adjoint T) - 1
  have horthLp : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite] at horth ⊢
    intro a b
    simpa [e] using horth a b
  have hinner_basis : ∀ a b : Fin l, ⟪e a, e b⟫_ℝ = if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp horthLp
  have hBentry : ∀ a b : Fin l, ⟪e a, P (e b)⟫_ℝ =
      gaussPLTubeCovMatrix D τ φ hφ a b := by
    intro a b
    simpa [e, P, T] using
      (gaussPLTubeCovMatrix_apply (D := D) (τ := τ) (φ := φ) (hφ := hφ) a b).symm
  -- `matQuad (1+B) x` is `‖x‖² + ∑_{a,b} x_a B_{ab} x_b`.
  have hmat1 : matQuad (1 : Matrix (Fin l) (Fin l) ℝ) x = ‖x‖ ^ 2 := by
    rw [matQuad]
    have hcoord : Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
        (1 : Matrix (Fin l) (Fin l) ℝ) x = x := by
      simp [Matrix.toEuclideanCLM]
    rw [hcoord, real_inner_self_eq_norm_sq]
  have hmatB : matQuad (gaussPLTubeCovMatrix D τ φ hφ) x =
      ∑ a : Fin l, ∑ b : Fin l,
        x.ofLp a * gaussPLTubeCovMatrix D τ φ hφ a b * x.ofLp b := by
    rw [matQuad_eq_dot]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hxnorm : ‖x‖ ^ 2 = ∑ a : Fin l, x.ofLp a ^ 2 :=
    EuclideanSpace.real_norm_sq_eq x
  have hmat : matQuad (1 + gaussPLTubeCovMatrix D τ φ hφ) x =
      (∑ a : Fin l, x.ofLp a ^ 2) +
        (∑ a : Fin l, ∑ b : Fin l,
          x.ofLp a * gaussPLTubeCovMatrix D τ φ hφ a b * x.ofLp b) := by
    rw [matQuad_add, hmat1, hmatB, hxnorm]
  have hnorm2 : ‖v‖ ^ 2 = ∑ a : Fin l, x.ofLp a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hv : ⟪v, v⟫_ℝ = ∑ a : Fin l, x.ofLp a * ∑ b : Fin l,
        x.ofLp b * ⟪e a, e b⟫_ℝ := by
      simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [real_inner_comm (e b) (e a)]
    rw [hv]
    calc ∑ a : Fin l, x.ofLp a * ∑ b : Fin l, x.ofLp b * ⟪e a, e b⟫_ℝ
        = ∑ a : Fin l, x.ofLp a * ∑ b : Fin l,
            x.ofLp b * (if a = b then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hinner_basis a b]
      _ = ∑ a : Fin l, x.ofLp a * x.ofLp a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hb
              rw [if_neg (Ne.symm hb), mul_zero]
            · intro ha; simp at ha
      _ = ∑ a : Fin l, x.ofLp a ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
  have hBnorm : ⟪v, P v⟫_ℝ =
      ∑ a : Fin l, ∑ b : Fin l,
        x.ofLp a * gaussPLTubeCovMatrix D τ φ hφ a b * x.ofLp b := by
    have hPv : P v = ∑ b : Fin l, x.ofLp b • P (e b) := by
      simp only [v, map_sum, map_smul]
    rw [hPv, inner_sum]
    have hvin : ∀ b : Fin l, ⟪v, P (e b)⟫_ℝ =
        ∑ a : Fin l, x.ofLp a * ⟪e a, P (e b)⟫_ℝ := by
      intro b
      simp only [v, sum_inner, inner_smul_left, RCLike.conj_to_real]
    have hstep1 : ∑ b : Fin l, ⟪v, x.ofLp b • P (e b)⟫_ℝ =
        ∑ b : Fin l, x.ofLp b * ∑ a : Fin l, x.ofLp a * ⟪e a, P (e b)⟫_ℝ := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_smul_right, hvin b]
    rw [hstep1]
    calc ∑ b : Fin l, x.ofLp b * ∑ a : Fin l, x.ofLp a * ⟪e a, P (e b)⟫_ℝ
        = ∑ b : Fin l, ∑ a : Fin l,
            x.ofLp b * (x.ofLp a * ⟪e a, P (e b)⟫_ℝ) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ a : Fin l, ∑ b : Fin l,
            x.ofLp b * (x.ofLp a * ⟪e a, P (e b)⟫_ℝ) := Finset.sum_comm
      _ = ∑ a : Fin l, ∑ b : Fin l,
            x.ofLp a * gaussPLTubeCovMatrix D τ φ hφ a b * x.ofLp b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hBentry a b]
            ring
  rw [hmat, ← hnorm2]
  symm
  rw [← hBnorm]
  have hPsub : ∀ w, P w = (T ∘L (ContinuousLinearMap.adjoint T)) w - w := fun w => rfl
  rw [hPsub v, inner_sub_right]
  have hTT : ⟪v, (T ∘L (ContinuousLinearMap.adjoint T)) v⟫_ℝ =
      ‖(ContinuousLinearMap.adjoint T) v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    rw [ContinuousLinearMap.comp_apply]
    calc ⟪v, T ((ContinuousLinearMap.adjoint T) v)⟫_ℝ
        = ⟪v, (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T))
            ((ContinuousLinearMap.adjoint T) v)⟫_ℝ := by
              rw [ContinuousLinearMap.adjoint_adjoint]
      _ = ⟪(ContinuousLinearMap.adjoint T) v,
            (ContinuousLinearMap.adjoint T) v⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [hTT]
  have hvv : ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
  rw [hvv]
  ring

/-- `1 + B` is positive semidefinite: its eigenvalues are at least `-1`. -/
lemma one_add_gaussPLTubeCovMatrix_eigenvalues_nonneg
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a))) :
    ∀ i : Fin l,
      0 ≤ 1 + (gaussPLTubeCovMatrix_isHermitian D τ φ hφ).eigenvalues i := by
  intro i
  set hB := gaussPLTubeCovMatrix_isHermitian D τ φ hφ
  set B := gaussPLTubeCovMatrix D τ φ hφ
  let b : EuclideanSpace ℝ (Fin l) := hB.eigenvectorBasis i
  have hnorm : ‖b‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
  have hquad := matQuad_one_add_gaussPLTubeCovMatrix D τ φ hφ horth b
  have hpos : 0 ≤ matQuad (1 + B) b := by
    rw [hquad]; positivity
  have hmul : B *ᵥ b.ofLp = hB.eigenvalues i • b.ofLp := by
    simpa [b, B, hB] using hB.mulVec_eigenvectorBasis i
  have hBval : matQuad B b = hB.eigenvalues i := by
    rw [matQuad]
    have hcoord : Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B b =
        hB.eigenvalues i • b := by
      apply WithLp.ofLp_injective
      simpa using hmul
    rw [hcoord, inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
    norm_num
  have h1val : matQuad (1 : Matrix (Fin l) (Fin l) ℝ) b = 1 := by
    rw [matQuad]
    have hcoord : Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
        (1 : Matrix (Fin l) (Fin l) ℝ) b = b := by
      simp [Matrix.toEuclideanCLM]
    rw [hcoord, real_inner_self_eq_norm_sq, hnorm]
    norm_num
  have hval : matQuad (1 + B) b = 1 + hB.eigenvalues i := by
    rw [matQuad_add, h1val, hBval]
  rw [← hval]
  exact hpos

end TubeMatrix

/-! ## Spectral square root of `1 + B` and the covariance-`1+B` law -/

section SpectralGaussian

variable {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)

/-- The spectral square root `U * diag(√(1+λ_i)) * Uᵀ` of `1 + B`. -/
noncomputable def sqrtCovMatrix : Matrix (Fin l) (Fin l) ℝ :=
  (hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) *
    diagonal (fun i => Real.sqrt (1 + hB.eigenvalues i)) *
      (hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)ᵀ

lemma sqrtCovMatrix_transpose : (sqrtCovMatrix B hB)ᵀ = sqrtCovMatrix B hB := by
  set U : Matrix (Fin l) (Fin l) ℝ := (hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  set D : Matrix (Fin l) (Fin l) ℝ := diagonal (fun i => Real.sqrt (1 + hB.eigenvalues i))
  have hD : Dᵀ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, Matrix.diagonal_apply, hij, Ne.symm hij]
  change (U * D * Uᵀ)ᵀ = U * D * Uᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD]
  simp only [Matrix.mul_assoc]

lemma sqrtCovMatrix_mul_self (hpos : ∀ i : Fin l, 0 ≤ 1 + hB.eigenvalues i) :
    sqrtCovMatrix B hB * sqrtCovMatrix B hB = 1 + B := by
  classical
  set U : Matrix (Fin l) (Fin l) ℝ := (hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  set D : Matrix (Fin l) (Fin l) ℝ := diagonal (fun i => Real.sqrt (1 + hB.eigenvalues i))
  set D0 : Matrix (Fin l) (Fin l) ℝ := diagonal (fun i => hB.eigenvalues i)
  have hstar : star U = Uᵀ := by ext i j; simp
  have hU : Uᵀ * U = 1 := by
    have h : star U * U = (1 : Matrix (Fin l) (Fin l) ℝ) := by
      have := congrArg Subtype.val (Unitary.star_mul_self hB.eigenvectorUnitary)
      simpa [U] using this
    rwa [hstar] at h
  have hU' : U * Uᵀ = 1 := by
    have h : U * star U = (1 : Matrix (Fin l) (Fin l) ℝ) := by
      have := congrArg Subtype.val (mul_inv_cancel hB.eigenvectorUnitary)
      simpa [U] using this
    rwa [hstar] at h
  have hBexpr : B = U * D0 * Uᵀ := by
    have h := hB.spectral_theorem
    have hEq : B = U * D0 * star U := by
      simpa [U, D0, Unitary.conjStarAlgAut_apply] using h
    simpa [hstar] using hEq
  have hD2 : D * D = diagonal (fun i => 1 + hB.eigenvalues i) := by
    change diagonal (fun i => Real.sqrt (1 + hB.eigenvalues i)) *
      diagonal (fun i => Real.sqrt (1 + hB.eigenvalues i)) = _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hpos i)
  have hDsum : diagonal (fun i : Fin l => 1 + hB.eigenvalues i) = 1 + D0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D0]
    · simp [D0, Matrix.one_apply, hij, Ne.symm hij]
  have hSmul : U * (1 + D0) * Uᵀ = U * Uᵀ + U * D0 * Uᵀ := by
    simp only [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
  have hfinal : U * D * Uᵀ * (U * D * Uᵀ) = 1 + B := by
    calc U * D * Uᵀ * (U * D * Uᵀ)
        = U * D * (Uᵀ * U) * D * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * D * D * Uᵀ := by rw [hU]; simp only [Matrix.mul_one]
      _ = U * (D * D) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => 1 + hB.eigenvalues i) * Uᵀ := by rw [hD2]
      _ = U * (1 + D0) * Uᵀ := by rw [hDsum]
      _ = U * Uᵀ + U * D0 * Uᵀ := hSmul
      _ = 1 + B := by rw [hU', ← hBexpr]
  simpa [sqrtCovMatrix, U, D] using hfinal

lemma toEuclideanCLM_sqrtCovMatrix_eigenvectorBasis (i : Fin l) :
    Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (sqrtCovMatrix B hB)
        (hB.eigenvectorBasis i) =
      Real.sqrt (1 + hB.eigenvalues i) • hB.eigenvectorBasis i := by
  classical
  set U : Matrix (Fin l) (Fin l) ℝ := (hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  set D : Matrix (Fin l) (Fin l) ℝ := diagonal (fun i => Real.sqrt (1 + hB.eigenvalues i))
  set b := hB.eigenvectorBasis i
  have hstar : star U = Uᵀ := by ext a c; simp
  have hcol : b.ofLp = Matrix.col U i := by
    ext a
    simp [U, b, Matrix.col, hB.eigenvectorUnitary_apply]
  have hUstar : Uᵀ *ᵥ (Matrix.col U i) = Pi.single i (1 : ℝ) := by
    have h := hB.star_eigenvectorUnitary_mulVec i
    simpa [U, b, hstar, Matrix.col] using h
  have hmulvec : (sqrtCovMatrix B hB) *ᵥ b.ofLp =
      Real.sqrt (1 + hB.eigenvalues i) • b.ofLp := by
    rw [hcol]
    calc (U * D * Uᵀ) *ᵥ Matrix.col U i
        = U *ᵥ (D *ᵥ (Uᵀ *ᵥ Matrix.col U i)) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = U *ᵥ (D *ᵥ Pi.single i (1 : ℝ)) := by rw [hUstar]
      _ = U *ᵥ (Real.sqrt (1 + hB.eigenvalues i) • Pi.single i (1 : ℝ)) := by
            rw [Matrix.diagonal_mulVec_single]
            congr 1
            ext j
            by_cases hij : j = i
            · subst hij; simp
            · simp [Pi.single_eq_of_ne hij]
      _ = Real.sqrt (1 + hB.eigenvalues i) • (U *ᵥ Pi.single i (1 : ℝ)) := by
            rw [Matrix.mulVec_smul]
      _ = Real.sqrt (1 + hB.eigenvalues i) • Matrix.col U i := by
            rw [Matrix.mulVec_single_one]
      _ = Real.sqrt (1 + hB.eigenvalues i) • b.ofLp := by rw [hcol]
  apply WithLp.ofLp_injective
  simpa [sqrtCovMatrix, U, D, Matrix.mul_assoc] using hmulvec

/-- The spectral Gaussian law with covariance `1 + B` is the pushforward of
`stdGaussian` by the spectral square root `sqrtCovMatrix`. -/
lemma ProofsB.eigenGaussianLaw_eq_map_stdGaussian :
    ProofsB.eigenGaussianLaw B hB =
      (stdGaussian (EuclideanSpace ℝ (Fin l))).map
        (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (sqrtCovMatrix B hB)) := by
  classical
  set b := hB.eigenvectorBasis
  set L : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (sqrtCovMatrix B hB)
  set Tb : (Fin l → ℝ) → EuclideanSpace ℝ (Fin l) := fun x => ∑ i, x i • b i
  set Ts : (Fin l → ℝ) → EuclideanSpace ℝ (Fin l) :=
    fun x => ∑ i, (Real.sqrt (1 + hB.eigenvalues i) * x i) • b i
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin l)) =
      (Measure.pi (fun _ : Fin l => gaussianReal 0 1)).map Tb := by
    simpa [Tb, b] using ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b
  have hpi : Measure.pi (fun _ : Fin l => gaussianReal 0 1) = ProofsB.stdNormalPi l := rfl
  have hTb_meas : Measurable Tb := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_pi_apply i).smul_const (b i)
  have hL_meas : Measurable L := L.continuous.measurable
  have hcomp : L ∘ Tb = Ts := by
    funext x
    simp only [Function.comp_apply, Tb, Ts, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show L (b i) = Real.sqrt (1 + hB.eigenvalues i) • b i from
      toEuclideanCLM_sqrtCovMatrix_eigenvectorBasis B hB i]
    rw [smul_smul, mul_comm]
  unfold ProofsB.eigenGaussianLaw
  rw [hstd, ← hpi]
  rw [Measure.map_map hL_meas hTb_meas]
  rw [hcomp]

lemma ProofsB.eigenGaussianLaw_integral_id :
    ∫ y, y ∂(ProofsB.eigenGaussianLaw B hB) = 0 := by
  classical
  set L : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (sqrtCovMatrix B hB)
  rw [ProofsB.eigenGaussianLaw_eq_map_stdGaussian]
  change ∫ y, id y ∂(Measure.map (⇑L) (stdGaussian (EuclideanSpace ℝ (Fin l)))) = 0
  rw [integral_map L.measurable.aemeasurable measurable_id.aestronglyMeasurable]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin l) => x)
      (stdGaussian (EuclideanSpace ℝ (Fin l))) :=
    IsGaussian.memLp_two_id.integrable (by simp)
  simp only [id_eq]
  rw [ContinuousLinearMap.integral_comp_comm L hint, integral_id_stdGaussian]
  simp

lemma ProofsB.eigenGaussianLaw_memLp_id :
    MemLp id 2 (ProofsB.eigenGaussianLaw B hB) := by
  classical
  set L : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (sqrtCovMatrix B hB)
  rw [ProofsB.eigenGaussianLaw_eq_map_stdGaussian]
  exact (memLp_map_measure_iff (μ := stdGaussian (EuclideanSpace ℝ (Fin l)))
    (f := L) (g := id) measurable_id.aestronglyMeasurable
    L.continuous.measurable.aemeasurable).2 (by
      simpa [Function.comp_def] using
        L.comp_memLp' (p := 2) (μ := stdGaussian (EuclideanSpace ℝ (Fin l)))
          IsGaussian.memLp_two_id)

/-- Second moments of the spectral covariance-`1+B` Gaussian law. -/
lemma ProofsB.eigenGaussianLaw_covariance (hpos : ∀ i : Fin l, 0 ≤ 1 + hB.eigenvalues i)
    (u v : EuclideanSpace ℝ (Fin l)) :
    ∫ y, ⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ ∂(ProofsB.eigenGaussianLaw B hB) =
      ⟪u, Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (1 + B) v⟫_ℝ := by
  classical
  set Sm : Matrix (Fin l) (Fin l) ℝ := sqrtCovMatrix B hB
  set L : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) Sm
  have hmean := ProofsB.eigenGaussianLaw_integral_id B hB
  have hmem := ProofsB.eigenGaussianLaw_memLp_id B hB
  have hcov_apply : covarianceBilin (ProofsB.eigenGaussianLaw B hB) u v =
      ∫ y, ⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ ∂(ProofsB.eigenGaussianLaw B hB) := by
    rw [covarianceBilin_apply hmem]
    have hmean' : (∫ y, id y ∂ProofsB.eigenGaussianLaw B hB) = 0 := hmean
    rw [hmean']
    simp
  rw [← hcov_apply]
  rw [ProofsB.eigenGaussianLaw_eq_map_stdGaussian B hB]
  rw [covarianceBilin_map (μ := stdGaussian (EuclideanSpace ℝ (Fin l)))
    IsGaussian.memLp_two_id L u v]
  rw [covarianceBilin_stdGaussian]
  -- `L† = L` and `L ∘ L = toEuclideanCLM (1+B)`.
  have hstarSm : star Sm = Sm := by
    rw [show star Sm = Smᵀ from rfl]
    exact sqrtCovMatrix_transpose B hB
  have hstarL : star L = L := by
    have hmap : star L = Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (star Sm) := by
      change star (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) Sm) = _
      exact (map_star (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)) Sm).symm
    rw [hmap, hstarSm]
  have hadj : ContinuousLinearMap.adjoint L = L := by
    rw [← ContinuousLinearMap.star_eq_adjoint L, hstarL]
  have hmulL : L * L = Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (1 + B) := by
    change Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) Sm *
      Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) Sm = _
    rw [← map_mul (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)) Sm Sm]
    congr 1
    exact sqrtCovMatrix_mul_self B hB hpos
  rw [innerSL_apply_apply]
  rw [hadj]
  calc ⟪L u, L v⟫_ℝ = ⟪u, (ContinuousLinearMap.adjoint L) (L v)⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_right L u (L v)).symm
    _ = ⟪u, L (L v)⟫_ℝ := by rw [hadj]
    _ = ⟪u, (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (1 + B)) v⟫_ℝ := by
          rw [show L (L v) = (L * L) v from rfl, hmulL]


lemma stdGaussian_inner_mul (u v : EuclideanSpace ℝ (Fin l)) :
    ∫ y, ⟪u, y⟫_ℝ * ⟪v, y⟫_ℝ ∂(stdGaussian (EuclideanSpace ℝ (Fin l))) =
      ⟪u, v⟫_ℝ := by
  classical
  have hmean : (∫ y, id y ∂(stdGaussian (EuclideanSpace ℝ (Fin l)))) = 0 :=
    integral_id_stdGaussian
  have hmem : MemLp id 2 (stdGaussian (EuclideanSpace ℝ (Fin l))) :=
    IsGaussian.memLp_two_id
  have hcov := covarianceBilin_apply (μ := stdGaussian (EuclideanSpace ℝ (Fin l))) hmem u v
  have hmean' : (∫ y, id y ∂(stdGaussian (EuclideanSpace ℝ (Fin l)))) = 0 := hmean
  rw [hmean'] at hcov
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at hcov
  simpa using hcov.symm

/-- Coordinate second moments of `stdGaussian` on Euclidean space. -/
lemma stdGaussian_coord_second (a b : Fin l) :
    ∫ y : EuclideanSpace ℝ (Fin l), y.ofLp a * y.ofLp b
        ∂(stdGaussian (EuclideanSpace ℝ (Fin l))) =
      if a = b then (1 : ℝ) else 0 := by
  classical
  have h := stdGaussian_inner_mul (l := l)
    (WithLp.toLp 2 ((Pi.single a (1 : ℝ) : Fin l → ℝ))) (WithLp.toLp 2 ((Pi.single b (1 : ℝ) : Fin l → ℝ)))
  have hleft : ∀ y : EuclideanSpace ℝ (Fin l),
      ⟪WithLp.toLp 2 ((Pi.single a (1 : ℝ) : Fin l → ℝ)), y⟫_ℝ *
        ⟪WithLp.toLp 2 ((Pi.single b (1 : ℝ) : Fin l → ℝ)), y⟫_ℝ = y.ofLp a * y.ofLp b := by
    intro y
    congr 1
    · rw [PiLp.inner_apply]
      simp [Pi.single_apply, mul_comm]
    · rw [PiLp.inner_apply]
      simp [Pi.single_apply, mul_comm]
  have hright : ⟪WithLp.toLp 2 ((Pi.single a (1 : ℝ) : Fin l → ℝ)),
      WithLp.toLp 2 ((Pi.single b (1 : ℝ) : Fin l → ℝ))⟫_ℝ = if a = b then (1 : ℝ) else 0 := by
    rw [PiLp.inner_apply]
    simp [Pi.single_apply]
  simp_rw [hleft] at h
  rw [hright] at h
  exact h

/-- Coordinate second moments of the spectral covariance-`1+B` Gaussian law. -/
lemma ProofsB.eigenGaussianLaw_coord_second
    (hpos : ∀ i : Fin l, 0 ≤ 1 + hB.eigenvalues i) (a b : Fin l) :
    ∫ y : EuclideanSpace ℝ (Fin l), y.ofLp a * y.ofLp b
        ∂(ProofsB.eigenGaussianLaw B hB) =
      (1 + B) a b := by
  classical
  have h := ProofsB.eigenGaussianLaw_covariance B hB hpos
    (WithLp.toLp 2 ((Pi.single a (1 : ℝ) : Fin l → ℝ))) (WithLp.toLp 2 ((Pi.single b (1 : ℝ) : Fin l → ℝ)))
  have hleft : ∀ y : EuclideanSpace ℝ (Fin l),
      ⟪WithLp.toLp 2 ((Pi.single a (1 : ℝ) : Fin l → ℝ)), y⟫_ℝ *
        ⟪WithLp.toLp 2 ((Pi.single b (1 : ℝ) : Fin l → ℝ)), y⟫_ℝ = y.ofLp a * y.ofLp b := by
    intro y
    congr 1
    · rw [PiLp.inner_apply]
      simp [Pi.single_apply, mul_comm]
    · rw [PiLp.inner_apply]
      simp [Pi.single_apply, mul_comm]
  have hright : ⟪WithLp.toLp 2 ((Pi.single a (1 : ℝ) : Fin l → ℝ)),
      Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (1 + B)
        (WithLp.toLp 2 ((Pi.single b (1 : ℝ) : Fin l → ℝ)))⟫_ℝ = (1 + B) a b := by
    rw [Matrix.inner_toEuclideanCLM]
    simp [dotProduct, Matrix.mulVec, Matrix.one_apply, Pi.single_apply]
  simp_rw [hleft] at h
  rw [hright] at h
  exact h

end SpectralGaussian

end

end RieszChaos

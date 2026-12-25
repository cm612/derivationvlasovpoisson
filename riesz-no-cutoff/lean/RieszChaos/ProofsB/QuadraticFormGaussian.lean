module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Pi
public import RieszChaos.Loss.MatrixTools
public import RieszChaos.Proofs.GaussianMGF
public import RieszChaos.Proofs.GaussianAffinityTest
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Gaussian quadratic-form exponential moments and tails

Finite-dimensional Gaussian quadratic forms: exponential moment bound from
`gaussian_quadratic_mgf_bound`, and the resulting one-sided tail bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal

namespace RieszChaos.PathLossMixture

noncomputable section

variable {l : ℕ}

/-- The quadratic form of a real matrix on Euclidean space. -/
def matQuad (B : Matrix (Fin l) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l)) : ℝ :=
  ⟪x, Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x⟫

lemma matQuad_eq_dot (B : Matrix (Fin l) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l)) :
    matQuad B x = x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) := by
  rw [matQuad, Matrix.inner_toEuclideanCLM]

lemma matQuad_neg (B : Matrix (Fin l) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l)) :
    matQuad (-B) x = -matQuad B x := by
  simp [matQuad]

lemma matQuad_add (B C : Matrix (Fin l) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l)) :
    matQuad (B + C) x = matQuad B x + matQuad C x := by
  simp [matQuad, inner_add_right]

lemma matQuad_smul (c : ℝ) (B : Matrix (Fin l) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l)) :
    matQuad (c • B) x = c * matQuad B x := by
  simp [matQuad, map_smul, inner_smul_right]

/-- Norm preservation of an orthogonal matrix as an operator on Euclidean space. -/
lemma norm_toEuclideanCLM_ortho (U : Matrix (Fin l) (Fin l) ℝ) (hU : Uᵀ * U = 1)
    (x : EuclideanSpace ℝ (Fin l)) :
    ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x‖ = ‖x‖ := by
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ i, (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x) i =
        (U *ᵥ x.ofLp) i := by
      intro i
      rfl
    simp_rw [hcoord]
    rw [← RieszChaos.sum_sq_eq_dotProduct (U *ᵥ x.ofLp), ← RieszChaos.sum_sq_eq_dotProduct x.ofLp]
    simpa using RieszChaos.dotProduct_mulVec_unitary_of_mul_transpose hU x.ofLp x.ofLp
  have h1 := norm_nonneg (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x)
  have h2 := norm_nonneg x
  nlinarith [sq_abs (‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x‖ - ‖x‖)]


/-- Characteristic function of the pushforward by a continuous linear map. -/
lemma charFun_map_clm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : E →L[ℝ] F) (μ : Measure E) [IsFiniteMeasure μ] (t : F) :
    charFun (μ.map f) t = charFun μ ((ContinuousLinearMap.adjoint f) t) := by
  rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- The standard Gaussian measure on Euclidean space is invariant under an
orthogonal matrix. -/
lemma stdGaussian_map_ortho (U : Matrix (Fin l) (Fin l) ℝ) (hU : Uᵀ * U = 1) :
    Measure.map (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U)
        (stdGaussian (EuclideanSpace ℝ (Fin l))) =
      stdGaussian (EuclideanSpace ℝ (Fin l)) := by
  have hUtU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, charFun_apply]
  rw [integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin l)))
    (φ := fun x => Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x)
    (f := fun y => Complex.exp (↑⟪y, t⟫ * Complex.I)) (by fun_prop) (by fun_prop)]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin l),
      ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x, t⟫ =
        ⟪x, Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) Uᵀ t⟫ := by
    intro x
    calc ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x, t⟫
        = ⟪t, Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x⟫ := real_inner_comm _ _
      _ = t.ofLp ⬝ᵥ U *ᵥ x.ofLp := Matrix.inner_toEuclideanCLM (n := Fin l) U t x
      _ = x.ofLp ⬝ᵥ Uᵀ *ᵥ t.ofLp :=
            (Matrix.dotProduct_transpose_mulVec U x.ofLp t.ofLp).symm
      _ = ⟪x, Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) Uᵀ t⟫ :=
            (Matrix.inner_toEuclideanCLM (n := Fin l) Uᵀ x t).symm
  simp_rw [hinner]
  rw [← charFun_apply (μ := stdGaussian (EuclideanSpace ℝ (Fin l)))
      (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) Uᵀ t),
    ← charFun_apply (μ := stdGaussian (EuclideanSpace ℝ (Fin l))) t]
  rw [charFun_stdGaussian, charFun_stdGaussian]
  have hnorm : ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) Uᵀ t‖ = ‖t‖ :=
    norm_toEuclideanCLM_ortho Uᵀ hUtU t
  rw [hnorm]

/-- Change of variables under an orthogonal matrix for the standard Gaussian. -/
lemma integral_stdGaussian_comp_ortho (U : Matrix (Fin l) (Fin l) ℝ) (hU : Uᵀ * U = 1)
    (f : EuclideanSpace ℝ (Fin l) → ℝ)
    (hf : AEStronglyMeasurable f (stdGaussian (EuclideanSpace ℝ (Fin l)))) :
    ∫ x, f (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin l))) =
      ∫ x, f x ∂(stdGaussian (EuclideanSpace ℝ (Fin l))) := by
  rw [← integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin l)))
    (φ := fun x => Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x) (f := f)
    (by fun_prop) (by rwa [stdGaussian_map_ortho U hU])]
  rw [stdGaussian_map_ortho U hU]

/-- Diagonal quadratic form of a Hermitian matrix in its eigenbasis. -/
lemma matQuad_unitary_diagonal (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (y : EuclideanSpace ℝ (Fin l)) :
    matQuad B (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
        (hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) y) =
      ∑ i, hB.eigenvalues i * (y i) ^ 2 := by
  rw [matQuad_eq_dot]
  set U : Matrix (Fin l) (Fin l) ℝ := (hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  set D : Matrix (Fin l) (Fin l) ℝ := diagonal (fun i => hB.eigenvalues i)
  set x : Fin l → ℝ := y.ofLp
  have hstar : star U = Uᵀ := by
    ext i j
    simp
  have hspec := hB.spectral_theorem
  have hEq : B = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hspec
  have hBexpr : B = U * D * Uᵀ := by simpa [hstar] using hEq
  have hU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    simpa [U, hstar] using this
  have hcoord : (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
      (hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) y).ofLp = U *ᵥ x := rfl
  rw [hcoord]
  have hxax : (U *ᵥ x) ⬝ᵥ (B *ᵥ (U *ᵥ x)) = x ⬝ᵥ ((Uᵀ * B * U) *ᵥ x) := by
    calc (U *ᵥ x) ⬝ᵥ (B *ᵥ (U *ᵥ x))
        = (B *ᵥ (U *ᵥ x)) ⬝ᵥ (U *ᵥ x) := dotProduct_comm _ _
      _ = x ⬝ᵥ (Uᵀ *ᵥ (B *ᵥ (U *ᵥ x))) :=
          (Matrix.dotProduct_transpose_mulVec U x (B *ᵥ (U *ᵥ x))).symm
      _ = x ⬝ᵥ ((Uᵀ * B * U) *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hD : Uᵀ * B * U = D := by
    rw [hBexpr]
    calc Uᵀ * (U * D * Uᵀ) * U
        = (Uᵀ * U) * D * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = D := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  rw [hxax, hD]
  simp [D, dotProduct, mulVec, Matrix.diagonal_apply, sq]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma trace_eq_sum_eigenvalues (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian) :
    B.trace = ∑ i, hB.eigenvalues i := by
  simpa using hB.trace_eq_sum_eigenvalues

lemma sum_eigen_sq_eq_frobenius (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian) :
    ∑ i, (hB.eigenvalues i) ^ 2 = ∑ a, ∑ b, (B a b) ^ 2 := by
  set U : Matrix (Fin l) (Fin l) ℝ := (hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  set D : Matrix (Fin l) (Fin l) ℝ := diagonal (fun i => hB.eigenvalues i)
  have hstar : star U = Uᵀ := by ext i j; simp
  have hU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    simpa [U, hstar] using this
  have hBexpr : B = U * D * Uᵀ := by
    have h := hB.spectral_theorem
    have hEq : B = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply] using h
    simpa [hstar] using hEq
  have hBsymm : ∀ a b : Fin l, B b a = B a b := by
    intro a b
    simpa using hB.apply a b
  have htrsq : (B * B).trace = ∑ a, ∑ b, (B a b) ^ 2 := by
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro a _
    rw [diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [hBsymm a b, sq]
  have hmul : B * B = U * (D * D) * Uᵀ := by
    rw [hBexpr]
    calc (U * D * Uᵀ) * (U * D * Uᵀ)
        = U * D * (Uᵀ * U) * D * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * (D * D) * Uᵀ := by rw [hU]; simp [Matrix.mul_assoc]
  have htraceq : (B * B).trace = (D * D).trace := by
    rw [hmul]
    calc (U * (D * D) * Uᵀ).trace
        = (Uᵀ * (U * (D * D))).trace := by
          rw [show U * (D * D) * Uᵀ = (U * (D * D)) * Uᵀ from rfl, Matrix.trace_mul_comm]
      _ = (D * D).trace := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hDtr : (D * D).trace = ∑ i, (hB.eigenvalues i) ^ 2 := by
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [diag_apply, Matrix.mul_apply]
    simp [D, Matrix.diagonal_apply, sq]
  rw [← htrsq, htraceq, hDtr]

/-- Exponential moment of a Gaussian quadratic form for a Hermitian matrix whose
eigenvalues are at most `1` in absolute value. -/
lemma gaussian_quadratic_mgf_std (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (hBop : ∀ i, |hB.eigenvalues i| ≤ 1) {b : ℝ} (hb : |b| ≤ 1 / 4) :
    (∫ x : EuclideanSpace ℝ (Fin l),
        Real.exp (b * (matQuad B x - B.trace)) ∂(stdGaussian (EuclideanSpace ℝ (Fin l))))
      ≤ Real.exp (2 * b ^ 2 * ∑ a, ∑ c, (B a c) ^ 2) := by
  classical
  set U : Matrix (Fin l) (Fin l) ℝ := (hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  have hstar : star U = Uᵀ := by ext i j; simp
  have hU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    simpa [U, hstar] using this
  -- change variables x = U y
  let F : EuclideanSpace ℝ (Fin l) → ℝ := fun x =>
    Real.exp (b * (matQuad B x - B.trace))
  have hFcont : Continuous F := by
    unfold F matQuad
    fun_prop
  have hFasm : AEStronglyMeasurable F (stdGaussian (EuclideanSpace ℝ (Fin l))) :=
    hFcont.aestronglyMeasurable
  rw [← integral_stdGaussian_comp_ortho U hU F hFasm]
  -- express the integral in the eigenbasis
  have hdiag : ∀ y : EuclideanSpace ℝ (Fin l),
      matQuad B (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U y) =
        ∑ i, hB.eigenvalues i * (y i) ^ 2 :=
    fun y => matQuad_unitary_diagonal B hB y
  simp_rw [F, hdiag]
  rw [trace_eq_sum_eigenvalues B hB]
  -- change to product measure
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
  rw [integral_map (μ := Measure.pi (fun _ : Fin l => gaussianReal 0 1))
    (φ := WithLp.toLp 2)
    (f := fun y : EuclideanSpace ℝ (Fin l) =>
      Real.exp (b * (∑ i, hB.eigenvalues i * (y i) ^ 2 - ∑ i, hB.eigenvalues i)))
    (by fun_prop) (by fun_prop)]
  -- rewrite the exponent as a sum of 1D terms
  have hexp : ∀ x : Fin l → ℝ,
      b * (∑ i, hB.eigenvalues i * x i ^ 2 - ∑ i, hB.eigenvalues i) =
        ∑ i, b * hB.eigenvalues i * (x i ^ 2 - 1) := by
    intro x
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hexp, Real.exp_sum]
  -- factor the integral
  have hint : ∀ i : Fin l, Integrable
      (fun x : ℝ => Real.exp (b * hB.eigenvalues i * (x ^ 2 - 1))) (gaussianReal 0 1) := by
    intro i
    have hle : |b * hB.eigenvalues i| ≤ 1 / 4 := by
      have h1 : |b| * |hB.eigenvalues i| ≤ (1 / 4) * 1 :=
        mul_le_mul hb (hBop i) (abs_nonneg _) (by norm_num)
      rw [abs_mul]
      nlinarith
    have ht : (0 : ℝ) < 1 - 2 * (b * hB.eigenvalues i) * ((1 : ℝ≥0) : ℝ) := by
      have h1 := (abs_le.mp hle).1
      have h2 := (abs_le.mp hle).2
      norm_num
      linarith
    have h := Proofs.gaussian_quadratic_integrable (m := 0) (v := 1) (t := b * hB.eigenvalues i)
      (by norm_num) ht
    have heq : (fun x : ℝ => Real.exp (b * hB.eigenvalues i * (x ^ 2 - 1))) =
        (fun x : ℝ => Real.exp (-(b * hB.eigenvalues i)) *
          Real.exp ((b * hB.eigenvalues i) * x ^ 2)) := by
      funext x
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact h.const_mul _
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun i (x : ℝ) => Real.exp (b * hB.eigenvalues i * (x ^ 2 - 1)))]
  -- apply the 1D bound
  have hbnd : ∀ i : Fin l,
      (∫ x : ℝ, Real.exp (b * hB.eigenvalues i * (x ^ 2 - 1)) ∂gaussianReal 0 1) ≤
        Real.exp (2 * (b * hB.eigenvalues i) ^ 2) := by
    intro i
    have hle : |b * hB.eigenvalues i| ≤ 1 / 4 := by
      have h1 : |b| * |hB.eigenvalues i| ≤ (1 / 4) * 1 :=
        mul_le_mul hb (hBop i) (abs_nonneg _) (by norm_num)
      rw [abs_mul]
      nlinarith
    simpa [mul_assoc] using Proofs.gaussian_quadratic_mgf_bound_proof (b * hB.eigenvalues i) hle
  -- compare product of exponentials
  have hprod2 : ∏ i : Fin l, Real.exp (2 * (b * hB.eigenvalues i) ^ 2) =
      Real.exp (2 * b ^ 2 * ∑ i, (hB.eigenvalues i) ^ 2) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← sum_eigen_sq_eq_frobenius B hB, ← hprod2]
  have hprod : ∀ s : Finset (Fin l),
      ∏ i ∈ s, (∫ x : ℝ, Real.exp (b * hB.eigenvalues i * (x ^ 2 - 1)) ∂gaussianReal 0 1) ≤
        ∏ i ∈ s, Real.exp (2 * (b * hB.eigenvalues i) ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hfa : 0 ≤ ∫ x : ℝ, Real.exp (b * hB.eigenvalues a * (x ^ 2 - 1))
            ∂gaussianReal 0 1 := integral_nonneg (fun x => (Real.exp_pos _).le)
        have hga : 0 ≤ Real.exp (2 * (b * hB.eigenvalues a) ^ 2) := (Real.exp_pos _).le
        have hfs : 0 ≤ ∏ i ∈ s, ∫ x : ℝ, Real.exp (b * hB.eigenvalues i * (x ^ 2 - 1))
            ∂gaussianReal 0 1 :=
          Finset.prod_nonneg (fun i _ => integral_nonneg (fun x => (Real.exp_pos _).le))
        exact mul_le_mul (hbnd a) ih hfs hga
  simpa using hprod Finset.univ

/-- The exponent of a diagonalized Gaussian quadratic form factors as a sum
of one-dimensional terms. -/
lemma exp_quadratic_diag_eq_prod (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (b : ℝ) (x : Fin l → ℝ) :
    Real.exp (b * (∑ i, hB.eigenvalues i * x i ^ 2 - ∑ i, hB.eigenvalues i)) =
      ∏ i : Fin l, Real.exp (b * hB.eigenvalues i * (x i ^ 2 - 1)) := by
  have hexp : b * (∑ i, hB.eigenvalues i * x i ^ 2 - ∑ i, hB.eigenvalues i) =
      ∑ i, b * hB.eigenvalues i * (x i ^ 2 - 1) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hexp, Real.exp_sum]

/-- Integrability of the exponential of a Gaussian quadratic form for the
standard Gaussian measure. -/
lemma integrable_exp_matQuad_std (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (hBop : ∀ i, |hB.eigenvalues i| ≤ 1) {b : ℝ} (hb : |b| ≤ 1 / 4) :
    Integrable (fun x : EuclideanSpace ℝ (Fin l) =>
        Real.exp (b * (matQuad B x - B.trace)))
      (stdGaussian (EuclideanSpace ℝ (Fin l))) := by
  classical
  set U : Matrix (Fin l) (Fin l) ℝ := (hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  have hstar : star U = Uᵀ := by ext i j; simp
  have hU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    simpa [U, hstar] using this
  -- coordinate integrability
  have hcoord : ∀ i : Fin l, Integrable
      (fun x : ℝ => Real.exp (b * hB.eigenvalues i * (x ^ 2 - 1))) (gaussianReal 0 1) := by
    intro i
    have hle : |b * hB.eigenvalues i| ≤ 1 / 4 := by
      have h1 : |b| * |hB.eigenvalues i| ≤ (1 / 4) * 1 :=
        mul_le_mul hb (hBop i) (abs_nonneg _) (by norm_num)
      rw [abs_mul]
      nlinarith
    have ht : (0 : ℝ) < 1 - 2 * (b * hB.eigenvalues i) * ((1 : ℝ≥0) : ℝ) := by
      have h1 := (abs_le.mp hle).1
      have h2 := (abs_le.mp hle).2
      norm_num
      linarith
    have h := Proofs.gaussian_quadratic_integrable (m := 0) (v := 1) (t := b * hB.eigenvalues i)
      (by norm_num) ht
    have heq : (fun x : ℝ => Real.exp (b * hB.eigenvalues i * (x ^ 2 - 1))) =
        (fun x : ℝ => Real.exp (-(b * hB.eigenvalues i)) *
          Real.exp ((b * hB.eigenvalues i) * x ^ 2)) := by
      funext x
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact h.const_mul _
  -- integrability on product space
  have hint_pi : Integrable (fun x : Fin l → ℝ =>
      Real.exp (b * (∑ i, hB.eigenvalues i * x i ^ 2 - ∑ i, hB.eigenvalues i)))
      (Measure.pi (fun _ : Fin l => gaussianReal 0 1)) := by
    have hprod := Integrable.fintype_prod (μ := fun _ : Fin l => gaussianReal 0 1)
      (f := fun i (x : ℝ) => Real.exp (b * hB.eigenvalues i * (x ^ 2 - 1))) hcoord
    have hfun : (fun x : Fin l → ℝ =>
        Real.exp (b * (∑ i, hB.eigenvalues i * x i ^ 2 - ∑ i, hB.eigenvalues i))) =
        fun x : Fin l → ℝ => ∏ i : Fin l,
          Real.exp (b * hB.eigenvalues i * (x i ^ 2 - 1)) := by
      funext x
      exact exp_quadratic_diag_eq_prod B hB b x
    rw [hfun]
    exact hprod
  -- move from product space to Euclidean space and use the orthogonal change of variables
  have hdiag : ∀ x : EuclideanSpace ℝ (Fin l),
      Real.exp (b * (matQuad B (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x) - B.trace)) =
        Real.exp (b * (∑ i, hB.eigenvalues i * (x i) ^ 2 - ∑ i, hB.eigenvalues i)) := by
    intro x
    rw [matQuad_unitary_diagonal B hB x, trace_eq_sum_eigenvalues B hB]
  -- first prove integrability of the diagonal function on stdGaussian
  have hdiag_int : Integrable (fun y : EuclideanSpace ℝ (Fin l) =>
      Real.exp (b * (∑ i, hB.eigenvalues i * (y i) ^ 2 - ∑ i, hB.eigenvalues i)))
      (stdGaussian (EuclideanSpace ℝ (Fin l))) := by
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
    exact (MeasureTheory.integrable_map_measure (μ := Measure.pi (fun _ : Fin l => gaussianReal 0 1))
      (f := WithLp.toLp 2)
      (g := fun y : EuclideanSpace ℝ (Fin l) =>
        Real.exp (b * (∑ i, hB.eigenvalues i * (y i) ^ 2 - ∑ i, hB.eigenvalues i)))
      (by fun_prop) (by fun_prop)).mpr hint_pi
  -- push through the orthogonal transformation
  let F : EuclideanSpace ℝ (Fin l) → ℝ := fun x =>
    Real.exp (b * (matQuad B x - B.trace))
  have hFdiag : F ∘ (fun x => Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x) =
      fun y : EuclideanSpace ℝ (Fin l) =>
        Real.exp (b * (∑ i, hB.eigenvalues i * (y i) ^ 2 - ∑ i, hB.eigenvalues i)) := by
    funext x
    exact hdiag x
  have hmapU := stdGaussian_map_ortho U hU
  have hcomp : Integrable (F ∘ (fun x => Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x))
      (stdGaussian (EuclideanSpace ℝ (Fin l))) := by
    rw [hFdiag]
    exact hdiag_int
  have hFcont : Continuous F := by
    unfold F matQuad
    fun_prop
  have hres := (MeasureTheory.integrable_map_measure
    (μ := stdGaussian (EuclideanSpace ℝ (Fin l)))
    (f := fun x => Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) U x)
    (g := F) hFcont.aestronglyMeasurable (by fun_prop)).mpr hcomp
  rwa [hmapU] at hres

/-- Upper Chernoff tail of a Gaussian quadratic form. -/
lemma stdGaussian_quadratic_upper_tail (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (hBop : ∀ i, |hB.eigenvalues i| ≤ 1) {a b : ℝ} (_ha : 0 < a) (hb0 : 0 < b)
    (hb : b ≤ 1 / 4) :
    (stdGaussian (EuclideanSpace ℝ (Fin l))).real
        {x : EuclideanSpace ℝ (Fin l) | a < matQuad B x - B.trace} ≤
      Real.exp (-(b * a) + 2 * b ^ 2 * ∑ i, hB.eigenvalues i ^ 2) := by
  have hbabs : |b| ≤ 1 / 4 := by rw [abs_of_pos hb0]; exact hb
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin l) =>
      Real.exp (b * (matQuad B x - B.trace))) (stdGaussian (EuclideanSpace ℝ (Fin l))) :=
    integrable_exp_matQuad_std B hB hBop hbabs
  have h1 := measure_ge_le_exp_mul_mgf (μ := stdGaussian (EuclideanSpace ℝ (Fin l)))
    (X := fun x => matQuad B x - B.trace) (ε := a) hb0.le hint
  have hsub : {x : EuclideanSpace ℝ (Fin l) | a < matQuad B x - B.trace} ⊆
      {x : EuclideanSpace ℝ (Fin l) | a ≤ matQuad B x - B.trace} := by
    intro x hx
    change a < matQuad B x - B.trace at hx
    exact le_of_lt hx
  have hmeas : (stdGaussian (EuclideanSpace ℝ (Fin l))).real
      {x : EuclideanSpace ℝ (Fin l) | a < matQuad B x - B.trace} ≤
      (stdGaussian (EuclideanSpace ℝ (Fin l))).real
      {x : EuclideanSpace ℝ (Fin l) | a ≤ matQuad B x - B.trace} :=
    measureReal_mono hsub
  refine hmeas.trans (h1.trans ?_)
  rw [mgf]
  have hmgf : (∫ x, Real.exp (b * (matQuad B x - B.trace))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin l)))) ≤
      Real.exp (2 * b ^ 2 * ∑ i, hB.eigenvalues i ^ 2) := by
    have h := gaussian_quadratic_mgf_std B hB hBop (by rw [abs_of_pos hb0]; exact hb)
    rwa [← sum_eigen_sq_eq_frobenius B hB] at h
  calc Real.exp (-b * a) * (∫ x, Real.exp (b * (matQuad B x - B.trace))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin l))))
      ≤ Real.exp (-b * a) * Real.exp (2 * b ^ 2 * ∑ i, hB.eigenvalues i ^ 2) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(b * a) + 2 * b ^ 2 * ∑ i, hB.eigenvalues i ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- Lower Chernoff tail of a Gaussian quadratic form. -/
lemma stdGaussian_quadratic_lower_tail (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (hBop : ∀ i, |hB.eigenvalues i| ≤ 1) {a b : ℝ} (_ha : 0 < a) (hb0 : b < 0)
    (hb : -1 / 4 ≤ b) :
    (stdGaussian (EuclideanSpace ℝ (Fin l))).real
        {x : EuclideanSpace ℝ (Fin l) | matQuad B x - B.trace < -a} ≤
      Real.exp (-(b * (-a)) + 2 * b ^ 2 * ∑ i, hB.eigenvalues i ^ 2) := by
  have hbabs : |b| ≤ 1 / 4 := by
    rw [abs_of_neg hb0]; linarith
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin l) =>
      Real.exp (b * (matQuad B x - B.trace))) (stdGaussian (EuclideanSpace ℝ (Fin l))) :=
    integrable_exp_matQuad_std B hB hBop hbabs
  have h1 := measure_le_le_exp_mul_mgf (μ := stdGaussian (EuclideanSpace ℝ (Fin l)))
    (X := fun x => matQuad B x - B.trace) (ε := -a) hb0.le hint
  have hsub : {x : EuclideanSpace ℝ (Fin l) | matQuad B x - B.trace < -a} ⊆
      {x : EuclideanSpace ℝ (Fin l) | matQuad B x - B.trace ≤ -a} := by
    intro x hx
    change matQuad B x - B.trace < -a at hx
    exact le_of_lt hx
  have hmeas := measureReal_mono (μ := stdGaussian (EuclideanSpace ℝ (Fin l))) hsub
  refine hmeas.trans (h1.trans ?_)
  rw [mgf]
  have hmgf : (∫ x, Real.exp (b * (matQuad B x - B.trace))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin l)))) ≤
      Real.exp (2 * b ^ 2 * ∑ i, hB.eigenvalues i ^ 2) := by
    have h := gaussian_quadratic_mgf_std B hB hBop hbabs
    rwa [← sum_eigen_sq_eq_frobenius B hB] at h
  calc Real.exp (-b * (-a)) * (∫ x, Real.exp (b * (matQuad B x - B.trace))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin l))))
      ≤ Real.exp (-b * (-a)) * Real.exp (2 * b ^ 2 * ∑ i, hB.eigenvalues i ^ 2) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(b * (-a)) + 2 * b ^ 2 * ∑ i, hB.eigenvalues i ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- Concrete quadratic-form tails at deviation `S/3`. -/
lemma stdGaussian_quadratic_tails (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (hBop : ∀ i, |hB.eigenvalues i| ≤ 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin l))).real
        {x : EuclideanSpace ℝ (Fin l) |
          (∑ a, ∑ c, (B a c) ^ 2) / 3 < matQuad B x - B.trace} ≤
        Real.exp (-((∑ a, ∑ c, (B a c) ^ 2) / 72)) ∧
    (stdGaussian (EuclideanSpace ℝ (Fin l))).real
        {x : EuclideanSpace ℝ (Fin l) |
          matQuad B x - B.trace < -((∑ a, ∑ c, (B a c) ^ 2) / 3)} ≤
        Real.exp (-((∑ a, ∑ c, (B a c) ^ 2) / 72)) := by
  set S : ℝ := ∑ a, ∑ c, (B a c) ^ 2 with hSdef
  have hSnn : 0 ≤ S := by
    rw [hSdef]
    apply Finset.sum_nonneg; intro a _
    apply Finset.sum_nonneg; intro c _
    positivity
  set μ := stdGaussian (EuclideanSpace ℝ (Fin l)) with hμdef
  by_cases hS0 : S = 0
  · constructor
    · have hle : μ.real {x : EuclideanSpace ℝ (Fin l) | S / 3 < matQuad B x - B.trace} ≤ 1 := by
        have h := measureReal_mono (μ := μ) (Set.subset_univ
          {x : EuclideanSpace ℝ (Fin l) | S / 3 < matQuad B x - B.trace})
        exact h.trans_eq (by simp)
      have hexp : Real.exp (-(S / 72)) = 1 := by rw [hS0]; simp
      rw [hexp]
      exact hle
    · have hle : μ.real {x : EuclideanSpace ℝ (Fin l) | matQuad B x - B.trace < -(S / 3)} ≤ 1 := by
        have h := measureReal_mono (μ := μ) (Set.subset_univ
          {x : EuclideanSpace ℝ (Fin l) | matQuad B x - B.trace < -(S / 3)})
        exact h.trans_eq (by simp)
      have hexp : Real.exp (-(S / 72)) = 1 := by rw [hS0]; simp
      rw [hexp]
      exact hle
  · have hSpos : 0 < S := lt_of_le_of_ne hSnn (Ne.symm hS0)
    constructor
    · have h := stdGaussian_quadratic_upper_tail (B := B) (hB := hB) (hBop := hBop)
        (a := S / 3) (b := 1 / 12) (by positivity) (by norm_num) (by norm_num)
      have hsum : ∑ i, hB.eigenvalues i ^ 2 = S := by
        rw [sum_eigen_sq_eq_frobenius B hB, hSdef]
      rw [hsum] at h
      have hexp : -(S / 72) = -(1 / 12 * (S / 3)) + 2 * (1 / 12 : ℝ) ^ 2 * S := by ring
      rw [hexp]
      exact h
    · have h := stdGaussian_quadratic_lower_tail (B := B) (hB := hB) (hBop := hBop)
        (a := S / 3) (b := -(1 / 12)) (by positivity) (by norm_num) (by norm_num)
      have hsum : ∑ i, hB.eigenvalues i ^ 2 = S := by
        rw [sum_eigen_sq_eq_frobenius B hB, hSdef]
      rw [hsum] at h
      have hexp : -(S / 72) = -(-(1 / 12 : ℝ) * (-(S / 3))) + 2 * (-(1 / 12)) ^ 2 * S := by ring
      rw [hexp]
      exact h

end

end RieszChaos.PathLossMixture

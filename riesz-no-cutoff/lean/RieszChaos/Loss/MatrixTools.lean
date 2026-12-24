module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-!
# Finite-dimensional Gram-matrix and functional-calculus toolkit

Abstract, total finite-dimensional support layer for the Gate 2b B13/B15
linear-algebra interfaces (and reusable elsewhere).  It contains no headline
statement from `Loss/Tubes.lean` or `Information/Posterior.lean`.

Source connection: `lem:tubes` proof in
`Coulomb-subcritical-rev1.tex`, TeX 2351–2357, uses (i) centring of the bump
family, (ii) the Gram matrix of the centred family being comparable to the
identity, (iii) its inverse square root giving an orthonormal family while
preserving estimates up to constants, and (iv) absorption of the
Hilbert–Schmidt `O(t^2)` error by the main `√(t log m)` term.  The lemmas
below provide exactly those finite-dimensional interfaces in reusable form:
`gram_centreAgainst_eq`, `exists_gramComparable_iff_linearIndependent`,
`orthonormalize`/`gram_orthonormalize_eq_one`, and
`entryNormSq_lower_of_add`/`finiteSchatten4Norm_le_entryNorm`.

Main contents:
* `matCfc`, `matSqrt`, `matInvSqrt`, `matSupportIndicator`: total real-matrix
  functional calculus via Mathlib's Hermitian CFC, with the positive-definite
  square-root/inverse-square-root identities and the positive-semidefinite
  pseudoinverse-projection identities.
* `combine`, `gram_combine`, `combine_comp`: finite linear combinations of a
  family of vectors in a real inner-product space and the congruent Gram-matrix
  formula `gram (C v) = C * gram v * Cᵀ`.
* `orthonormalize v hG`: the Gram inverse-square-root orthonormalisation
  `v ↦ G^{-1/2} v` when `G = Matrix.gram ℝ v` is positive definite, with
  `Matrix.gram ℝ (orthonormalize v hG) = 1`.
* `centreAgainst e v`: orthogonal centring against a unit vector `e`, with the
  rank-one Gram correction formula.
* `GramLowerBound`/`GramComparable` and the equivalence between a positive
  Gram lower bound and linear independence of a finite family.
* `entryNorm`, `entryNormSq`, `testMatrix` and the elementary entrywise
  `ℓ²` triangle/absorption inequalities used when absorbing an error matrix
  into a larger test-matrix contribution.

All definitions are total (no junk proofs inside definitions); all proofs use
only standard axioms.
-/

@[expose] public section

open Matrix Unitary
open scoped InnerProduct InnerProductSpace MatrixOrder

namespace RieszChaos

/-! ## Matrix continuous functional calculus -/

section MatrixFunctionalCalculus

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Total real matrix functional calculus: apply a real function `f` to a
square real matrix via Mathlib's Hermitian continuous functional calculus.
For a non-Hermitian matrix the ambient `cfc` takes its total fallback value
`0`; every theorem below assumes Hermitian, positive-semidefinite, or
positive-definite input as appropriate. -/
noncomputable def matCfc (A : Matrix n n ℝ) (f : ℝ → ℝ) : Matrix n n ℝ :=
  cfc f A

/-- Total square root `A ↦ A^{1/2}` on real matrices via `matCfc`. -/
noncomputable def matSqrt (A : Matrix n n ℝ) : Matrix n n ℝ :=
  matCfc A Real.sqrt

/-- Total Moore–Penrose-type inverse square root `A ↦ A^{-1/2}` on real
matrices: the function is `(√x)⁻¹` with the total convention `0⁻¹ = 0` at the
zero eigenvalue. -/
noncomputable def matInvSqrt (A : Matrix n n ℝ) : Matrix n n ℝ :=
  matCfc A (fun x => (Real.sqrt x)⁻¹)

/-- Indicator of the nonzero spectrum, used as the projection onto the range
of a positive-semidefinite matrix.  It is `1` in the positive-definite case
and `0` at zero eigenvalues. -/
noncomputable def matSupportIndicator (A : Matrix n n ℝ) : Matrix n n ℝ :=
  matCfc A (fun x => if x = 0 then 0 else 1)

lemma matCfc_mul (A : Matrix n n ℝ) (f g : ℝ → ℝ) :
    matCfc A (fun x => f x * g x) = matCfc A f * matCfc A g := by
  unfold matCfc
  exact cfc_mul (f := f) (g := g) (a := A)
    ((A.finite_spectrum).continuousOn f) ((A.finite_spectrum).continuousOn g)

lemma matCfc_congr (A : Matrix n n ℝ) {f g : ℝ → ℝ}
    (h : Set.EqOn f g (spectrum ℝ A)) : matCfc A f = matCfc A g :=
  cfc_congr h

lemma matCfc_id (A : Matrix n n ℝ) (hA : A.IsHermitian) : matCfc A id = A := by
  unfold matCfc
  exact cfc_id ℝ A hA.isSelfAdjoint

lemma matCfc_one (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    matCfc A (fun _ => (1 : ℝ)) = 1 := by
  unfold matCfc
  exact cfc_const_one ℝ A hA.isSelfAdjoint

lemma matCfc_isHermitian (A : Matrix n n ℝ) (f : ℝ → ℝ) :
    (matCfc A f).IsHermitian :=
  cfc_predicate f A

lemma matCfc_transpose_eq (A : Matrix n n ℝ) (f : ℝ → ℝ) :
    (matCfc A f)ᵀ = matCfc A f := by
  have h := matCfc_isHermitian A f
  unfold Matrix.IsHermitian at h
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

lemma matCfc_comm (A : Matrix n n ℝ) (f g : ℝ → ℝ) :
    matCfc A f * matCfc A g = matCfc A g * matCfc A f := by
  rw [← matCfc_mul, ← matCfc_mul]
  apply matCfc_congr
  intro x _
  ring

lemma spectrum_nonneg_of_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {x : ℝ} (hx : x ∈ spectrum ℝ A) : 0 ≤ x := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  exact hA.eigenvalues_nonneg i

lemma matCfc_nonneg (A : Matrix n n ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ spectrum ℝ A, 0 ≤ f x) : (matCfc A f).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg hf

lemma matSqrt_posSemidef (A : Matrix n n ℝ) : (matSqrt A).PosSemidef := by
  apply matCfc_nonneg
  intro x _
  exact Real.sqrt_nonneg x

lemma matInvSqrt_posSemidef (A : Matrix n n ℝ) : (matInvSqrt A).PosSemidef := by
  apply matCfc_nonneg
  intro x _
  exact inv_nonneg.mpr (Real.sqrt_nonneg x)

lemma matSupportIndicator_posSemidef (A : Matrix n n ℝ) :
    (matSupportIndicator A).PosSemidef := by
  apply matCfc_nonneg
  intro x _
  by_cases hx : x = 0 <;> simp [hx]

lemma matSqrt_mul_self_of_posSemidef (A : Matrix n n ℝ) (hA : A.PosSemidef) :
    matSqrt A * matSqrt A = A := by
  unfold matSqrt
  rw [← matCfc_mul]
  calc
    matCfc A (fun x : ℝ => Real.sqrt x * Real.sqrt x) = matCfc A id := by
      apply matCfc_congr
      intro x hx
      simp only [id]
      exact Real.mul_self_sqrt (spectrum_nonneg_of_posSemidef hA hx)
    _ = A := matCfc_id A hA.isHermitian

lemma matSqrt_mul_invSqrt_of_posSemidef (A : Matrix n n ℝ) (hA : A.PosSemidef) :
    matSqrt A * matInvSqrt A = matSupportIndicator A := by
  unfold matSqrt matInvSqrt matSupportIndicator
  rw [← matCfc_mul]
  apply matCfc_congr
  intro x hx
  have hx0 : 0 ≤ x := spectrum_nonneg_of_posSemidef hA hx
  change Real.sqrt x * (Real.sqrt x)⁻¹ = (if x = 0 then 0 else 1)
  by_cases hxzero : x = 0
  · simp [hxzero]
  · have hsqrt : Real.sqrt x ≠ 0 := (Real.sqrt_ne_zero hx0).mpr hxzero
    simp [hxzero, mul_inv_cancel₀ hsqrt]

lemma matInvSqrt_mul_sqrt_of_posSemidef (A : Matrix n n ℝ) (hA : A.PosSemidef) :
    matInvSqrt A * matSqrt A = matSupportIndicator A := by
  unfold matInvSqrt matSqrt
  rw [matCfc_comm A (fun x => (Real.sqrt x)⁻¹) Real.sqrt]
  exact matSqrt_mul_invSqrt_of_posSemidef A hA

lemma matSupportIndicator_mul_self (A : Matrix n n ℝ) :
    matSupportIndicator A * matSupportIndicator A = matSupportIndicator A := by
  unfold matSupportIndicator
  rw [← matCfc_mul]
  apply matCfc_congr
  intro x _
  by_cases hx : x = 0 <;> simp [hx]

lemma matSqrt_mul_supportIndicator (A : Matrix n n ℝ) :
    matSqrt A * matSupportIndicator A = matSqrt A := by
  unfold matSqrt matSupportIndicator
  rw [← matCfc_mul]
  apply matCfc_congr
  intro x _
  by_cases hx : x = 0 <;> simp [hx]

lemma matSupportIndicator_mul_sqrt (A : Matrix n n ℝ) :
    matSupportIndicator A * matSqrt A = matSqrt A := by
  unfold matSupportIndicator matSqrt
  rw [matCfc_comm A (fun x => if x = 0 then (0 : ℝ) else 1) Real.sqrt]
  exact matSqrt_mul_supportIndicator A

lemma matSupportIndicator_eq_one_of_posDef (A : Matrix n n ℝ) (hA : A.PosDef) :
    matSupportIndicator A = 1 := by
  unfold matSupportIndicator
  calc
    matCfc A (fun x => if x = 0 then 0 else 1) = matCfc A (fun _ => (1 : ℝ)) := by
      apply matCfc_congr
      intro x hx
      have hxne : x ≠ 0 := by
        rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
        rcases hx with ⟨i, rfl⟩
        exact (hA.eigenvalues_pos i).ne'
      simp [hxne]
    _ = 1 := matCfc_one A hA.isHermitian

/-- Pseudoinverse projection identity for positive-semidefinite matrices:
`A^{-1/2} A A^{-1/2}` is the spectral support projection of `A`. -/
lemma matInvSqrt_mul_gram_mul_invSqrt_of_posSemidef (A : Matrix n n ℝ)
    (hA : A.PosSemidef) :
    matInvSqrt A * A * matInvSqrt A = matSupportIndicator A := by
  have hSS : matSqrt A * matSqrt A = A := matSqrt_mul_self_of_posSemidef A hA
  have hST : matSqrt A * matInvSqrt A = matSupportIndicator A :=
    matSqrt_mul_invSqrt_of_posSemidef A hA
  have hTS : matInvSqrt A * matSqrt A = matSupportIndicator A :=
    matInvSqrt_mul_sqrt_of_posSemidef A hA
  calc
    matInvSqrt A * A * matInvSqrt A
        = matInvSqrt A * (matSqrt A * matSqrt A) * matInvSqrt A := by
            conv_lhs => enter [1, 2]; rw [← hSS]
    _ = (matInvSqrt A * matSqrt A) * (matSqrt A * matInvSqrt A) := by
            simp only [Matrix.mul_assoc]
    _ = matSupportIndicator A * matSupportIndicator A := by rw [hTS, hST]
    _ = matSupportIndicator A := matSupportIndicator_mul_self A

/-- Positive-definite square-root/inverse-square-root inverse identities. -/
lemma matSqrt_mul_invSqrt_of_posDef (A : Matrix n n ℝ) (hA : A.PosDef) :
    matSqrt A * matInvSqrt A = 1 := by
  rw [matSqrt_mul_invSqrt_of_posSemidef A hA.posSemidef,
    matSupportIndicator_eq_one_of_posDef A hA]

lemma matInvSqrt_mul_sqrt_of_posDef (A : Matrix n n ℝ) (hA : A.PosDef) :
    matInvSqrt A * matSqrt A = 1 := by
  rw [matInvSqrt_mul_sqrt_of_posSemidef A hA.posSemidef,
    matSupportIndicator_eq_one_of_posDef A hA]

/-- Positive-definite inverse-square-root identity
`A^{-1/2} A A^{-1/2} = 1`. -/
lemma matInvSqrt_mul_gram_mul_invSqrt_of_posDef (A : Matrix n n ℝ) (hA : A.PosDef) :
    matInvSqrt A * A * matInvSqrt A = 1 := by
  rw [matInvSqrt_mul_gram_mul_invSqrt_of_posSemidef A hA.posSemidef,
    matSupportIndicator_eq_one_of_posDef A hA]

/-- Transposed form of the positive-definite inverse-square-root identity. -/
lemma matInvSqrt_mul_gram_mul_transpose_of_posDef (A : Matrix n n ℝ) (hA : A.PosDef) :
    matInvSqrt A * A * (matInvSqrt A)ᵀ = 1 := by
  have hT : (matInvSqrt A)ᵀ = matInvSqrt A := by
    unfold matInvSqrt
    exact matCfc_transpose_eq A _
  rw [hT]
  exact matInvSqrt_mul_gram_mul_invSqrt_of_posDef A hA

end MatrixFunctionalCalculus

/-! ## Gram matrices, linear combinations, orthonormalisation -/

section GramCombination

variable {ι κ : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear combination of a finite family `v : ι → E` with coefficient matrix
`C : Matrix κ ι ℝ`: `(combine C v) a = ∑ b, C a b • v b`. -/
noncomputable def combine (C : Matrix κ ι ℝ) (v : ι → E) : κ → E :=
  fun a => ∑ b, C a b • v b

lemma combine_apply (C : Matrix κ ι ℝ) (v : ι → E) (a : κ) :
    combine C v a = ∑ b, C a b • v b := rfl

/-- Congruence formula for Gram matrices of finite linear combinations:
`gram (C v) = C * gram v * Cᵀ`. -/
lemma gram_combine (C : Matrix κ ι ℝ) (v : ι → E) :
    Matrix.gram ℝ (combine C v) = C * Matrix.gram ℝ v * Cᵀ := by
  ext a b
  rw [Matrix.gram_apply]
  have hrow : (C * Matrix.gram ℝ v * Cᵀ) a b =
      star (C a) ⬝ᵥ (Matrix.gram ℝ v *ᵥ fun d => C b d) := by
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.gram_apply, star_trivial,
      Finset.mul_sum, mul_left_comm, mul_comm]
    rw [Finset.sum_comm]
  rw [hrow]
  simp only [combine_apply]
  rw [← Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) v (fun c => C a c) (fun d => C b d)]

lemma combine_comp (C : Matrix κ ι ℝ) (D : Matrix ι ι ℝ) (v : ι → E) :
    combine C (combine D v) = combine (C * D) v := by
  funext a
  simp only [combine_apply]
  calc
    (∑ b, C a b • ∑ c, D b c • v c)
        = ∑ b, ∑ c, (C a b * D b c) • v c := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro c _
          rw [smul_smul]
    _ = ∑ c, ∑ b, (C a b * D b c) • v c := by rw [Finset.sum_comm]
    _ = ∑ c, (∑ b, C a b * D b c) • v c := by
          apply Finset.sum_congr rfl
          intro c _
          rw [Finset.sum_smul]
    _ = ∑ c, (C * D) a c • v c := by
          simp [Matrix.mul_apply]

/-- Gram inverse-square-root orthonormalisation of a finite family whose Gram
matrix is positive definite. -/
noncomputable def orthonormalize [DecidableEq ι] (v : ι → E)
    (_hG : (Matrix.gram ℝ v).PosDef) : ι → E :=
  combine (matInvSqrt (Matrix.gram ℝ v)) v

/-- The Gram matrix of `orthonormalize v hG` is the identity. -/
lemma gram_orthonormalize_eq_one [DecidableEq ι] (v : ι → E)
    (hG : (Matrix.gram ℝ v).PosDef) :
    Matrix.gram ℝ (orthonormalize v hG) = 1 := by
  unfold orthonormalize
  rw [gram_combine]
  exact matInvSqrt_mul_gram_mul_transpose_of_posDef (Matrix.gram ℝ v) hG

/-- The orthonormalised family is orthonormal. -/
lemma orthonormal_orthonormalize [DecidableEq ι] (v : ι → E)
    (hG : (Matrix.gram ℝ v).PosDef) :
    Orthonormal ℝ (orthonormalize v hG) := by
  rw [← Matrix.gram_eq_one_iff_orthonormal]
  exact gram_orthonormalize_eq_one v hG

end GramCombination

/-! ## Orthogonal centring -/

section Centring

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal centring of a family against a vector `e`:
`v i ↦ v i - ⟪e, v i⟫ e`.  When `‖e‖ = 1`, this subtracts the component along
the unit constant vector `e` (the abstract form of centring against `f₀`). -/
noncomputable def centreAgainst (e : E) (v : ι → E) : ι → E :=
  fun i => v i - ⟪e, v i⟫_ℝ • e

lemma inner_centreAgainst (e : E) (he : ‖e‖ = 1) (v : ι → E) (i : ι) :
    ⟪e, centreAgainst e v i⟫_ℝ = 0 := by
  simp [centreAgainst, inner_sub_right, inner_smul_right, he]

lemma inner_centreAgainst_right (e : E) (he : ‖e‖ = 1) (v : ι → E) (i : ι) :
    ⟪centreAgainst e v i, e⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact inner_centreAgainst e he v i

/-- Rank-one Gram correction formula for orthogonal centring:
`gram (centreAgainst e v) = gram v - c cᵀ`, where `c i = ⟪e, v i⟫`. -/
lemma gram_centreAgainst_eq [Fintype ι] [DecidableEq ι] (e : E) (he : ‖e‖ = 1)
    (v : ι → E) :
    Matrix.gram ℝ (centreAgainst e v) =
      Matrix.gram ℝ v - Matrix.of (fun i j => ⟪e, v i⟫_ℝ * ⟪e, v j⟫_ℝ) := by
  ext i j
  simp [centreAgainst, Matrix.gram_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, he, real_inner_comm]

lemma gram_centreAgainst_posSemidef [Fintype ι] (e : E) (v : ι → E) :
    (Matrix.gram ℝ (centreAgainst e v)).PosSemidef :=
  Matrix.posSemidef_gram ℝ _

end Centring

/-! ## Spectral lower and upper Gram bounds -/

section GramBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A positive lower bound for the quadratic form of `G` in the standard
Euclidean norm. -/
def GramLowerBound (G : Matrix n n ℝ) (c : ℝ) : Prop :=
  0 < c ∧ ∀ x : n → ℝ, c * ∑ i, x i ^ 2 ≤ star x ⬝ᵥ (G *ᵥ x)

/-- Two-sided comparability of a matrix quadratic form with the standard
Euclidean squared norm. -/
def GramComparable (G : Matrix n n ℝ) (c C : ℝ) : Prop :=
  0 < c ∧ 0 < C ∧
    ∀ x : n → ℝ,
      c * ∑ i, x i ^ 2 ≤ star x ⬝ᵥ (G *ᵥ x) ∧
        star x ⬝ᵥ (G *ᵥ x) ≤ C * ∑ i, x i ^ 2

lemma spectral_eq {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℝ) *
      diagonal (fun i => hA.eigenvalues i) * star (hA.eigenvectorUnitary : Matrix n n ℝ) := by
  have h := hA.spectral_theorem
  rw [conjStarAlgAut_apply] at h
  simpa using h

lemma dotProduct_mulVec_unitary_of_mul_transpose {U : Matrix n n ℝ} (hU : Uᵀ * U = 1)
    (y z : n → ℝ) : (U *ᵥ y) ⬝ᵥ (U *ᵥ z) = y ⬝ᵥ z := by
  calc
    (U *ᵥ y) ⬝ᵥ (U *ᵥ z) = (U *ᵥ y) ᵥ* U ⬝ᵥ z := by
      rw [Matrix.dotProduct_mulVec]
    _ = Uᵀ *ᵥ (U *ᵥ y) ⬝ᵥ z := by rw [← Matrix.mulVec_transpose U (U *ᵥ y)]
    _ = (Uᵀ * U) *ᵥ y ⬝ᵥ z := by rw [Matrix.mulVec_mulVec]
    _ = y ⬝ᵥ z := by rw [hU, Matrix.one_mulVec]

lemma eigenvectorUnitary_transpose_mul_self {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
  change star (hA.eigenvectorUnitary : Matrix n n ℝ) * (hA.eigenvectorUnitary : Matrix n n ℝ) = 1
  exact Unitary.coe_star_mul_self hA.eigenvectorUnitary

lemma eigenvectorUnitary_mul_transpose {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℝ) * (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
  change (hA.eigenvectorUnitary : Matrix n n ℝ) * star (hA.eigenvectorUnitary : Matrix n n ℝ) = 1
  exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

lemma eigenvectorUnitary_mulVec_star_mulVec {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    (hA.eigenvectorUnitary : Matrix n n ℝ) *ᵥ
      (star (hA.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec]
  change ((hA.eigenvectorUnitary : Matrix n n ℝ) *
    (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ) *ᵥ x = x
  rw [eigenvectorUnitary_mul_transpose hA, Matrix.one_mulVec]

lemma dotProduct_mulVec_unitary {A : Matrix n n ℝ} (hA : A.IsHermitian) (y z : n → ℝ) :
    (hA.eigenvectorUnitary : Matrix n n ℝ) *ᵥ y ⬝ᵥ
      (hA.eigenvectorUnitary : Matrix n n ℝ) *ᵥ z = y ⬝ᵥ z :=
  dotProduct_mulVec_unitary_of_mul_transpose (eigenvectorUnitary_transpose_mul_self hA) y z

/-- Diagonalisation of the quadratic form in the orthonormal eigenbasis of a
Hermitian matrix. -/
lemma quad_eigen {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    star x ⬝ᵥ (A *ᵥ x) =
      ∑ i, hA.eigenvalues i * ((star (hA.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) i) ^ 2 := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  let D : Matrix n n ℝ := diagonal (fun i => hA.eigenvalues i)
  let y : n → ℝ := star U *ᵥ x
  have hAeq : A = U * D * star U := spectral_eq hA
  have hUy : U *ᵥ y = x := eigenvectorUnitary_mulVec_star_mulVec hA x
  have hstep1 : star x ⬝ᵥ (A *ᵥ x) = star x ⬝ᵥ ((U * D * star U) *ᵥ x) := by
    rw [hAeq]
  have hx : star x = U *ᵥ y := by
    rw [show star x = x by simp, hUy]
  calc
    star x ⬝ᵥ (A *ᵥ x) = star x ⬝ᵥ ((U * D * star U) *ᵥ x) := hstep1
    _ = (U *ᵥ y) ⬝ᵥ (U *ᵥ (D *ᵥ y)) := by
      rw [hx]
      congr 1
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = y ⬝ᵥ (D *ᵥ y) := dotProduct_mulVec_unitary hA y (D *ᵥ y)
    _ = ∑ i, hA.eigenvalues i * y i ^ 2 := by
      simp [D, y, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, sq, mul_left_comm]

omit [DecidableEq n] in
lemma sum_sq_eq_dotProduct (x : n → ℝ) : x ⬝ᵥ x = ∑ i, x i ^ 2 := by
  simp [dotProduct, sq]

lemma normSq_eq_unitary_y {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    ∑ i, x i ^ 2 = ∑ i, ((star (hA.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) i) ^ 2 := by
  set y : n → ℝ := star (hA.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x
  have hUy : (hA.eigenvectorUnitary : Matrix n n ℝ) *ᵥ y = x :=
    eigenvectorUnitary_mulVec_star_mulVec hA x
  have hUtU := eigenvectorUnitary_transpose_mul_self hA
  have hdot1 : (hA.eigenvectorUnitary : Matrix n n ℝ) *ᵥ y ⬝ᵥ
      (hA.eigenvectorUnitary : Matrix n n ℝ) *ᵥ y = y ⬝ᵥ y :=
    dotProduct_mulVec_unitary_of_mul_transpose hUtU y y
  rw [hUy] at hdot1
  rw [← sum_sq_eq_dotProduct x, ← sum_sq_eq_dotProduct y]
  exact hdot1

/-- Every positive-definite finite matrix admits a positive quadratic-form
lower bound. -/
lemma exists_gramLowerBound_of_posDef {G : Matrix n n ℝ} (hG : G.PosDef) :
    ∃ c : ℝ, GramLowerBound G c := by
  by_cases hne : Nonempty n
  · let c : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty
      (fun i => hG.isHermitian.eigenvalues i)
    have hc_pos : 0 < c := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hG.eigenvalues_pos i
    refine ⟨c, hc_pos, ?_⟩
    intro x
    have hquad := quad_eigen hG.isHermitian x
    rw [hquad]
    have hlam : ∀ i ∈ Finset.univ, c ≤ hG.isHermitian.eigenvalues i := by
      intro i _
      exact Finset.inf'_le (fun i => hG.isHermitian.eigenvalues i) (Finset.mem_univ i)
    calc
      c * ∑ i, x i ^ 2 =
          c * ∑ i, ((star (hG.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) i) ^ 2 := by
        rw [normSq_eq_unitary_y hG.isHermitian x]
      _ = ∑ i, c * ((star (hG.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) i) ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ ∑ i, hG.isHermitian.eigenvalues i *
            ((star (hG.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (hlam i hi) (sq_nonneg _)
  · have hE : Finset.univ = (∅ : Finset n) :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
    refine ⟨1, zero_lt_one, ?_⟩
    intro x
    simp [hE, dotProduct]

/-- Every positive-semidefinite finite matrix admits a nonnegative
quadratic-form upper bound. -/
lemma exists_gramUpperBound_of_posSemidef {G : Matrix n n ℝ} (hG : G.PosSemidef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : n → ℝ, star x ⬝ᵥ (G *ᵥ x) ≤ C * ∑ i, x i ^ 2 := by
  by_cases hne : Nonempty n
  · let C : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
      (fun i => hG.isHermitian.eigenvalues i)
    have hC_nonneg : 0 ≤ C := by
      obtain ⟨i0⟩ := hne
      exact le_trans (hG.eigenvalues_nonneg i0)
        (Finset.le_sup' (fun i => hG.isHermitian.eigenvalues i) (Finset.mem_univ i0))
    refine ⟨C, hC_nonneg, ?_⟩
    intro x
    have hquad := quad_eigen hG.isHermitian x
    rw [hquad]
    have hlam : ∀ i ∈ Finset.univ, hG.isHermitian.eigenvalues i ≤ C := by
      intro i _
      exact Finset.le_sup' (fun i => hG.isHermitian.eigenvalues i) (Finset.mem_univ i)
    calc
      ∑ i, hG.isHermitian.eigenvalues i *
            ((star (hG.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) i) ^ 2
          ≤ ∑ i, C * ((star (hG.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (hlam i hi) (sq_nonneg _)
      _ = C * ∑ i, ((star (hG.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) i) ^ 2 := by
        rw [Finset.mul_sum]
      _ = C * ∑ i, x i ^ 2 := by
        rw [normSq_eq_unitary_y hG.isHermitian x]
  · have hE : Finset.univ = (∅ : Finset n) :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
    refine ⟨0, le_refl 0, ?_⟩
    intro x
    simp [hE, dotProduct]

omit [DecidableEq n] in
/-- A positive lower bound implies positive definiteness of a
positive-semidefinite matrix. -/
lemma posDef_of_gramLowerBound {G : Matrix n n ℝ} (hG : G.PosSemidef) {c : ℝ}
    (hc : GramLowerBound G c) : G.PosDef := by
  rcases hc with ⟨hc_pos, h⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hG.isHermitian, ?_⟩
  intro x hx
  have hsum_pos : 0 < ∑ i, x i ^ 2 := by
    have hne0 : ∑ i, x i ^ 2 ≠ 0 := by
      intro h0
      apply hx
      funext i
      exact (Finset.sum_sq_eq_zero_iff Finset.univ x).mp h0 i (Finset.mem_univ i)
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (x i)) (Ne.symm hne0)
  exact lt_of_lt_of_le (mul_pos hc_pos hsum_pos) (h x)

/-- A finite family in a real inner-product space has a Gram matrix comparable
to the Euclidean identity exactly when it is linearly independent. -/
lemma exists_gramComparable_iff_linearIndependent {ι : Type*} [Fintype ι]
    [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) :
    (∃ c C : ℝ, GramComparable (Matrix.gram ℝ v) c C) ↔ LinearIndependent ℝ v := by
  constructor
  · rintro ⟨c, C, hc, hC, hcomp⟩
    rw [← Matrix.posDef_gram_iff_linearIndependent]
    apply posDef_of_gramLowerBound (Matrix.posSemidef_gram ℝ v)
    refine ⟨hc, fun x => (hcomp x).1⟩
  · intro hli
    have hG : (Matrix.gram ℝ v).PosDef :=
      (Matrix.posDef_gram_iff_linearIndependent).mpr hli
    obtain ⟨c, hc⟩ := exists_gramLowerBound_of_posDef hG
    obtain ⟨C, hC⟩ := exists_gramUpperBound_of_posSemidef (Matrix.posSemidef_gram ℝ v)
    refine ⟨c, C + 1, hc.1, by linarith, ?_⟩
    intro x
    refine ⟨hc.2 x, ?_⟩
    have hCsq : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    have hle : star x ⬝ᵥ (Matrix.gram ℝ v *ᵥ x) ≤ C * ∑ i, x i ^ 2 := hC.2 x
    nlinarith

end GramBounds

/-! ## Entrywise Euclidean norm and absorption inequalities -/

section EntryNorm

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Flatten a real matrix into `EuclideanSpace ℝ (m × n)`. -/
noncomputable def entryVec (A : Matrix m n ℝ) : EuclideanSpace ℝ (m × n) :=
  (WithLp.toLp 2 (fun p : m × n => A p.1 p.2) : EuclideanSpace ℝ (m × n))

/-- Entrywise Frobenius/`ℓ²` norm of a finite real matrix. -/
noncomputable def entryNorm (A : Matrix m n ℝ) : ℝ := ‖entryVec A‖

/-- Squared entrywise `ℓ²` norm: `∑ i, ∑ j, A i j ^ 2`. -/
noncomputable def entryNormSq (A : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

omit [Fintype m] [Fintype n] in
lemma entryVec_add (A B : Matrix m n ℝ) : entryVec (A + B) = entryVec A + entryVec B := by
  ext p
  simp [entryVec]

omit [Fintype m] [Fintype n] in
lemma entryVec_sub (A B : Matrix m n ℝ) : entryVec (A - B) = entryVec A - entryVec B := by
  ext p
  simp [entryVec]

omit [Fintype m] [Fintype n] in
lemma entryVec_neg (A : Matrix m n ℝ) : entryVec (-A) = -entryVec A := by
  ext p
  simp [entryVec]

omit [Fintype m] [Fintype n] in
lemma entryVec_zero : entryVec (0 : Matrix m n ℝ) = 0 := by
  ext p
  simp [entryVec]

lemma entryNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ entryNorm A := norm_nonneg _

lemma entryNorm_add_le (A B : Matrix m n ℝ) :
    entryNorm (A + B) ≤ entryNorm A + entryNorm B := by
  unfold entryNorm
  rw [entryVec_add]
  exact norm_add_le _ _

lemma entryNorm_norm_sub_le (A B : Matrix m n ℝ) :
    entryNorm A - entryNorm B ≤ entryNorm (A - B) := by
  unfold entryNorm
  rw [entryVec_sub]
  exact norm_sub_norm_le _ _

lemma entryNorm_neg (A : Matrix m n ℝ) : entryNorm (-A) = entryNorm A := by
  unfold entryNorm
  rw [entryVec_neg, norm_neg]

lemma entryNormSq_nonneg (A : Matrix m n ℝ) : 0 ≤ entryNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma entryNorm_sq_eq_entryNormSq (A : Matrix m n ℝ) : entryNorm A ^ 2 = entryNormSq A := by
  unfold entryNorm entryNormSq
  rw [EuclideanSpace.norm_sq_eq]
  simp [entryVec, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]

lemma entryNorm_eq_sqrt_entryNormSq (A : Matrix m n ℝ) :
    entryNorm A = Real.sqrt (entryNormSq A) := by
  rw [← entryNorm_sq_eq_entryNormSq]
  exact (Real.sqrt_sq (entryNorm_nonneg A)).symm

lemma entryNorm_eq_zero_iff (A : Matrix m n ℝ) : entryNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hsq : entryNormSq A = 0 := by
      rw [← entryNorm_sq_eq_entryNormSq, h]
      simp
    have hinner : ∑ j, A i j ^ 2 = 0 := by
      have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, A i j ^ 2 :=
        fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsq i (Finset.mem_univ i)
    exact (Finset.sum_sq_eq_zero_iff Finset.univ (fun j => A i j)).mp hinner j
      (Finset.mem_univ j)
  · intro hA
    rw [hA]
    unfold entryNorm
    rw [entryVec_zero, norm_zero]

/-- Reverse-triangle absorption: if `‖A‖ ≥ α` and `‖E‖ ≤ β ≤ α/2`, then
`‖A + E‖ ≥ α/2`. -/
lemma le_entryNorm_add_of_le_sub {A E : Matrix m n ℝ} {α β : ℝ}
    (hA : α ≤ entryNorm A) (hE : entryNorm E ≤ β) (hβ : β ≤ α / 2) :
    α / 2 ≤ entryNorm (A + E) := by
  have hsub : entryNorm A - entryNorm E ≤ entryNorm (A + E) := by
    have h := entryNorm_norm_sub_le A (-E)
    rw [sub_neg_eq_add, entryNorm_neg] at h
    exact h
  linarith

/-- Squared absorption form of `le_entryNorm_add_of_le_sub`. -/
lemma entryNormSq_lower_of_add {A E : Matrix m n ℝ} {α β : ℝ}
    (hA : α ≤ entryNorm A) (hE : entryNorm E ≤ β) (hβ0 : 0 ≤ β)
    (hβ : β ≤ α / 2) : (α / 2) ^ 2 ≤ entryNormSq (A + E) := by
  have hα0 : 0 ≤ α / 2 := le_trans hβ0 hβ
  have hlow : α / 2 ≤ entryNorm (A + E) := le_entryNorm_add_of_le_sub hA hE hβ
  rw [← entryNorm_sq_eq_entryNormSq]
  exact pow_le_pow_left₀ hα0 hlow 2

/-- The matrix of bilinear test entries `a,b ↦ ⟪v a, D (v b)⟫`. -/
noncomputable def testMatrix {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ι → E) (D : E → E) : Matrix ι ι ℝ :=
  fun a b => ⟪v a, D (v b)⟫_ℝ

lemma entryNormSq_testMatrix {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ι → E) (D : E → E) :
    entryNormSq (testMatrix v D) = ∑ a, ∑ b, |⟪v a, D (v b)⟫_ℝ| ^ 2 := by
  simp [entryNormSq, testMatrix, sq_abs]

end EntryNorm


/-! ## Trace and finite Schatten-4 norm -/

section TraceSchatten

variable {m n : Type*} [Fintype m] [Fintype n]

open scoped Matrix.Norms.Frobenius

/-- The entrywise norm agrees with Mathlib's scoped Frobenius norm on matrices. -/
lemma entryNorm_eq_frobenius (A : Matrix m n ℝ) : entryNorm A = ‖A‖ := by
  rw [entryNorm_eq_sqrt_entryNormSq, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- The Frobenius/entrywise squared norm is the trace of `Aᵀ A`:
`∑ i, ∑ j, A i j² = trace (Aᵀ * A)`. -/
lemma trace_transpose_mul (A : Matrix m n ℝ) :
    (Aᵀ * A).trace = entryNormSq A := by
  calc
    (Aᵀ * A).trace = ∑ i : n, ∑ j : m, A j i * A j i := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    _ = ∑ j : m, ∑ i : n, A j i * A j i := Finset.sum_comm
    _ = entryNormSq A := by
      simp [entryNormSq, sq]

/-- Finite-matrix Schatten-4 norm `‖A‖_{S4} = (trace ((Aᵀ A)²))^{1/4}`,
expressed as `sqrt (entryNorm (Aᵀ * A))`. -/
noncomputable def finiteSchatten4Norm (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (entryNorm (Aᵀ * A))

lemma finiteSchatten4Norm_nonneg (A : Matrix m n ℝ) : 0 ≤ finiteSchatten4Norm A :=
  Real.sqrt_nonneg _

lemma finiteSchatten4Norm_sq (A : Matrix m n ℝ) :
    finiteSchatten4Norm A ^ 2 = entryNorm (Aᵀ * A) :=
  Real.sq_sqrt (entryNorm_nonneg (Aᵀ * A))

lemma finiteSchatten4Norm_eq_zero_iff (A : Matrix m n ℝ) :
    finiteSchatten4Norm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hM : entryNorm (Aᵀ * A) = 0 :=
      (Real.sqrt_eq_zero (entryNorm_nonneg (Aᵀ * A))).mp h
    have hMM : Aᵀ * A = 0 := (entryNorm_eq_zero_iff (Aᵀ * A)).mp hM
    have htrace : entryNormSq A = 0 := by
      rw [← trace_transpose_mul A, hMM]
      simp [Matrix.trace, Matrix.diag]
    have hnorm : entryNorm A = 0 := by
      rw [entryNorm_eq_sqrt_entryNormSq, htrace, Real.sqrt_zero]
    exact (entryNorm_eq_zero_iff A).mp hnorm
  · intro hA
    rw [hA]
    unfold finiteSchatten4Norm
    have hzero : ((0 : Matrix m n ℝ)ᵀ * (0 : Matrix m n ℝ)) = (0 : Matrix n n ℝ) := by simp
    have hz : entryNorm (0 : Matrix n n ℝ) = 0 := (entryNorm_eq_zero_iff _).mpr rfl
    rw [hzero, hz, Real.sqrt_zero]

/-- Frobenius-norm submultiplicativity for `Aᵀ A`:
`‖Aᵀ A‖_F ≤ ‖A‖_F²`, equivalently `trace ((Aᵀ A)²) ≤ (trace (Aᵀ A))²`. -/
lemma entryNorm_transpose_mul_le (A : Matrix m n ℝ) :
    entryNorm (Aᵀ * A) ≤ entryNorm A * entryNorm A := by
  have h1 : entryNorm (Aᵀ * A) = ‖Aᵀ * A‖ := entryNorm_eq_frobenius (Aᵀ * A)
  have h2 : entryNorm A = ‖A‖ := entryNorm_eq_frobenius A
  have h3 : ‖Aᵀ‖ = ‖A‖ := Matrix.frobenius_norm_transpose A
  have hmul := Matrix.frobenius_norm_mul Aᵀ A
  rw [h2]
  calc
    entryNorm (Aᵀ * A) = ‖Aᵀ * A‖ := h1
    _ ≤ ‖Aᵀ‖ * ‖A‖ := hmul
    _ = ‖A‖ * ‖A‖ := by rw [h3]

/-- The finite Schatten-4 norm is dominated by the Frobenius/entrywise norm. -/
lemma finiteSchatten4Norm_le_entryNorm (A : Matrix m n ℝ) :
    finiteSchatten4Norm A ≤ entryNorm A := by
  have hsq : finiteSchatten4Norm A ^ 2 ≤ entryNorm A ^ 2 := by
    rw [finiteSchatten4Norm_sq]
    have h := entryNorm_transpose_mul_le A
    calc
      entryNorm (Aᵀ * A) ≤ entryNorm A * entryNorm A := h
      _ = entryNorm A ^ 2 := by rw [sq]
  exact (sq_le_sq₀ (finiteSchatten4Norm_nonneg A) (entryNorm_nonneg A)).mp hsq

end TraceSchatten

/-! ## Degenerate checks (empty, singleton, zero, singular) -/

section DegenerateChecks

lemma gram_empty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 0 → E) : Matrix.gram ℝ v = 0 := by
  ext i
  exact Fin.elim0 i

lemma gram_singleton {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) :
    Matrix.gram ℝ (fun _ : Fin 1 => x) = Matrix.of (fun _ _ => ⟪x, x⟫_ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

lemma entryNormSq_fin0_zero (A : Matrix (Fin 0) (Fin 0) ℝ) : entryNormSq A = 0 := by
  simp [entryNormSq]

lemma entryNorm_fin0_zero (A : Matrix (Fin 0) (Fin 0) ℝ) : entryNorm A = 0 := by
  rw [entryNorm_eq_zero_iff]
  ext i
  exact Fin.elim0 i

lemma posDef_fin0 (A : Matrix (Fin 0) (Fin 0) ℝ) : A.PosDef := by
  refine ⟨?_, ?_⟩
  · ext i
    exact Fin.elim0 i
  · intro x hx
    exact (hx (Subsingleton.elim x 0)).elim

lemma fin0_matrix_subsingleton (A B : Matrix (Fin 0) (Fin 0) ℝ) : A = B := by
  ext i
  exact Fin.elim0 i

lemma matInvSqrt_fin0_posDef_identity (A : Matrix (Fin 0) (Fin 0) ℝ) :
    matInvSqrt A * A * matInvSqrt A = 1 :=
  matInvSqrt_mul_gram_mul_invSqrt_of_posDef A (posDef_fin0 A)

lemma matInvSqrt_one_fin1_identity :
    matInvSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1 *
      (matInvSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ = 1 :=
  matInvSqrt_mul_gram_mul_transpose_of_posDef (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one

lemma zero_posSemidef_identities {n : Type*} [Fintype n] [DecidableEq n] :
    (0 : Matrix n n ℝ).PosSemidef ∧
      matSqrt (0 : Matrix n n ℝ) * matSqrt (0 : Matrix n n ℝ) = 0 ∧
      matInvSqrt (0 : Matrix n n ℝ) * (0 : Matrix n n ℝ) *
          matInvSqrt (0 : Matrix n n ℝ) = matSupportIndicator (0 : Matrix n n ℝ) := by
  refine ⟨Matrix.PosSemidef.zero, ?_, ?_⟩
  · exact matSqrt_mul_self_of_posSemidef (0 : Matrix n n ℝ) Matrix.PosSemidef.zero
  · exact matInvSqrt_mul_gram_mul_invSqrt_of_posSemidef (0 : Matrix n n ℝ) Matrix.PosSemidef.zero

/-- A rank-deficient `2 × 2` diagonal Gram-type matrix: positive semidefinite
but not positive definite. -/
noncomputable def diagRankOne : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then (1 : ℝ) else 0)

lemma diagRankOne_posSemidef : diagRankOne.PosSemidef := by
  unfold diagRankOne
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> simp

lemma diagRankOne_not_posDef : ¬ diagRankOne.PosDef := by
  intro h
  have hpos := h.diag_pos (i := 1)
  simp [diagRankOne] at hpos

lemma diagRankOne_pseudoinverse_projection :
    matInvSqrt diagRankOne * diagRankOne * matInvSqrt diagRankOne =
      matSupportIndicator diagRankOne :=
  matInvSqrt_mul_gram_mul_invSqrt_of_posSemidef diagRankOne diagRankOne_posSemidef

end DegenerateChecks

end RieszChaos

module

public import RieszChaos.ProofsB.Dense.PositiveCompression
public import RieszChaos.ProofsB.Dense.OffDiagonal

/-! # A positive gain on retained velocity-bump indices is a posterior gain -/

@[expose] public section
namespace RieszChaos.Proofs
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem dense_fisher_selfAdjoint {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ) (η : ParameterSpace ell) :
    IsSelfAdjoint (fisherMatrix g a η) := by
  change (fisherMatrix g a η).conjTranspose = _
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, fisherMatrix]
  simp only [mul_comm (fisherScore g a η _ j) (fisherScore g a η _ i)]

theorem dense_fisher_difference_selfAdjoint {ell N k : ℕ} (D : ParameterizedLaw ell)
    (a t : ℝ) (η : ParameterSpace ell) :
    IsSelfAdjoint (posteriorMatrixDifference D a N k t η) := by
  unfold posteriorMatrixDifference fisherInitial fisherTime
  exact ((IsSelfAdjoint.all (posteriorP N k)).smul (dense_fisher_selfAdjoint (D.qt N t) a η)).sub
    (dense_fisher_selfAdjoint D.f0 a η)

/-- Only the two retained velocity groups need to be estimated. Their
compressed gain gives the true marginal exponent of the uncompressed
matrix, with no factor depending on the number of basis bumps. -/
theorem dense_posterior_positive_from_two_groups {ell N k m : ℕ}
    (D : ParameterizedLaw ell) (a t b : ℝ) (η : ParameterSpace ell)
    (e : Fin m ↪ Fin ell) (Z : Mat m) (side : Fin m→Bool)
    (hZ : IsSelfAdjoint Z) (hZero : ∀ i j, side i=side j → Z i j=0) (hb : 0≤b)
    (hOff : b^2≤matrixHSSq Z/2)
    (hError : matrixHSSq ((posteriorMatrixDifference D a N k t η).submatrix e e-Z)≤b^2/4) :
    b^2/4 ≤ posteriorPositivePartHSSq D a N k t η := by
  let X := posteriorMatrixDifference D a N k t η
  have hX := dense_fisher_difference_selfAdjoint (N:=N) (k:=k) D a t η
  have hxc : IsSelfAdjoint (X.submatrix e e) := (show X.IsHermitian from hX).submatrix e
  exact (dense_positive_from_offDiagonal (X.submatrix e e) Z hxc hZ side hZero b hb hOff hError).trans
    (dense_positive_compression e X hX)

end RieszChaos.Proofs

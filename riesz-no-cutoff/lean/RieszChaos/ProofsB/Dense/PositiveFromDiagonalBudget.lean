module

public import RieszChaos.ProofsB.Dense.FisherCompression

/-! # Aperture choice and the positive Fisher gap -/

@[expose] public section
namespace RieszChaos.Proofs
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Retain just the entries between the two groups. -/
def denseOffDiag {n : ℕ} (Y : Mat n) (side : Fin n→Bool) : Mat n :=
  fun i j=>if side i=side j then 0 else Y i j

theorem dense_offdiag_selfAdjoint {n : ℕ} {Y : Mat n} (hY : IsSelfAdjoint Y)
    (side : Fin n→Bool) : IsSelfAdjoint (denseOffDiag Y side) := by
  change (denseOffDiag Y side).conjTranspose = _
  ext i j
  have h := congrFun₂ (show Y.conjTranspose=Y from hY) i j
  simp only [Matrix.conjTranspose_apply,star_trivial] at h ⊢
  simp only [denseOffDiag,eq_comm (a:=side j),h]

private theorem dense_matrix_sq_triangle {n : ℕ} (A B : Mat n) :
    matrixHSSq (A+B) ≤ 2*(matrixHSSq A+matrixHSSq B) := by
  unfold matrixHSSq
  simp only [Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib,Matrix.add_apply]
  apply Finset.sum_le_sum
  intro i _
  exact Finset.sum_le_sum fun j _=>by nlinarith only [sq_nonneg (A i j-B i j)]

/-- Once the diagonal budget is of order ξ⁷ and the cross budget is
of order ξ⁶, the aperture is fixed before taking the mesh to infinity.
Any bounded remainder in comparing the actual Fisher block is absorbed. -/
theorem dense_positive_from_diagonal_budget {n : ℕ} (X Y : Mat n)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (side : Fin n→Bool)
    {ξ c D E B S : ℝ} (hξ : 0<ξ) (hc : 0<c) (hS : 0≤S)
    (hsmall : 32*D*ξ ≤ c) (hlarge : 32*(E+B) ≤ c*ξ^6*S)
    (hcross : c*ξ^6*S ≤ matrixHSSq (denseOffDiag Y side))
    (hdiag : matrixHSSq (Y-denseOffDiag Y side) ≤ D*ξ^7*S+B)
    (hcomp : matrixHSSq (X-Y) ≤ E) :
    c*ξ^6*S/8 ≤ matrixHSSq (matrixPositivePart X) := by
  let Z := denseOffDiag Y side
  let b := Real.sqrt (c*ξ^6*S/2)
  have hb : 0≤b := Real.sqrt_nonneg _
  have e : b^2=c*ξ^6*S/2 := Real.sq_sqrt (by positivity)
  have hz : IsSelfAdjoint Z := dense_offdiag_selfAdjoint hY side
  have hdiff : matrixHSSq (X-Z) ≤ 2*(E+B)+2*D*ξ^7*S := by
    rw [show X-Z = (X-Y)+(Y-Z) by abel]
    exact (dense_matrix_sq_triangle _ _).trans (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hsmall (show 0≤ξ^6*S by positivity)
  have herr : matrixHSSq (X-Z) ≤ b^2/4 := by
    rw [e]
    nlinarith only [hdiff,hlarge,hmul]
  have h := dense_positive_from_offDiagonal X Z hX hz side
    (fun i j hij => if_pos hij) b hb (by rw [e]; linarith) herr
  rw [e] at h
  linarith

end RieszChaos.Proofs

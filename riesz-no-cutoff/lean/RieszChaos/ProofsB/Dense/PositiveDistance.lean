module

public import RieszChaos.Proofs.GaussianHS

/-! # Positive-part size as distance to the negative semidefinite cone -/

@[expose] public section
namespace RieszChaos.Proofs
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Adding any positive semidefinite matrix costs at least the
positive part; equality is attained by adding the negative part. -/
theorem dense_positive_min_sq {n : ℕ} (X B : Mat n)
    (hX : IsSelfAdjoint X) (hB : B.PosSemidef) :
    matrixHSSq (matrixPositivePart X) ≤ matrixHSSq (X+B) := by
  let P := matrixPositivePart X
  let Q := X⁻
  let R := B-Q
  have hp : P.PosSemidef := (CFC.posPart_nonneg X).posSemidef
  have hq : Q.PosSemidef := (CFC.negPart_nonneg X).posSemidef
  have hr : R.IsHermitian := hB.isHermitian.sub hq.isHermitian
  have hpr : (P*R).trace = (P*B).trace := by
    change (P*(B-Q)).trace = _
    rw [Matrix.mul_sub,Matrix.trace_sub,show P*Q=0 from CFC.posPart_mul_negPart X,
      Matrix.trace_zero,sub_zero]
  have he : X+B = P+R := by
    have hx : X = P-Q := (CFC.posPart_sub_negPart X hX).symm
    rw [hx]
    dsimp [R]
    abel
  have hh : matrixHSSq (P+R) = matrixHSSq P+matrixHSSq R+2*(P*R).trace := by
    rw [hsSq_eq_trace,hsSq_eq_trace,hsSq_eq_trace,
      (hp.isHermitian.add hr),hp.isHermitian,hr,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
    simp only [Matrix.trace_add,Matrix.trace_mul_comm R P]
    ring
  rw [he,hh,hpr]
  change matrixHSSq P ≤ matrixHSSq P+matrixHSSq R+2*(P*B).trace
  have h1 := matrixHSSq_nonneg R
  have h2 := trace_mul_psd_nonneg P B hp hB
  linarith only [h1,h2]

open scoped Matrix.Norms.Frobenius in
theorem dense_hs_triangle {n : ℕ} (A B : Mat n) :
    Real.sqrt (matrixHSSq (A+B)) ≤ Real.sqrt (matrixHSSq A)+Real.sqrt (matrixHSSq B) := by
  have hnorm (X : Mat n) : ‖X‖ = Real.sqrt (matrixHSSq X) := by
    rw [Matrix.frobenius_norm_def,Real.sqrt_eq_rpow]
    simp only [matrixHSSq,Real.norm_eq_abs,Real.rpow_two,abs_sq]
    norm_num
  simpa only [hnorm] using norm_add_le A B

/-- The reverse triangle estimate needed for the dense positive-part
argument, with no dimension factor in the perturbation. -/
theorem dense_positive_perturbation {n : ℕ} (X Y : Mat n)
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    Real.sqrt (matrixHSSq (matrixPositivePart Y)) ≤
      Real.sqrt (matrixHSSq (matrixPositivePart X)) + Real.sqrt (matrixHSSq (Y-X)) := by
  have hQ : (X⁻).PosSemidef := (CFC.negPart_nonneg X).posSemidef
  have h := Real.sqrt_le_sqrt (dense_positive_min_sq Y X⁻ hY hQ)
  have he : Y+X⁻=matrixPositivePart X+(Y-X) := by
    have hsplit : matrixPositivePart X = X+X⁻ :=
      sub_eq_iff_eq_add.mp (CFC.posPart_sub_negPart X hX)
    rw [hsplit]
    abel
  rw [he] at h
  exact h.trans (dense_hs_triangle _ _)

end RieszChaos.Proofs

module

public import RieszChaos.ProofsB.Dense.SignedSymmetry

/-! # Transfer an off-diagonal block lower bound to the positive part -/

@[expose] public section
namespace RieszChaos.Proofs
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- A symmetric matrix supported only between two groups has exactly
half of its squared HS mass in the positive part. -/
theorem dense_offDiagonal_half {n : ℕ} (Z : Mat n) (hZ : IsSelfAdjoint Z)
    (side : Fin n → Bool)
    (hzero : ∀ i j, side i=side j → Z i j=0) :
    matrixHSSq Z = 2*matrixHSSq (matrixPositivePart Z) := by
  let d (i : Fin n) : ℝ := if side i then 1 else -1
  let S := diagonal d
  have hS : S.IsHermitian := Matrix.isHermitian_diagonal d
  have hSS : S*S=1 := by
    change diagonal d * diagonal d = _
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    simp only [Pi.mul_apply,Pi.one_apply,d]
    cases hs : side i <;> simp [hs]
  have hflip : S*Z*S = -Z := by
    ext i j
    change (diagonal d*Z*diagonal d) i j = _
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.neg_apply,d]
    cases hi : side i <;> cases hj : side j
    · simp [hi,hj,hzero i j (hi.trans hj.symm)]
    · simp [hi,hj]
    · simp [hi,hj]
    · simp [hi,hj,hzero i j (hi.trans hj.symm)]
  exact dense_signed_symmetry_half Z S hZ hS hSS hflip

/-- If the Hilbert-Schmidt perturbation costs at most half the
off-diagonal positive-part size, a quarter of its squared gain survives. -/
theorem dense_positive_from_offDiagonal {n : ℕ} (X Z : Mat n)
    (hX : IsSelfAdjoint X) (hZ : IsSelfAdjoint Z) (side : Fin n → Bool)
    (hzero : ∀ i j, side i=side j → Z i j=0) (b : ℝ) (hb : 0≤b)
    (hl : b ^ 2 ≤ matrixHSSq Z/2)
    (herr : matrixHSSq (X-Z) ≤ b^2/4) :
    b^2/4 ≤ matrixHSSq (matrixPositivePart X) := by
  have hhalf := dense_offDiagonal_half Z hZ side hzero
  have hl' : b ≤ Real.sqrt (matrixHSSq (matrixPositivePart Z)) :=
    (Real.le_sqrt hb (matrixHSSq_nonneg _)).2 (by linarith only [hl,hhalf])
  have e : matrixHSSq (Z-X)=matrixHSSq (X-Z) := by
    unfold matrixHSSq
    simp only [Matrix.sub_apply]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
  have he : Real.sqrt (matrixHSSq (Z-X)) ≤ b/2 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity,by rw [e]; nlinarith only [herr]⟩
  have hf := dense_positive_perturbation X Z hX hZ
  have hz : b/2 ≤ Real.sqrt (matrixHSSq (matrixPositivePart X)) := by linarith only [hl',he,hf]
  have hi := (Real.le_sqrt (by positivity : 0≤b/2) (matrixHSSq_nonneg _)).1 hz
  nlinarith only [hi]

end RieszChaos.Proofs

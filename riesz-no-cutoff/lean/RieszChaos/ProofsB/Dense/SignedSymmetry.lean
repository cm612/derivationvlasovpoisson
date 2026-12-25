module

public import RieszChaos.ProofsB.Dense.PositiveDistance

/-! # The off-diagonal part has equal positive and negative HS mass -/

@[expose] public section
namespace RieszChaos.Proofs
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The two-sign conjugation argument for a purely off-diagonal block
matrix; it does not require a choice of singular vectors. -/
theorem dense_signed_symmetry_half {n : ℕ} (X S : Mat n)
    (hX : IsSelfAdjoint X) (hS : S.IsHermitian)
    (hSS : S*S=1) (hflip : S*X*S = -X) :
    matrixHSSq X = 2*matrixHSSq (matrixPositivePart X) := by
  let P := matrixPositivePart X
  let Q := X⁻
  let T (A : Mat n) := S*A*S
  have hSstar : Sᴴ = S := hS
  have hP : P.PosSemidef := (CFC.posPart_nonneg X).posSemidef
  have hQ : Q.PosSemidef := (CFC.negPart_nonneg X).posSemidef
  have hPQ : P*Q=0 := CFC.posPart_mul_negPart X
  have hQP : Q*P=0 := CFC.negPart_mul_posPart X
  have hZ : X=P-Q := (CFC.posPart_sub_negPart X hX).symm
  have hmul (A B : Mat n) : T A*T B=T (A*B) := by
    calc
      _ = S*A*(S*S)*B*S := by dsimp [T]; noncomm_ring
      _ = _ := by rw [hSS,mul_one]; dsimp [T]; noncomm_ring
  have htrace (A : Mat n) : (T A).trace=A.trace := by
    change (S*A*S).trace=A.trace
    rw [Matrix.trace_mul_cycle,hSS,one_mul]
  have hTP : (T P).PosSemidef := by
    simpa only [T,hSstar] using hP.conjTranspose_mul_mul_same S
  have hTQ : (T Q).PosSemidef := by
    simpa only [T,hSstar] using hQ.conjTranspose_mul_mul_same S
  have hflip' : -X=T P-T Q := by
    calc
      _ = T X := hflip.symm
      _ = _ := by rw [hZ]; dsimp [T]; noncomm_ring
  have hT : T P*T Q=0 := by rw [hmul,hPQ]; simp [T]
  have heP : Q=T P := by
    rw [show Q=(-X)⁺ from (CFC.posPart_neg X).symm]
    exact (CFC.posPart_negPart_unique hflip' hT hTP.nonneg hTQ.nonneg).1
  have hmass : matrixHSSq Q=matrixHSSq P := by
    rw [heP,hsSq_eq_trace,hsSq_eq_trace,hTP.isHermitian,hP.isHermitian,hmul,htrace]
  have hsplit : matrixHSSq X=matrixHSSq P+matrixHSSq Q := by
    have hXH : X.IsHermitian := hX
    rw [hsSq_eq_trace,hXH,hsSq_eq_trace,hP.isHermitian,hsSq_eq_trace,hQ.isHermitian]
    conv_lhs => rw [hZ,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hPQ,hQP,sub_zero,zero_sub,sub_neg_eq_add]
    exact Matrix.trace_add _ _
  rw [hsplit,hmass]
  change matrixHSSq P+matrixHSSq P=2*matrixHSSq P
  ring

end RieszChaos.Proofs

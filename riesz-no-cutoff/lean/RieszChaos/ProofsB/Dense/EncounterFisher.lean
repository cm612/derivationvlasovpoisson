module

public import RieszChaos.ProofsB.Dense.EncounterMatrix
public import RieszChaos.ProofsB.Dense.ProjectionLoss

/-! # Transfer the actual encounter grid to the positive Fisher exponent -/

@[expose] public section
namespace RieszChaos.ProofsB
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The actual encounter matrix and the actual posterior matrix use
the same finite grid embedding. With the diagonal budget and the
Fisher-to-kernel comparison, the positive-part bound follows without
losing a grid cardinality. -/
theorem dense_posterior_positive_of_encounter_grid {T : ℝ} {f : ℝ→Phase→ℝ}
    (H : LinearisedPropagatorData 2 T f) {ell N k : ℕ} (D : ParameterizedLaw ell)
    (a t R : ℝ) (m : ℕ) (η : ParameterSpace ell) (side : Phase→Bool)
    {ξ c d E B : ℝ} (hξ : 0<ξ) (hc : 0<c) (ht : 0≤t) (hm : 1≤m)
    (hsmall : 32*d*ξ≤c) (hlarge : 32*(E+B)≤c*ξ^6*(t*Real.log m))
    (e : Fin (Fintype.card {x // x∈tbCentres R m}) ↪ Fin ell)
    (hcross : c*t*ξ^6*Real.log m ≤
      ∑ q ∈ ((tbCentres R m) ×ˢ (tbCentres R m)).filter (fun p=>side p.1≠side p.2),
        (tbEntry H m t q.1 q.2)^2)
    (hdiag :
      let Y : RieszChaos.Proofs.Mat (Fintype.card {x // x∈tbCentres R m}) :=
        fun i j=>-tbEntry H m t (tbCen R m i) (tbCen R m j)
      matrixHSSq (Y-RieszChaos.Proofs.denseOffDiag Y (side ∘ tbCen R m)) ≤
        d*ξ^7*(t*Real.log m)+B)
    (hcomp :
      let Y : RieszChaos.Proofs.Mat (Fintype.card {x // x∈tbCentres R m}) :=
        fun i j=>-tbEntry H m t (tbCen R m i) (tbCen R m j)
      matrixHSSq ((posteriorMatrixDifference D a N k t η).submatrix e e-Y)≤E) :
    c*ξ^6*(t*Real.log m)/8 ≤ posteriorPositivePartHSSq D a N k t η := by
  let X := posteriorMatrixDifference D a N k t η
  let Y : RieszChaos.Proofs.Mat (Fintype.card {x // x∈tbCentres R m}) :=
    fun i j=>-tbEntry H m t (tbCen R m i) (tbCen R m j)
  obtain ⟨hY,hZ⟩ := dense_cross_matrix_eq H R m t side
  have hY' : IsSelfAdjoint Y := hY
  have hX : IsSelfAdjoint X := RieszChaos.Proofs.dense_fisher_difference_selfAdjoint D a t η
  have hX' : IsSelfAdjoint (X.submatrix e e) := (show X.IsHermitian from hX).submatrix e
  have hlog : 0≤Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hcross' : c*ξ^6*(t*Real.log m) ≤
      matrixHSSq (RieszChaos.Proofs.denseOffDiag Y (side ∘ tbCen R m)) := by
    rw [hZ]
    convert hcross using 1 <;> ring
  have H' := RieszChaos.Proofs.dense_positive_from_diagonal_budget (X.submatrix e e) Y
    hX' hY' (side ∘ tbCen R m) hξ hc (mul_nonneg ht hlog) hsmall hlarge hcross' hdiag hcomp
  exact H'.trans (RieszChaos.Proofs.dense_positive_compression e X hX)

end RieszChaos.ProofsB

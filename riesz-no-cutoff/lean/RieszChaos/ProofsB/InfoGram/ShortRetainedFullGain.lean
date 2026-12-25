module

public import RieszChaos.ProofsB.InfoGram.ShortFullCrossBudget
public import RieszChaos.ProofsB.Dense.ShortPureRetainedGain

/-! # Full Fisher information retains the physical cross-row gain -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Matrix RieszChaos.Proofs

theorem fixed_short_full_retained_gain {T t : ℝ} {f : ℝ→Phase→ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (U : LinearisedPropagatorData 2 (T-1) f) (R : ℝ) {m : ℕ}
    (X : Mat (Fintype.card {z // z∈tbCentres R m}))
    (C : Finset Phase) (hC : C⊆tbCentres R m) (side : Phase→Bool)
    {S E : ℝ}
    (hcross : S ≤ ∑ q ∈ (C ×ˢ C).filter (fun p=>side p.1≠side p.2),(tbEntry U m t q.1 q.2)^2)
    (hcomp : matrixHSSq (X-Matrix.of (fun i j=>-tbEntry U m t (tbCen R m i) (tbCen R m j)))≤E) :
    S/2-E ≤ matrixHSSq X := by
  let e := denseRetainedGridEmbedding hC
  let Y : Mat (Fintype.card {z // z∈tbCentres R m}) :=
    Matrix.of (fun i j=>-tbEntry U m t (tbCen R m i) (tbCen R m j))
  have he := (dense_hs_compression e (X-Y)).trans hcomp
  let Z := Y.submatrix e e
  have hZ : Z=Matrix.of (fun i j=>-tbEntry U m t (denseRetainedCen C i) (denseRetainedCen C j)) := by
    ext i j
    simp only [Z,Matrix.submatrix_apply,Matrix.of_apply,Y,e,dense_retained_grid_embedding_centre]
  have hparts := (dense_retained_matrix_parts C (fun x y=>tbEntry U m t x y) side).1
  have hh : S ≤ matrixHSSq (denseOffDiag Z (side ∘ denseRetainedCen C)) := by
    rw [hZ]
    exact hcross.trans_eq hparts.symm
  exact fixed_short_full_cross_budget X Z e _ hh he

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.Dense.ShortRetainedFisher
public import RieszChaos.ProofsB.InfoGram.ShortFisherComparison

/-! # The pure actual Fisher gain from the selected Coulomb grid -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Matrix

set_option maxHeartbeats 1200000 in
/-- The exact pure comparison is compressed to the same retained
indices as the encounter and diagonal sums. The latter need not be
estimates on the discarded principal coordinates. -/
theorem dense_short_pure_retained_gain {T t : ℝ} {f : ℝ→Phase→ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (H : LinearisedPropagatorData 2 (T-1) f)
    (R : ℝ) {m N k : ℕ}
    (P : ParameterizedLaw (Fintype.card {z // z∈tbCentres R m})) (a : ℝ)
    (η : ParameterSpace (Fintype.card {z // z∈tbCentres R m}))
    (C : Finset Phase) (hC : C⊆tbCentres R m) (side : Phase→Bool)
    {ξ c d E B : ℝ} (hξ : 0 < ξ) (hc : 0 < c) (ht : 0 ≤ t) (hm : 1 ≤ m)
    (hsmall : 32*d*ξ ≤ c) (hlarge : 32*(E+B) ≤ c*ξ^6*(t*Real.log m))
    (hcross : c*ξ^6*(t*Real.log m) ≤
      ∑ q ∈ (C ×ˢ C).filter (fun p=>side p.1≠side p.2),(tbEntry H m t q.1 q.2)^2)
    (hdiag : (∑ q ∈ (C ×ˢ C).filter (fun p=>side p.1=side p.2),
      (infoGramShortTbEntry f H.Φ m t q.1 q.2)^2) ≤ d*ξ^7*(t*Real.log m)+B)
    (hcomp : matrixHSSq (posteriorMatrixDifference P a N k t η -
      Matrix.of (fun i j=>-tbEntry H m t (tbCen R m i) (tbCen R m j))) ≤ E) :
    c*ξ^6*(t*Real.log m)/8 ≤ posteriorPositivePartHSSq P a N k t η := by
  let e := denseRetainedGridEmbedding hC
  let X := posteriorMatrixDifference P a N k t η
  let Y : RieszChaos.Proofs.Mat (Fintype.card {z // z∈tbCentres R m}) := Matrix.of fun i j=>-tbEntry H m t (tbCen R m i) (tbCen R m j)
  change matrixHSSq (X-Y) ≤ E at hcomp
  have he := (RieszChaos.Proofs.dense_hs_compression e (X-Y)).trans hcomp
  apply dense_short_positive_of_retained_grid H.Φ P a t m η C side e
    hξ hc ht hm hsmall hlarge hcross hdiag
  convert he using 1
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.of_apply,Y,e,dense_retained_grid_embedding_centre]
  rfl

end RieszChaos.ProofsB

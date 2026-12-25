module

public import RieszChaos.ProofsB.InfoGram.CenteredGap
public import RieszChaos.ProofsB.InfoGram.ShortFullFisherRemainder

/-! # A full oscillatory grid gain survives the physical Fisher remainder -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Matrix

theorem fixed_finite_oscillatory_fisher_gain {T t R G E : ℝ} {f : ℝ→Phase→ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)] (U : LinearisedPropagatorData 2 (T-1) f) {m : ℕ}
    (X : Matrix (Fin (Fintype.card {z // z∈tbCentres R m}))
      (Fin (Fintype.card {z // z∈tbCentres R m})) ℝ)
    (hG : G≤∑ a∈tbCentres R m,∑ b∈tbCentres R m,(tbEntry U m t a b)^2)
    (hE : matrixHSSq (X-Matrix.of (fun i j=>-tbEntry U m t (tbCen R m i) (tbCen R m j)))≤E)
    (hSmall : E≤G/4) :
    G/4≤matrixHSSq X := by
  let J : Matrix (Fin (Fintype.card {z // z∈tbCentres R m}))
    (Fin (Fintype.card {z // z∈tbCentres R m})) ℝ :=
    Matrix.of (fun i j=>-tbEntry U m t (tbCen R m i) (tbCen R m j))
  refine infoGram_gap_stable X J G ?_ (hE.trans hSmall)
  unfold J matrixHSSq
  simp only [Matrix.of_apply,neg_sq]
  simp_rw [sum_tbCen] at hG
  exact hG

end RieszChaos.ProofsB

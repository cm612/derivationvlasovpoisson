module
public import ChaosF.Section7.Proofs.SignedOuterPenalty

@[expose] public section
namespace ChaosF.S7

/-- Deterministic penalty for the impulse attached to a chosen receiver
tuple. Outside and repeated labels partition the original source list.
The two corrections to the mean can be estimated before colouring. -/
theorem signed_tuple_impulse_penalty {ι : Type*} [DecidableEq ι]
    (S I J : Finset ι) (hIJ : Disjoint I J) (hS : I ∪ J = S)
    (X : ι → Phase) (mean projectedMean farBias : Phase) (p : ℝ) (hp : 0 ≤ p) :
    let A := fun i => rproj p (X i)
    let centred := ∑ i∈I, (A i-projectedMean)
    let err := farBias+(I.card:ℝ) • (projectedMean-mean)-(J.card:ℝ) • mean
    let Row := ∑ i∈S, (X i-mean)
    let Flag := ∑ i∈I, if p < ‖X i‖ then p else 0
    let Repeat := ∑ j∈J, min p ‖X j‖
    ‖rproj p (Row+farBias)‖ ≤ ‖centred‖+‖err‖+Repeat+Flag ∧
    ‖rproj p (Row+farBias)‖^2 ≤
      (signedHuber p ‖(2:ℝ) • centred‖+4*‖err‖^2)/2+2*p*Repeat+p*Flag := by
  classical
  let A := fun i => rproj p (X i)
  let c := ∑ i∈I, (A i-projectedMean)
  let e := farBias+(I.card:ℝ) • (projectedMean-mean)-(J.card:ℝ) • mean
  have heq : (∑ i∈S, (X i-mean))+farBias =
      c+e+(∑ i∈I, (X i-rproj p (X i)))+(∑ j∈J,X j) := by
    rw [←hS,Finset.sum_union hIJ]
    simp only [c,e,A,Finset.sum_sub_distrib,Finset.sum_const,Nat.cast_smul_eq_nsmul,smul_sub]
    abel
  dsimp only
  rw [heq]
  exact ⟨signed_outer_penalty_linear p hp I J X X c e,signed_outer_penalty p hp I J X X c e⟩

/-- A uniform deterministic error budget for the tuple correction,
using the actual cardinality of the repeated part. -/
theorem signed_tuple_impulse_error {ι : Type*}
    (I J : Finset ι) (mean projectedMean farBias : Phase) :
    ‖farBias+(I.card:ℝ) • (projectedMean-mean)-(J.card:ℝ) • mean‖ ≤
      ‖farBias‖+(I.card:ℝ)*‖projectedMean-mean‖+(J.card:ℝ)*‖mean‖ := by
  refine (norm_sub_le _ _).trans ?_
  apply add_le_add
  · exact (norm_add_le _ _).trans_eq (by rw [norm_smul,Real.norm_natCast])
  · rw [norm_smul,Real.norm_natCast]

end ChaosF.S7

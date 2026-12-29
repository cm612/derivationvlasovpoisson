module

public import RieszChaos.ProofsB.VarSup.SmoothSeries

@[expose] public section

namespace RieszChaos.ProofsB

set_option maxHeartbeats 150000 in
/-- Removing a layer leaves the parameter sequence in the same box. -/
theorem varSup_background_box {D : ℝ} {p : VarSupParams}
    (hp : VarSupBox varSupEll D p) (j : ℕ) :
    VarSupBox varSupEll D (Function.update p j 0) := by
  intro k i
  change |Function.update p j 0 k i| ≤ varSupAmplitude D k
  by_cases hk : k = j
  · subst k
    rw [Function.update_self]
    change |(0 : ℝ)| ≤ varSupAmplitude D j
    rw [abs_zero]
    exact (varSup_amplitude_pos D j).le
  · rw [Function.update_of_ne hk]
    exact hp k i

set_option maxHeartbeats 150000 in
/-- Replacing a single layer adds its finite sum to the smooth background,
with no size restriction on the replacement coefficients. -/
theorem varSup_series_split {D : ℝ} {p : VarSupParams}
    (hp : VarSupBox varSupEll D p) (j : ℕ) (η : ParameterSpace (varSupEll j)) :
    varSupSeries (Function.update p j η) =
      fun z => varSupBackground p j z + ∑ i, η i * varSupMesh j i z := by
  funext z
  let b := Function.update p j 0
  let c := ∑ i, η i * varSupMesh j i z
  have hLayer : (fun k => varSupLayer (Function.update p j η) k z) =
      fun k => varSupLayer b k z + if k = j then c else 0 := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [varSupLayer, b, c]
    · simp [varSupLayer, b, hk]
  have hsum := (varSup_layer_summable (varSup_background_box hp j) z).hasSum.add
    (hasSum_ite_eq j c)
  change (∑' k, varSupLayer (Function.update p j η) k z) = varSupSeries b z + c
  rw [hLayer]
  exact hsum.tsum_eq

end RieszChaos.ProofsB

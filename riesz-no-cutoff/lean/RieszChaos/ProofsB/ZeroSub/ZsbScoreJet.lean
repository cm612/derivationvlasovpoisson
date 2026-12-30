module

public import RieszChaos.ProofsB.ZeroSub.ZsbSlice

/-! # Local differentiation of the two-endpoint score estimate -/
@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped Topology

namespace RieszChaos.ProofsB

theorem zsb_score_jet {α T : ℝ} {f : ℝ → Phase → ℝ}
    {F : ℕ → ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (H : ZsbFamily α T f F E) {l : ℝ} (hl : 0 < l) (hu : l < 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖rkScoreDeriv (F n) t z‖ ≤ C * F n t z ^ (-(2*l)) := by
  obtain ⟨K,hK,h⟩ := H.score l hl hu
  refine ⟨3*K, by positivity, fun n hn t ht z => ?_⟩
  have hp := (H.trans n hn).positive t ht
  have hc := H.smooth n t ht
  let w := fun x => F n t x ^ (-(2*l))
  have hw : 0 < w z := Real.rpow_pos_of_pos (hp _) _
  have hcont : Continuous w := hc.continuous.rpow_const fun x => Or.inl (hp x).ne'
  apply (rk_velocityScore_hasFDerivAt (hc.of_le (by norm_num)) hp z).le_of_lip'
  · exact mul_nonneg (by positivity) hw.le
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds
    (show w z < 2*w z by linarith))] with x hx
  refine ((h n hn t ht).2 x z).trans ?_
  change K * ‖x-z‖ * (w x + w z) ≤ 3*K * w z * ‖x-z‖
  rw [show 3*K * w z * ‖x-z‖ = K * ‖x-z‖ * (3*w z) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith : w x + w z ≤ 3*w z) (by positivity)

#print axioms zsb_score_jet

end RieszChaos.ProofsB

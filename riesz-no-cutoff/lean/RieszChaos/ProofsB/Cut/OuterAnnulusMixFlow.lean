module

public import RieszChaos.ProofsB.Cut.MixJetFlow

@[expose] public section
namespace RieszChaos.ProofsB
open Set RieszChaos.Proofs RepulsiveChaos.ExampleSplit

set_option maxHeartbeats 520000 in
/-- The generating flow's velocity direction has a uniform phase bound
and a position bound proportional to the offset. -/
theorem cut_outer_mix_flow_direction (D : CutTrial)
    (hJ : JetH unitW 0 1 Phase
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g))) :
    ∃ C ≥ 0, ∀ s ∈ Icc 0 D.T, ∀ u ∈ Icc (0:ℝ) 1, ∀ x : Phase, ∀ v : Pos,
      let W := fderiv ℝ (D.flow.Φ (s+u) s) x (0,v)
      ‖W‖ ≤ 2*C*‖v‖ ∧ ‖W.1‖ ≤ 2*C*u*‖v‖ := by
  obtain ⟨hcd,⟨A,hA,HA⟩,_⟩ := cut_mix_flow_uniform_of_field D (m := 1) le_rfl hJ
  obtain ⟨B,hB,HB⟩ := cut_mix_flow_position_of_field D (m := 1) le_rfl hJ
  let C := A+B
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro s hs u hu x v W
  have ht : s+u ∈ profileTimeInterval D.T :=
    ⟨add_nonneg hs.1 hu.1,add_le_add hs.2 hu.2⟩
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  have hf := HA (s+u) ht s hs' 1 le_rfl le_rfl x
  rw [norm_iteratedFDeriv_one] at hf
  have hv : ‖((0,v) : Phase)‖ = ‖v‖ := by simp [Prod.norm_def]
  constructor
  · exact ((fderiv ℝ (D.flow.Φ (s+u) s) x).le_opNorm (0,v)).trans
      (by rw [hv]; unfold C; nlinarith only [mul_nonneg hB (norm_nonneg v),
        mul_nonneg hA (norm_nonneg v),mul_le_mul_of_nonneg_right hf (norm_nonneg v)])
  obtain ⟨y,w⟩ := x
  have hp := HB s hs u hu 1 le_rfl le_rfl y w
  rw [norm_iteratedFDeriv_one] at hp
  let P : Phase →L[ℝ] Pos := ContinuousLinearMap.fst ℝ Pos Pos
  let L : Pos →L[ℝ] Phase := ContinuousLinearMap.inr ℝ Pos Pos
  have hLine : HasFDerivAt (fun v : Pos => ((y,v):Phase)) L w :=
    hasFDerivAt_prodMk_right y w
  have hF := ((hcd (s+u) ht s hs').differentiable (by norm_num) (y,w)).hasFDerivAt
  have hComp := P.hasFDerivAt.comp w (hF.comp w hLine)
  have he := congrArg (fun L : Pos →L[ℝ] Pos => L v) hComp.fderiv
  change fderiv ℝ (fun v => (D.flow.Φ (s+u) s (y,v)).1) w v = W.1 at he
  rw [← he]
  refine ((fderiv ℝ (fun v => (D.flow.Φ (s+u) s (y,v)).1) w).le_opNorm v).trans ?_
  have hle := mul_le_mul_of_nonneg_right hp (norm_nonneg v)
  unfold C
  nlinarith only [hle,mul_nonneg (mul_nonneg hA hu.1) (norm_nonneg v),
    mul_nonneg (mul_nonneg hB hu.1) (norm_nonneg v)]

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.Cut.PathH0tCases

@[expose] public section
namespace RieszChaos.ProofsB

open Filter

/-- Reuse the score bound already needed by the mixture switch
estimate to bound the fixed-N symbol derivative. -/
theorem cut_path_transport_mixture_of_score (D : CutTrial)
    (hf : cut_flow_smooth D) (hflow : cut_path_independent_jet_at D)
    (ha : ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hscore : cut_path_score_at D) :
    cut_path_transport_mixture_data D := by
  obtain ⟨C,hC,HC⟩ := hscore (show (0:ℝ) < 1 by norm_num)
  refine ⟨hf,hflow,?_⟩
  filter_upwards [HC,eventually_ge_atTop (1:ℕ)] with N H hN
  let A := C*(N:ℝ)^(1:ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨ha N hN,0,2*A,by positivity,fun t ht z => ?_⟩
  rw [pow_zero,mul_one]
  exact ⟨((H t ht).1 z).trans (le_mul_of_one_le_left hA (by norm_num)),
    RieszChaos.Proofs.rk_velocityScore_fderiv_bound (H t ht).2 hA z⟩

/-- The complete transport joint input reuses the final assembly's
existing regularity and score inputs, with only the independent-path
bound taken on the mixture branch. -/
theorem cut_path_final_transport_of_score
    (hf : ∀ D : CutTrial, cut_flow_smooth D)
    (ha : ∀ D : CutTrial, ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hflow : cut_forest_mixture cut_path_independent_jet_at)
    (hscore : cut_forest_mixture cut_path_score_at) :
    ∀ D, cut_final_transport_joint D :=
  cut_path_final_transport_joint (fun D hm he =>
    cut_path_transport_mixture_of_score D (hf D) (hflow D hm he) (ha D) (hscore D hm he))

end RieszChaos.ProofsB

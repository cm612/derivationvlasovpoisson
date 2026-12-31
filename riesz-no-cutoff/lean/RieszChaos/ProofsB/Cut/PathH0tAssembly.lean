module

public import RieszChaos.ProofsB.Cut.PathH0tInput

@[expose] public section
namespace RieszChaos.ProofsB

/-- E1 and the mixture score bound give the gate, switch and visit
integrability. The polynomial jet estimate supplies the transport part. -/
theorem cut_path_joint_input
    (hf : ∀ D : CutTrial, cut_flow_smooth D)
    (ha : ∀ D : CutTrial, ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hflow : cut_forest_mixture cut_path_independent_jet_at)
    (hscore : cut_forest_mixture cut_path_score_at)
    (h1 : cut_E1) :
    cut_asm_joint_input :=
  cut_asm_joint_of_e6b_integrability hf ha (fun D =>
    cut_final_joint h1 hscore D (cut_path_final_transport_of_score hf ha hflow hscore D))

/-- The full moving derivative in E0 is integrable, including the
physical endpoint source. -/
theorem cut_path_h0t
    (hf : ∀ D : CutTrial, cut_flow_smooth D)
    (ha : ∀ D : CutTrial, ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hflow : cut_forest_mixture cut_path_independent_jet_at)
    (hscore : cut_forest_mixture cut_path_score_at)
    (h1 : cut_E1) (hsource : cut_E8source) :
    cut_moving_transport_integrable :=
  cut_asm_moving_transport_integrable hf ha (cut_path_joint_input hf ha hflow hscore h1) hsource

end RieszChaos.ProofsB

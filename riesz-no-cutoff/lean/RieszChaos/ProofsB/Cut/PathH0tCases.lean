module

public import RieszChaos.ProofsB.Cut.PathH0tReady
public import RieszChaos.ProofsB.Cut.PathH0tField
public import RieszChaos.ProofsB.Cut.PathH0tSymbol
public import RieszChaos.ProofsB.Cut.FinalJoint

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

/-- The flow, symbol regularity, and fixed-N score estimate needed for
transport integrability on the mixture branch. -/
def cut_path_transport_mixture_data (D : CutTrial) : Prop :=
  cut_flow_smooth D ∧ cut_path_independent_jet_at D ∧
    ∀ᶠ N : ℕ in atTop, cut_moving_symbol D N ∧ cut_path_score_jet_at D N

theorem cut_path_transport_data_ordinary (D : CutTrial) (hD : cut_forest_ordinary D) :
    cut_path_transport_mixture_data D := by
  have hf := (cut_forest_base hD).1
  exact ⟨cut_flow_smooth_base D hf,cut_path_independent_jet_base D hf,
    Eventually.of_forall fun N => ⟨cut_moving_ordinary_symbol D hD N,
      cut_path_score_jet_ordinary D hD N⟩⟩

/-- The exact transport integrability input to E6b, using the
ordinary data unconditionally and the mixture regularity when supplied. -/
theorem cut_path_final_transport_joint
    (hMix : cut_forest_mixture cut_path_transport_mixture_data) (D : CutTrial) :
    cut_final_transport_joint D := by
  obtain ⟨hf,hbase,H⟩ := cut_forest_cases cut_path_transport_data_ordinary hMix D
  refine Eventually.of_forall fun n => ?_
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N h hN
  exact fun s hs i j hij => cut_path_transport_ready_joint D hf hbase n hN h.1 h.2 s hs hij.ne

end RieszChaos.ProofsB

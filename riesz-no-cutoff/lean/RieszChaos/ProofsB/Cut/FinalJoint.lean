module

public import RieszChaos.ProofsB.Cut.FinalVisit
public import RieszChaos.ProofsB.Cut.FinalSwitchCases
public import RieszChaos.ProofsB.Cut.AsmRefMoments
public import RieszChaos.ProofsB.Cut.FinalPairE6b

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory

def cut_final_transport_joint (D : CutTrial) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ i j : Fin N, i < j →
    Integrable (Function.uncurry (cut_asm_transport_jet D n s i j))
      ((volume.restrict (Ioc 0 (signH D.row N))).prod (productLaw (D.F N) s N))

theorem cut_final_joint (h1 : cut_E1) (hsco : cut_forest_mixture cut_path_score_at)
    (D : CutTrial) (hT : cut_final_transport_joint D) : cut_asm_e6b_integrability D := by
  filter_upwards [h1 D,cut_final_switch_cases hsco D,hT] with n h1 hS hT
  obtain ⟨C,_,H⟩ := h1 1 one_pos
  filter_upwards [H,hS,hT,eventually_ge_atTop (1:ℕ)] with N H hS hT hN
  intro s hs π i j hij
  obtain ⟨hL,hV⟩ := cut_final_visit_joint D n hN s hs i j hij
    (cut_asm_velocity_sum_memLp D hN s hs) (H s hs i j hij.ne).1
  exact ⟨hL,hT s hs i j hij,hS s hs i j hij,hV⟩

theorem cut_final_residual (hFlow : ∀ D, cut_flow_smooth D)
    (hSymbol : ∀ D : CutTrial, ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hsco : cut_forest_mixture cut_path_score_at)
    (hI : ∀ D, cut_final_transport_joint D) (hRef : ∀ D, cut_asm_ref_at D)
    (hT : cut_transport_rows) (h1 : cut_E1) (h3 : cut_E3) (h4 : cut_E4)
    (h5 : cut_E5) (h6 : cut_E6a) : cut_E6b :=
  cut_final_pair_e6b hFlow hSymbol (fun D => cut_final_joint h1 hsco D (hI D))
    hRef hT h1 h3 h4 h5 h6

end RieszChaos.ProofsB

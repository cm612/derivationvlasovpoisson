module

public import RieszChaos.ProofsB.Cut.MicroCanonical
public import RieszChaos.ProofsB.Cut.AsmRefRows

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set
open scoped Topology InnerProduct InnerProductSpace ENNReal

/-- The global facts of `cut_micro_assembly` that do not use the transport estimate.
This is the proof of `cut_micro_assembly` with the transport argument removed. -/
theorem ord_pre (hgood : cut_forest_mixture cut_mix_good_at) (signed : cut_signed_rows) :
    cut_E0 ∧ cut_E1 ∧ cut_E3 ∧ cut_E4 ∧ cut_E5 ∧ cut_E6a ∧ cut_E7 ∧ cut_E8source ∧
      (∀ D : CutTrial, cut_final_transport_joint D) := by
  have hFlow : ∀ D, cut_flow_smooth D := cut_path_flow_all
  have hSymbol : ∀ D : CutTrial, ∀ N, 1 ≤ N → cut_moving_symbol D N := cut_path_symbol_all
  have hJet : cut_forest_mixture cut_path_independent_jet_at :=
    fun D hm ha => (cut_path_transport_mixture_canonical D hm ha).2.1
  have hscore : cut_forest_mixture cut_path_score_at :=
    fun D hm ha _ he => cut_mix_score_phase_growth D hm ha he
  have h0m : cut_forest_mixture cut_moving_regular_at :=
    fun D _ _ n N hN => cut_primitive_smooth D (hFlow D) n hN (hSymbol D N hN)
  have hgood := cut_mix_good_cases hgood
  obtain ⟨h1,h5d,h5r,_⟩ := cut_path_consequences hgood hscore
  have h2 : cut_E2 := by
    apply cut_tri_E2_of_mixture_conditional
    intro D hm ha
    obtain ⟨_,hl,_,hA,hT⟩ := cut_path_inputs D hm (hgood D) (hscore D hm ha)
    exact cut_path_tri_polynomial_E2 D hm hl hA hT
  have h1 := cut_repeat_cases.mpr h1
  have h4 : cut_visit_tree := by
    apply cut_visit_cases
    intro D hm ha
    obtain ⟨he,hl,_,hA,hT⟩ := cut_path_inputs D hm (hgood D) (hscore D hm ha)
    exact cut_path_E4 D he hl hA hT
  have h6a := cut_tree_cases.mpr (cut_path_pair_tree_mixture hgood hscore)
  have h5d := cut_forest_distinct_cases h5d
  have h5r : cut_triple_repeated_forest := cut_forest_cases cut_tree_repeated_ordinary h5r
  have triple := cut_E5_of_forest signed h1 h2 h5d h5r
  have hsource := cut_path_source hscore
  have h7 := cut_path_E7 signed h0m hgood hscore
  have h0t := cut_path_h0t hFlow hSymbol hJet hscore h1 hsource
  have h0 := cut_moving_E0 h0m h0t h7 hsource
  have h3 : cut_forest_mixture cut_swc_at := by
    apply cut_swc_mixture_of_bounds hgood
    intro D hm ha ε hε
    obtain ⟨L,hL,H⟩ := hscore D hm ha hε
    exact ⟨L,hL,H.mono fun N hN t ht => (hN t ht).1⟩
  have h4 := cut_visit_assembly h4 h2
  have hI := cut_path_final_transport_of_score hFlow hSymbol hJet hscore
  exact ⟨h0, h1, cut_swc_cases h3, h4, triple, cut_pair_assembly signed h1 h6a, h7, hsource, hI⟩

end RieszChaos.ProofsB

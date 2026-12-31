module
public import RieszChaos.ProofsB.Cut.PathH0tAssembly
public import RieszChaos.ProofsB.Cut.SwcMixCases
public import RieszChaos.ProofsB.Cut.SymbolMidTrim
public import RieszChaos.ProofsB.Cut.SymbolFinal
public import RieszChaos.ProofsB.Cut.PathTreePair
public import RieszChaos.ProofsB.Cut.PathE2
public import RieszChaos.ProofsB.Cut.PathE7
public import RieszChaos.ProofsB.Cut.PathE4
public import RieszChaos.ProofsB.Cut.ChargeCases
public import RieszChaos.ProofsB.Cut.CoulCases
public import RieszChaos.ProofsB.Cut.PathConsequences
public import RieszChaos.ProofsB.Cut.PathSource

public import RieszChaos.ProofsB.Cut.SignedUniform
public import RieszChaos.ProofsB.Cut.RowCases
public import RieszChaos.ProofsB.Cut.SwitchAssembly
public import RieszChaos.ProofsB.Cut.SwcOrdinaryE3
public import RieszChaos.ProofsB.Cut.VisitAssembly
public import RieszChaos.ProofsB.Cut.PairAssembly
public import RieszChaos.ProofsB.Cut.TreeCases
public import RieszChaos.ProofsB.Cut.VisitCases
public import RieszChaos.ProofsB.Cut.RepCases
public import RieszChaos.ProofsB.Cut.TriAll
public import RieszChaos.ProofsB.Cut.ForestCases
public import RieszChaos.ProofsB.Cut.TreeRepOrdinary
public import RieszChaos.ProofsB.Cut.DiscardMixtureCases
public import RieszChaos.ProofsB.Cut.SourceCases
public import RieszChaos.ProofsB.Cut.MovingTransport
public import RieszChaos.ProofsB.Cut.TrpE5

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set
open scoped Topology InnerProduct InnerProductSpace ENNReal

/-- The two conclusions use the same residual and clipped correction.
E0 transport and E6b use one common joint-integrability proof. -/
theorem cut_micro_assembly
    (hFlow : ∀ D, cut_flow_smooth D)
    (hSymbol : ∀ D : CutTrial, ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hJet : cut_forest_mixture cut_path_independent_jet_at)
    (hscore : cut_forest_mixture cut_path_score_at)
    (hgood : cut_forest_mixture cut_mix_good_at)
    (hRef : cut_E1 → cut_E4 → cut_E5 → ∀ D, cut_asm_ref_at D)
    (signed : cut_signed_rows) (transport : cut_transport_rows) :
    cut_E0 ∧ cut_E8a := by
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
  have raw := cut_final_residual hFlow hSymbol hscore hI (hRef h1 h4 triple)
    transport h1 (cut_swc_cases h3) h4 triple (cut_pair_assembly signed h1 h6a)
  exact ⟨h0,cut_clip_assembly h0 raw h7 hsource⟩

end RieszChaos.ProofsB

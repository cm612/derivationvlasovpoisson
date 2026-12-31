module

public import RieszChaos.ProofsB.Cut.SubCases
public import RieszChaos.ProofsB.Cut.SubReadyMixture
public import RieszChaos.ProofsB.Cut.MixPhysicalSmall
public import RieszChaos.ProofsB.Cut.OuterScore
public import RieszChaos.ProofsB.Cut.ForestCases

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set

theorem cut_sub_mixture_analytic_of_shells
    (hcentre : cut_forest_mixture cut_mix_centring_at)
    (hmiddle : cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_midpoint_shells D)) :
    cut_sub_mixture_analytic_input := by
  intro D hr hα hm ha
  have hα₂ : D.α < 2 := hα.trans_lt (by norm_num [maxSubcriticalAlpha])
  have hc := hcentre D hm ha
  refine ⟨cut_sub_ready_mixture D hm ha hα₂ hc, hmiddle D hm ha hr hα,?_⟩
  filter_upwards [cut_mix_physical_small_at D hm (cut_mix_symbol_score ha hα₂) hc] with N H
  intro s hs
  unfold cut_sub_small_kernel cut_sub_regular_kernel
  rw [← hr]
  exact H s hs

theorem cut_sub_independent_of_outer
    (hlast : ∀ D, cut_is_score D → D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_outer_last_at D)
    (hmixture : cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_independent_input D)) :
    cut_sub_independent_inputs := by
  intro D hr hα h
  rcases h with hs | ⟨hm,ha⟩
  · exact cut_outer_score D hs hα (hlast D hs hr hα)
  · exact hmixture D hm ha hr hα

theorem cut_E8d_of_subcritical_shells (h0 : cut_E0) (ha : cut_E8a) (hb : cut_E8b)
    (htrial : cut_sub_mixture_trial_input) (hcentre : cut_forest_mixture cut_mix_centring_at)
    (hmiddle : cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_midpoint_shells D))
    (houter : cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_independent_input D))
    (hlast : ∀ D, cut_is_score D → D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_outer_last_at D) : cut_E8d :=
  cut_E8d_of_sub_inputs h0 ha hb (cut_sub_independent_of_outer hlast houter) htrial
    (cut_sub_mixture_analytic_of_shells hcentre hmiddle)

end RieszChaos.ProofsB

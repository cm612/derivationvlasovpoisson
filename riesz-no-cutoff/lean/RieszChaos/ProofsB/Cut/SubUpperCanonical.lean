module

public import RieszChaos.ProofsB.Cut.SubUpper
public import RieszChaos.ProofsB.Cut.MixTrial
public import RieszChaos.ProofsB.Cut.MixSliceData

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_sub_mixture_trial : cut_sub_mixture_trial_input := by
  intro α T F g Φ hα1 hαmax hT hm hΦ χ hχ S hS
  have hα2 : α ≤ 2 := hαmax.trans (by norm_num [maxSubcriticalAlpha])
  have hα : IsRieszExponent α := ⟨hα1,by linarith⟩
  have hd : (scalesRowSubcritical.d:ℝ) ≤ 2-α := by
    norm_num [scalesRowSubcritical,maxSubcriticalAlpha] at hαmax ⊢
    linarith
  obtain ⟨D,hα',hT',_,_,hF,hχ',hr,hS',hD,ha⟩ := cut_mix_trial hα hT hm hΦ hχ (Or.inl rfl) hd hS
  exact ⟨D,hD,Or.inl ha,hα',hr,hT',hF,hχ',hS'⟩

theorem cut_E8d_assembly (h0 : cut_E0) (ha : cut_E8a) (hb : cut_E8b)
    (hmiddle : cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_midpoint_shells D))
    (houter : cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_independent_input D))
    (hlast : ∀ D, cut_is_score D → D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_outer_last_at D) : cut_E8d :=
  cut_E8d_of_subcritical_shells h0 ha hb cut_sub_mixture_trial
    (fun D hm _ => cut_mix_centring D hm) hmiddle houter hlast

end RieszChaos.ProofsB

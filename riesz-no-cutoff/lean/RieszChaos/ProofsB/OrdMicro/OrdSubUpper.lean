module

public import RieszChaos.ProofsB.Cut.SubCases
public import RieszChaos.ProofsB.Cut.SubScoreTrial
public import RieszChaos.ProofsB.Cut.OuterScore
public import RieszChaos.ProofsB.Cut.DiscardMixtureClose
public import RieszChaos.ProofsB.Cut.CutMicroOfSign
public import RieszChaos.ProofsB.OrdMicro.OrdSubSmall
public import RieszChaos.ProofsB.OrdMicro.OrdE8a

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped Topology

theorem ord_sub_ordinary (D : CutTrial) (hD : cut_is_score D)
    (hr : D.row = scalesRowSubcritical) (hα : D.α ≤ maxSubcriticalAlpha)
    (h0 : cut_E0) (ha : ord_E8a_at D) (hb : cut_E8b) (hI : cut_sub_independent_input D) :
    cut_sub_family_at D.α D.T D.F D.χ D.S := by
  have hready := cut_sub_ready_score D hD
  refine cut_sub_assemble D hready (ord_sub_small_score D hD hr h0 ha hb) ?_ hI
  refine cut_sub_middle_of_shells D hready.1 ?_ (cut_sub_middle_ordinary_shells D hD hα)
  intro N hN s hs z w
  apply cut_sub_middle_telescope D N (by omega) _ z w
  rw [hD.2.1 N]
  exact pr_spatialDensity_integrable hD.1.toBaseProfile.toC2 (profileTimeInterval_subset hs)

/-- The subcritical part of `lem:micro` for an ordinary score trial. The only extra input is
`cut_outer_last_at`, the last-shell estimate of the outer part, which is not in the library. -/
theorem ord_micro_upper (hgood : cut_forest_mixture cut_mix_good_at) (signed : cut_signed_rows)
    (hT : ∀ D : CutTrial, (∃ f, StrongProfile D.α D.T f ∧ (∀ N, D.F N = f) ∧ D.g = f ∧
      ∀ N, D.a N = velocityScore f) → cut_transport_at D)
    (hlast : ∀ D : CutTrial, cut_is_score D → D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_outer_last_at D) : cut_upper := by
  intro α T f hα1 hαmax _ hstrong χ hχ S hS hge
  obtain ⟨D,hD,hα,hr,hT',hg,hχ',hS'⟩ := cut_sub_score_trial hα1 hαmax (hstrong hge) χ hχ S hS
  have hmaxD : D.α ≤ maxSubcriticalAlpha := by rw [hα]; exact hαmax
  have ha := ord_E8a hgood signed D (hT D ⟨D.g, hD.1, hD.2.1, rfl, hD.2.2⟩)
  have H := ord_sub_ordinary D hD hr hmaxD (ord_E0 hgood signed) ha cut_E8b_proof
    (cut_outer_score D hD hmaxD (hlast D hD hr hmaxD))
  have hF : D.F = fun _ => f := funext fun N => (hD.2.1 N).trans hg
  rw [hα, hT', hF, hχ', hS'] at H
  obtain ⟨P,hreg,hi,B,hB,HB⟩ := H
  refine ⟨P,hreg,hi,?_⟩
  have ht := ENNReal.tendsto_ofReal hB
  rw [ENNReal.ofReal_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => zero_le
  · filter_upwards [HB] with R hR
    refine Filter.limsup_le_of_le (by isBoundedDefault) (hR.mono fun N hN => sSup_le ?_)
    rintro _ ⟨t,rfl⟩
    exact ENNReal.ofReal_le_ofReal (hN t t.property)

end RieszChaos.ProofsB

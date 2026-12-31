module

public import RieszChaos.ProofsB.Cut.MixFlat
public import RieszChaos.ProofsB.Cut.MixJetTransport
public import RieszChaos.ProofsB.Cut.CoulSliceField

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

/-- Although the Vlasov equation uses the field of the generating
profile, the same characteristic flow transports the mixture law. -/
theorem cut_sub_mix_law_transport (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {s t : ℝ} (hs : s ∈ profileTimeInterval D.T) (ht : t ∈ profileTimeInterval D.T) :
    MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t) := by
  apply RieszChaos.FlatM4.pr_mp_withDensity
    (RieszChaos.FlatM4.pr_flow_measurePreserving D.hα (cut_mix_flat D hm) D.clamped t s)
    (D.meas N hN t ht).ennreal_ofReal
  exact fun z => (cut_mix_transport_density D hm N hs ht z).symm

/-- A bounded measurable pair kernel keeps exactly the same averaged
value after transporting the second mixture mark. -/
theorem cut_sub_mix_law_row (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {s t : ℝ} (hs : s ∈ profileTimeInterval D.T) (ht : t ∈ profileTimeInterval D.T)
    (V : Phase → Pos) (hV : Measurable V) :
    (∫ w, V (D.flow.Φ t s w) ∂vlasovMeasure (D.F N) s) =
      ∫ w, D.F N t w • V w := by
  have hmp := cut_sub_mix_law_transport D hm hN hs ht
  obtain ⟨G,hG,HG⟩ := cut_mix_density_bracket D hm 8
  have H := cut_slice_integral_density (D.meas N hN t ht) (fun w => (HG N t ht w).1) V
  rw [← H,← hmp.map_eq,integral_map hmp.measurable.aemeasurable hV.aestronglyMeasurable]

end RieszChaos.ProofsB

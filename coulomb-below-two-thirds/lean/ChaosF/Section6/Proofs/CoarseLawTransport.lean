module
public import ChaosF.Section6.Proofs.CoarseLaw
public import ChaosF.Section2.Proofs.LikCharacteristicsTransport

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarse_reference_transport {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s t : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) :
    Continuous (φ t s) ∧ (RepulsiveChaos.markLaw f s).map (φ t s) = RepulsiveChaos.markLaw f t := by
  obtain ⟨φD,hφD,hD⟩ := RepulsiveChaos.referenceFlow_exists_proof hf.toRepulsive
  have he := lk_ct_eq_reference hf.toRepulsive hφ hφD ht hs
  refine ⟨?_,?_⟩
  · exact continuousOn_univ.mp (hφ.joint_continuous.comp
      ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
      (fun z _ => ⟨ht,hs,mem_univ z⟩))
  · rw [he]
    exact (hD t ht s hs).2

/-- Density-ratio bounds persist through the common Vlasov transport. -/
theorem coarse_law_transport {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s t : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad)
    (μ : Measure Phase) (l u : ℝ≥0∞)
    (hlo : l • RepulsiveChaos.markLaw f s ≤ μ)
    (hhi : μ ≤ u • RepulsiveChaos.markLaw f s) :
    l • RepulsiveChaos.markLaw f t ≤ μ.map (φ t s) ∧ μ.map (φ t s) ≤ u • RepulsiveChaos.markLaw f t := by
  obtain ⟨hc,hmap⟩ := coarse_reference_transport hf hφ hs ht
  have hlo' := Measure.map_mono hlo hc.measurable
  have hhi' := Measure.map_mono hhi hc.measurable
  rw [Measure.map_smul l hc.measurable.aemeasurable,hmap] at hlo'
  rw [Measure.map_smul u hc.measurable.aemeasurable,hmap] at hhi'
  exact ⟨hlo',hhi'⟩
end ChaosF.Proofs

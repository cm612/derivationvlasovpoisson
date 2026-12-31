module

public import RieszChaos.ProofsB.Cut.SubMixtureIntegral
public import RieszChaos.ProofsB.Mid.MidN2Adapter

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.N2

set_option maxHeartbeats 680000 in
theorem cut_sub_mix_annulus_eq (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {c B ν r s : ℝ} (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν)
    (hr : r ∈ profileTimeInterval D.T) (hs : s ∈ profileTimeInterval D.T)
    (z w : Phase) :
    centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ r s z w =
      midAnnulusClamped D.α D.T D.χ c B ν (D.F N) r (D.flow.Φ r s z) (D.flow.Φ r s w) := by
  let G (q : Phase) := midAnnulusRaw D.α D.χ c B ν (D.flow.Φ r s z) q
  have hG : Measurable G := by
    let J (p : Phase × Phase) := midAnnulusRaw D.α D.χ c B ν p.1 p.2
    change Measurable (J ∘ fun q : Phase => (D.flow.Φ r s z,q))
    have hJ : Continuous J := mid_annulus_raw_continuous D.hα.one_lt D.hχ hc hcB hν
    exact hJ.measurable.comp (measurable_const.prodMk measurable_id)
  have hmp := cut_sub_mix_law_transport D hm hN hs hr
  have hmap : (∫ q,G (D.flow.Φ r s q) ∂vlasovMeasure (D.F N) s) =
      ∫ q,G q ∂vlasovMeasure (D.F N) r := by
    rw [← hmp.map_eq,integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable]
  obtain ⟨A,hA,HA⟩ := cut_mix_density_bracket D hm 8
  have hdf := cut_slice_integral_density (D.meas N hN r hr) (fun q => (HA N r hr q).1) G
  unfold centredKernel centring midAnnulusClamped midAnnulusMean
  simp_rw [mid_N2_raw_eq,micClamp_of_mem hr]
  change G (D.flow.Φ r s w) - (∫ q,G (D.flow.Φ r s q) ∂vlasovMeasure (D.F N) s) =
    G (D.flow.Φ r s w) - ∫ q,D.F N r q • G q
  rw [hmap,hdf]

set_option maxHeartbeats 670000 in
theorem cut_sub_mix_annulus_signal_cont (D : CutTrial) (hΦ : cut_flow_smooth D)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {c B ν : ℝ} (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν) (s : ℝ) (z w : Phase) :
    Continuous (cut_sub_mix_annulus_signal D N c B ν s z w) := by
  let τ := micClamp D.T
  have hτ : Continuous τ := micClamp_continuous D.T
  let a (t : ℝ) := D.flow.Φ (τ t) s z
  let b (t : ℝ) := D.flow.Φ (τ t) s w
  have h₁ : Continuous a := hΦ.continuous.comp (hτ.prodMk (continuous_const.prodMk continuous_const))
  have h₂ : Continuous b := hΦ.continuous.comp (hτ.prodMk (continuous_const.prodMk continuous_const))
  let F (q : ℝ × Phase × Phase) := midAnnulusClamped D.α D.T D.χ c B ν (D.F N) q.1 q.2.1 q.2.2
  have hF : Continuous F := (cut_sub_mix_centered_annulus_reg D hm hN hc hcB hν).1
  change Continuous (F ∘ fun t : ℝ => (τ t,a t,b t))
  exact hF.comp (hτ.prodMk (h₁.prodMk h₂))

end RieszChaos.ProofsB

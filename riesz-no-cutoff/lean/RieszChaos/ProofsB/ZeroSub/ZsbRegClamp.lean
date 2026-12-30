module

public import RieszChaos.ProofsB.Lead.KrnHS
public import RieszChaos.ProofsB.ZeroSub.ZsbProfile
public import RieszChaos.ProofsB.FlatTCont
public import RieszChaos.ProofsB.VarSup.ProcessEvolution

/-! # Difference of the clamped full and regularised generators -/
@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Function RieszChaos.Proofs RieszChaos.FlatM4

variable {α T R : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

theorem zsb_reg_clamp (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (D : LinearisedData α T f) (hχ : SmoothCutoff χ) (hR : 0 < R) :
    Measurable (fun p : ℝ × Phase × Phase =>
      regularisedPulledBackKernel α χ R f D.Φ (kpProj 0 (T+1) p.1) p.2.1 p.2.2) := by
  let c := kpProj 0 (T+1)
  have hT : 0 ≤ T+1 := by linarith [hf.hT]
  have hc : Continuous c := kpProj_continuous _ _
  have hi : ∀ s, c s ∈ profileTimeInterval T := kpProj_mem hT
  let V := fun t z => velocityScore f (c t) (D.Φ (c t) 0 z)
  have hv : Measurable (uncurry V) := measurable_uncurry_of_continuous_of_measurable
    (fun z => (zsb_score_path hα hf D z).comp_continuous hc hi)
    (fun t => (m2_flat_score_measurable hf (hi t)).comp
      (D.frame.pushes_measure _ (hi t)).measurable)
  let X := fun t (z : Phase) => (D.Φ (c t) 0 z).1
  have hx : Measurable (uncurry X) := measurable_uncurry_of_continuous_of_measurable
    (fun z => continuous_fst.comp ((pr_flow_time_continuousOn D.frame z).comp_continuous hc hi))
    (fun t => measurable_fst.comp (D.frame.pushes_measure _ (hi t)).measurable)
  let Y := fun t (x : Pos) => regularisedRieszField α χ R f (c t) x
  have hfm : Continuous (fun p : ℝ × Phase => f (c p.1) p.2) :=
    hf.classical.contDiffOn.continuousOn.comp_continuous
      ((hc.comp continuous_fst).prodMk continuous_snd) (fun p => ⟨hi p.1,mem_univ _⟩)
  have hrho : Measurable (fun p : ℝ × Pos => spatialDensity f (c p.1) p.2) := by
    have hh : Continuous (fun p : (ℝ × Pos) × Pos => f (c p.1.1) (p.1.2,p.2)) :=
      hfm.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  have hk := pr_regKernel_measurable (α := α) hχ hR
  have hy : Measurable (uncurry Y) := by
    have hm : StronglyMeasurable (fun p : (ℝ × Pos) × Pos =>
        spatialDensity f (c p.1.1) p.2 • regularisedKernel α χ R (p.1.2 - p.2)) :=
      ((hrho.comp (measurable_fst.fst.prodMk measurable_snd)).smul
        (hk.comp (measurable_fst.snd.sub measurable_snd))).stronglyMeasurable
    exact hm.integral_prod_right'.measurable
  have h1 : Measurable (fun p : ℝ × Phase × Phase => (p.1,p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have h2 : Measurable (fun p : ℝ × Phase × Phase => (p.1,p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  exact (hv.comp h1).inner ((hk.comp
    ((hx.comp h1).sub (hx.comp h2))).sub (hy.comp (measurable_fst.prodMk (hx.comp h1))))

theorem zsb_difference_rep (hα : IsRieszExponent α) (ha : α < 2) (hf : FlatProfile α T f)
    (D : LinearisedData α T f) (hχ : SmoothCutoff χ) (hR : 0 < R)
    (Q : ZsbBackwardData D f χ R) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    RepresentsIntegralOperator (fun x y => pulledBackKernel α f D.Φ t x y -
      regularisedPulledBackKernel α χ R f D.Φ t x y) (D.Tfam t - Q.TR t) := by
  obtain ⟨g,hg⟩ := zsb_envelope hf
  obtain ⟨_,hk,_⟩ := (zsb_kernels hα ha hf hg D).2 χ hχ R hR
  haveI := hf.isProbabilityMeasure_vlasovMeasure_zero
  refine m2_represents_sub (D.propagator.represents t ht) (Q.prop.represents t ht)
    (fun u => ?_) (krn_section_integrable (hk t ht))
  obtain ⟨G⟩ := exists_vlasovFrame_rich hf hα
  have he : D.Φ t 0 = G.Φ t 0 := by
    have h0 := pr_zero_mem_interval hf
    rw [zsb_frame_eq hα hf D.frame.characteristics h0 ht,
      zsb_frame_eq hα hf G.frame.characteristics h0 ht]
  unfold pulledBackKernel
  rw [he]
  exact m2_pulledBack_section_integrable hf hα G ht u

#print axioms zsb_reg_clamp
#print axioms zsb_difference_rep

end RieszChaos.ProofsB

module

public import RieszChaos.Proofs.KernelP2
public import RieszChaos.ProofsB.ZeroSub.ZsbPrimitive
public import RieszChaos.ProofsB.ZeroSub.ZstLossShells
public import RieszChaos.ProofsB.ZeroSub.ZsbRegBound

/-! # Measurable generators after clamping time to the profile interval -/
@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Function RieszChaos.Proofs RieszChaos.FlatM4

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

theorem zsb_score_path (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (D : LinearisedData α T f) (z : Phase) :
    ContinuousOn (fun s => velocityScore f s (D.Φ s 0 z)) (profileTimeInterval T) := by
  obtain ⟨G⟩ := exists_vlasovFrame_rich hf hα
  refine (flat_score_along_flow_continuousOn hf hα G z).congr ?_
  intro s hs
  have h0 := pr_zero_mem_interval hf
  dsimp only
  rw [zsb_frame_eq hα hf D.frame.characteristics h0 hs,
    zsb_frame_eq hα hf G.frame.characteristics h0 hs]

theorem zsb_clamp_measurable (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (D : LinearisedData α T f) :
    Measurable (fun p : ℝ × Phase × Phase =>
      pulledBackKernel α f D.Φ (kpProj 0 (T+1) p.1) p.2.1 p.2.2) := by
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
  let Y := fun t (x : Pos) => rieszField α f (c t) x
  have hy : Measurable (uncurry Y) :=
    ((FlatM4.rieszField_continuousOn hα hf).comp_continuous
      ((hc.comp continuous_fst).prodMk continuous_snd) (fun p => ⟨hi p.1,mem_univ _⟩)).measurable
  have h1 : Measurable (fun p : ℝ × Phase × Phase => (p.1,p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have h2 : Measurable (fun p : ℝ × Phase × Phase => (p.1,p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  exact (hv.comp h1).inner (((pr_rieszKernel_measurable α).comp
    ((hx.comp h1).sub (hx.comp h2))).sub (hy.comp (measurable_fst.prodMk (hx.comp h1))))

#print axioms zsb_score_path
#print axioms zsb_clamp_measurable

end RieszChaos.ProofsB

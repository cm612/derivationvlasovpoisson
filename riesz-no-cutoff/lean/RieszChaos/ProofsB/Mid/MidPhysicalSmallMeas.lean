module
public import RieszChaos.ProofsB.Mid.MidIndependentSmallActual
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
/-- Measurability of the two true soft discarded source pieces and
their exact source centers against the physical law. -/
theorem mid_physical_small_measurable {α T c B ν : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c ≤ B) (hB1 : B ≤ 1) (hν : 0<ν)
    {s : ℝ} (hs : s∈profileTimeInterval T) :
    let μ := vlasovMeasure f s
    let U₁ (i k : Phase) := χ (‖i.1-k.1‖/c)•rieszKernel α (i.1-k.1)
    let U₂ (i k : Phase) := χ (‖i.2-k.2‖/ν)•midAnnulusSpace α χ c B (i.1-k.1)
    let ctr (U : Phase→Phase→Pos) (i k : Phase) := U i k-∫ y,U i y ∂μ
    Measurable (Function.uncurry U₁) ∧ Measurable (Function.uncurry U₂) ∧
      Measurable (Function.uncurry (ctr U₁)) ∧ Measurable (Function.uncurry (ctr U₂)) := by
  intro μ U₁ U₂ ctr
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs
  have hB : 0<B := hc.trans_le hcB
  have hχm (a : ℝ) (ha : 0<a) : Measurable (fun w : Pos=>χ (‖w‖/a)) := by
    have hcont : Continuous (fun w : Pos=>‖w‖/a) := continuous_norm.div_const _
    exact (hχ.contDiffOn.continuousOn.comp_continuous hcont (fun w=>by change 0 ≤ ‖w‖/a; positivity)).measurable
  have hU1 : Measurable (Function.uncurry U₁) :=
    ((hχm c hc).comp (measurable_fst.fst.sub measurable_snd.fst)).smul
      ((pr_rieszKernel_measurable α).comp (measurable_fst.fst.sub measurable_snd.fst))
  have hU2 : Measurable (Function.uncurry U₂) :=
    ((hχm ν hν).comp (measurable_fst.snd.sub measurable_snd.snd)).smul
      (((rk_regKernel_contDiff hα.1 hχ hc).continuous.sub (rk_regKernel_contDiff hα.1 hχ hB).continuous).measurable.comp
        (measurable_fst.fst.sub measurable_snd.fst))
  obtain ⟨C₁,C₂,hC₁,hC₂,H⟩ := mid_mutual_small_rows (d:=0) hα hα2 le_rfl (by linarith) hb hframe hχ
  exact ⟨hU1,hU2,(mid_centered_L1_row U₁ hU1 _ ENNReal.ofReal_ne_top (fun i=>(H s hs c B ν hc hcB hB1 hν i).1)).2.1,
    (mid_centered_L1_row U₂ hU2 _ ENNReal.ofReal_ne_top (fun i=>(H s hs c B ν hc hcB hB1 hν i).2)).2.1⟩
end RieszChaos.ProofsB

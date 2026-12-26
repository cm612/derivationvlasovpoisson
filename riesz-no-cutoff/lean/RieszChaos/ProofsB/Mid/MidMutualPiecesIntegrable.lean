module
public import RieszChaos.ProofsB.Mid.MidCenteredL1Row
public import RieszChaos.ProofsB.Mid.MidMutualSmallRows
public import RieszChaos.ProofsB.Mid.MidN2Adapter
public import RieszChaos.ProofsB.IndDSplit
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
theorem mid_mutual_annulus_integrable {α T c B ν : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hB1 : B≤1) (hν : 0<ν)
    {s : ℝ} (hs : s∈profileTimeInterval T) (i : Phase) :
    let μ := vlasovMeasure f s
    let A (k : Phase) := midAnnulusRaw α χ c B ν i k
    Integrable A μ := by
  intro μ A
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs
  have hB : 0<B := hc.trans_le hcB
  have H := N2.integrable_rawKernel_row hframe hs hs hχ hB hc hν hcB (by linarith [hα.1] : 0<α) i
  have he (k : Phase) : N2.rawKernel α χ B c ν Φ s s i k=A k := by
    rw [mid_N2_raw_eq,hframe.characteristics.identity s hs,hframe.characteristics.identity s hs]
  simp_rw [he] at H
  exact H

theorem mid_mutual_outer_integrable {α T c B ν : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hB1 : B≤1) (hν : 0<ν)
    {s : ℝ} (hs : s∈profileTimeInterval T) (i : Phase) :
    let μ := vlasovMeasure f s
    let U₀ (k : Phase) := regularisedKernel α χ B (i.1-k.1)
    Integrable U₀ μ := by
  intro μ U₀
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs
  have hB : 0<B := hc.trans_le hcB
  have hU0m : Measurable (U₀) := (rk_regKernel_contDiff hα.1 hχ hB).continuous.measurable.comp (measurable_const.sub measurable_fst)
  have hU0I : Integrable (U₀) μ := by
    obtain ⟨hm,hbnd,_,_,_⟩ := mid_mutual_soft_outer_facts (d:=0) hχ hα.1 hB hB1 (by linarith : α≤2-0)
    exact (integrable_const _).mono' hU0m.aestronglyMeasurable (ae_of_all _ (hbnd i))
  exact hU0I

theorem mid_mutual_inner_integrable {α T c B ν : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hB1 : B≤1) (hν : 0<ν)
    {s : ℝ} (hs : s∈profileTimeInterval T) (i : Phase) :
    let μ := vlasovMeasure f s
    let U₁ (k : Phase) := χ (‖i.1-k.1‖/c)•rieszKernel α (i.1-k.1)
    Integrable U₁ μ := by
  intro μ U₁
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs
  have hB : 0<B := hc.trans_le hcB
  have hCut (a : ℝ) (ha : 0<a) : Continuous (fun w : Pos=>χ (‖w‖/a)) := by
    exact hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const _) (fun w=>by change 0≤‖w‖/a; positivity)
  have hU1m : Measurable (U₁) := ((hCut c hc).measurable.comp (measurable_const.sub measurable_fst)).smul ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst))
  obtain ⟨C₁,C₂,hC₁,hC₂,H⟩ := mid_mutual_small_rows (d:=0) hα hα2 le_rfl (by linarith) hb hframe hχ
  have hU1I : Integrable (U₁) μ := by
    refine ⟨hU1m.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simpa only [← ofReal_norm] using ((H s hs c B ν hc hcB hB1 hν i).1.trans_lt ENNReal.ofReal_lt_top)
  exact hU1I

theorem mid_mutual_slow_integrable {α T c B ν : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hB1 : B≤1) (hν : 0<ν)
    {s : ℝ} (hs : s∈profileTimeInterval T) (i : Phase) :
    let μ := vlasovMeasure f s
    let U₂ (k : Phase) := χ (‖i.2-k.2‖/ν)•midAnnulusSpace α χ c B (i.1-k.1)
    Integrable U₂ μ := by
  intro μ U₂
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs
  have hB : 0<B := hc.trans_le hcB
  have hCut (a : ℝ) (ha : 0<a) : Continuous (fun w : Pos=>χ (‖w‖/a)) := by
    exact hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const _) (fun w=>by change 0≤‖w‖/a; positivity)
  have hU2m : Measurable (U₂) := ((hCut ν hν).measurable.comp (measurable_const.sub measurable_snd)).smul (((rk_regKernel_contDiff hα.1 hχ hc).continuous.sub (rk_regKernel_contDiff hα.1 hχ hB).continuous).measurable.comp (measurable_const.sub measurable_fst))
  obtain ⟨C₁,C₂,hC₁,hC₂,H⟩ := mid_mutual_small_rows (d:=0) hα hα2 le_rfl (by linarith) hb hframe hχ
  have hU2I : Integrable (U₂) μ := by
    refine ⟨hU2m.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simpa only [← ofReal_norm] using ((H s hs c B ν hc hcB hB1 hν i).2.trans_lt ENNReal.ofReal_lt_top)
  exact hU2I

theorem mid_mutual_pieces_integrable {α T c B ν : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hB1 : B≤1) (hν : 0<ν)
    {s : ℝ} (hs : s∈profileTimeInterval T) (i : Phase) :
    let μ := vlasovMeasure f s
    let A (k : Phase) := midAnnulusRaw α χ c B ν i k
    let U₀ (k : Phase) := regularisedKernel α χ B (i.1-k.1)
    let U₁ (k : Phase) := χ (‖i.1-k.1‖/c)•rieszKernel α (i.1-k.1)
    let U₂ (k : Phase) := χ (‖i.2-k.2‖/ν)•midAnnulusSpace α χ c B (i.1-k.1)
    Integrable A μ ∧ Integrable U₀ μ ∧ Integrable U₁ μ ∧ Integrable U₂ μ := by
  intro μ A U₀ U₁ U₂
  exact ⟨mid_mutual_annulus_integrable hα hα2 hb hframe hχ hc hcB hB1 hν hs i,
    mid_mutual_outer_integrable hα hα2 hb hframe hχ hc hcB hB1 hν hs i,
    mid_mutual_inner_integrable hα hα2 hb hframe hχ hc hcB hB1 hν hs i,
    mid_mutual_slow_integrable hα hα2 hb hframe hχ hc hcB hB1 hν hs i⟩
end RieszChaos.ProofsB

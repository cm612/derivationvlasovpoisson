module
public import RieszChaos.ProofsB.Cut.NineSoft
public import RieszChaos.ProofsB.Cut.CoulSliceField
public import RieszChaos.ProofsB.Mid.MidMutualPiecesIntegrable
public import RieszChaos.ProofsB.Mid.MidMutualSmallRows
public import RieszChaos.ProofsB.Mid.MidN2Adapter
public import RieszChaos.ProofsB.IndDSplit
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000 in
theorem cut_nine_split (D : CutTrial) {N : ℕ} (hn : 1 ≤ N) (hα2 : D.α ≤ 2)
    {c B ν : ℝ} (hc : 0<c) (hcB : c≤B) (hB1 : B≤1) (hν : 0<ν)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) (hpos : ∀ z, 0 ≤ D.F N s z) :
    let μ := vlasovMeasure (D.F N) s
    let A (i k : Phase) := midAnnulusRaw D.α D.χ c B ν i k
    let U₀ (i k : Phase) := regularisedKernel D.α D.χ B (i.1-k.1)
    let U₁ (i k : Phase) := D.χ (‖i.1-k.1‖/c)•rieszKernel D.α (i.1-k.1)
    let U₂ (i k : Phase) := D.χ (‖i.2-k.2‖/ν)•midAnnulusSpace D.α D.χ c B (i.1-k.1)
    let ctr (U : Phase→Phase→Pos) (i k : Phase) := U i k-∫ y,U i y ∂μ
    ∀ i k, rieszKernel D.α (position i-position k)-rieszField D.α (D.F N) s (position i)-centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ s s i k
      =ctr U₀ i k+ctr U₁ i k+ctr U₂ i k := by
  intro μ A U₀ U₁ U₂ ctr i k
  haveI : IsProbabilityMeasure μ := D.prob N hn s (profileTimeInterval_subset hs)
  have hB : 0<B := hc.trans_le hcB
  have he (k : Phase) : rieszKernel D.α (position i-position k)= A i k+U₀ i k+U₁ i k+U₂ i k :=
    mid_mutual_soft_split (α:=D.α) (χ:=D.χ) hc hcB i k
  have hα := D.hα
  have hχ := D.hχ
  have hCut (a : ℝ) (ha : 0<a) : Continuous (fun w : Pos=>D.χ (‖w‖/a)) :=
    hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const _) (fun w=>by change 0≤‖w‖/a; positivity)
  obtain ⟨_,_,_,_,H⟩ := cut_nine_small_rows (d:=0) D hα2 le_rfl (by linarith)
  have hU1m : Measurable (U₁ i) := ((hCut c hc).measurable.comp (measurable_const.sub measurable_fst)).smul
    ((pr_rieszKernel_measurable D.α).comp (measurable_const.sub measurable_fst))
  have hU2m : Measurable (U₂ i) := ((hCut ν hν).measurable.comp (measurable_const.sub measurable_snd)).smul
    (((rk_regKernel_contDiff hα.1 hχ hc).continuous.sub (rk_regKernel_contDiff hα.1 hχ hB).continuous).measurable.comp
      (measurable_const.sub measurable_fst))
  have h1i : Integrable (U₁ i) μ := by
    refine ⟨hU1m.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simpa only [← ofReal_norm] using ((H N hn s hs c B ν hc hcB hB1 hν i).1.trans_lt ENNReal.ofReal_lt_top)
  have h2i : Integrable (U₂ i) μ := by
    refine ⟨hU2m.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simpa only [← ofReal_norm] using ((H N hn s hs c B ν hc hcB hB1 hν i).2.trans_lt ENNReal.ofReal_lt_top)
  have h0i : Integrable (U₀ i) μ := by
    have hU0m : Measurable (U₀ i) :=
      (rk_regKernel_contDiff hα.1 hχ hB).continuous.measurable.comp (measurable_const.sub measurable_fst)
    obtain ⟨_,hbnd,_,_,_⟩ := mid_mutual_soft_outer_facts (d:=0) hχ hα.1 hB hB1 (by linarith : D.α≤2-0)
    exact (integrable_const _).mono' hU0m.aestronglyMeasurable (ae_of_all _ (hbnd i))
  have hki : Integrable (fun k => rieszKernel D.α (position i - position k)) μ := by
    obtain ⟨_,_,HK⟩ := cut_nine_riesz D
    have hkm : Measurable (fun k => rieszKernel D.α (position i - position k)) :=
      (pr_rieszKernel_measurable D.α).comp (measurable_const.sub measurable_fst)
    refine ⟨hkm.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simpa only [← ofReal_norm] using ((HK N hn s hs (position i)).trans_lt ENNReal.ofReal_lt_top)
  have hAi : Integrable (A i) μ := by
    refine (((hki.sub h2i).sub h1i).sub h0i).congr (ae_of_all _ fun k => ?_)
    simp only [Pi.sub_apply,he]
    abel
  have hK : rieszField D.α (D.F N) s (position i)=∫ k,rieszKernel D.α (position i-position k) ∂μ :=
    (cut_slice_kernel_fubini (D.meas N hn s (profileTimeInterval_subset hs)) hpos
      (fun x => rieszKernel D.α (position i - x)) hki).symm
  simp_rw [he] at hK
  have h01 : Integrable (fun k=>A i k+U₀ i k) μ := hAi.add h0i
  have h012 : Integrable (fun k=>A i k+U₀ i k+U₁ i k) μ := h01.add h1i
  rw [integral_add h012 h2i,integral_add h01 h1i,integral_add hAi h0i] at hK
  have hR : centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ s s i k=A i k-∫ y,A i y ∂μ := by
    unfold centredKernel centring
    have hr (y : Phase) : rawKernel D.α D.χ B c ν D.flow.Φ s s i y=A i y := by rw [mid_N2_raw_eq,D.frame.characteristics.identity s (profileTimeInterval_subset hs),D.frame.characteristics.identity s (profileTimeInterval_subset hs)]
    simp_rw [hr]
    rfl
  rw [he,hK,hR]
  unfold ctr
  abel
end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.Mid.MidRetainedFirstRow
public import RieszChaos.ProofsB.Cut.SubReadyMixture
public import RieszChaos.ProofsB.Cut.MixJetCanonical

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 650000 in
theorem cut_mix_retained_first_row (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ,0≤C ∧ ∀ N : ℕ,1≤N → ∀ s∈Icc 0 D.T,∀ c B ν : ℝ,0<c→c≤B→0<ν→
      let R := centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ s s
      let μ := vlasovMeasure (D.F N) s
      Measurable (Function.uncurry R) ∧ (∀ i k,‖R i k‖≤2*c^(-D.α)) ∧
      (∀ i,∫ k,R i k ∂μ=0) ∧ RowL1Bound μ R C := by
  obtain ⟨Q,hQ,HQ⟩ := cut_sub_mixture_bare_row D hm
  let C := Q.toReal
  have HC N hN s hs x := (HQ N hN s hs x).trans_eq (ENNReal.ofReal_toReal hQ.ne).symm
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hα := D.hα
  have hχ := D.hχ
  refine ⟨2*C,by positivity,?_⟩
  intro N hN s hs c B ν hc hcB hν R μ
  have hs' : s∈profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := D.prob N hN s hs'
  let K := rawKernel D.α D.χ B c ν D.flow.Φ s s
  have hKm : Measurable (Function.uncurry K) := measurable_rawKernel_fixed D.frame hs' hs' hχ (hc.trans_le hcB) hc hν
  have hKb (i k : Phase) : ‖K i k‖≤c^(-D.α) := norm_rawKernel_le_cpow (by linarith [hα.1]) hχ (hc.trans_le hcB) hc hν hcB D.flow.Φ s s i k
  have hdom (i k : Phase) : ‖K i k‖≤‖rieszKernel D.α (position i-position k)‖ := by
    unfold K rawKernel relPos relVel
    rw [D.frame.characteristics.identity s hs',D.frame.characteristics.identity s hs',norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutFactor_abs_le_one hχ (hc.trans_le hcB) hc hν hcB _ _)
  have hrow (i : Phase) : Integrable (K i) μ ∧ ∫ k,‖K i k‖ ∂μ≤C := by
    have hm : Measurable (K i) := by
      change Measurable (Function.uncurry K ∘ (fun k : Phase=>(i,k)))
      exact hKm.comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (K i) μ := (integrable_const _).mono' hm.aestronglyMeasurable (ae_of_all _ (hKb i))
    have H := (lintegral_mono (fun k=>ENNReal.ofReal_le_ofReal (hdom i k))).trans (HC N hN s hs (position i))
    rw [←ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _=>norm_nonneg _)] at H
    exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp H⟩
  have hcol (k : Phase) : Integrable (fun i=>K i k) μ ∧ ∫ i,‖K i k‖ ∂μ≤C := by
    have hm : Measurable (fun i=>K i k) := by
      change Measurable (Function.uncurry K ∘ (fun i : Phase=>(i,k)))
      exact hKm.comp (measurable_id.prodMk measurable_const)
    have hi : Integrable (fun i=>K i k) μ := (integrable_const _).mono' hm.aestronglyMeasurable (ae_of_all _ fun i=>hKb i k)
    have hdom' (i : Phase) : ‖K i k‖≤‖rieszKernel D.α (position k-position i)‖ := by
      refine (hdom i k).trans_eq ?_
      rw [show position i-position k=-(position k-position i) by abel,pr_norm_riesz_neg]
    have H := (lintegral_mono (fun i=>ENNReal.ofReal_le_ofReal (hdom' i))).trans (HC N hN s hs (position k))
    rw [←ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _=>norm_nonneg _)] at H
    exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp H⟩
  have hmean (i : Phase) : ‖∫ y,K i y ∂μ‖≤C := (norm_integral_le_integral_norm _).trans (hrow i).2
  have hMm : Measurable (fun i=>∫ y,K i y ∂μ) := hKm.stronglyMeasurable.integral_prod_right'.measurable
  have hRm : Measurable (Function.uncurry R) := hKm.sub (hMm.comp measurable_fst)
  have hRb (i k : Phase) : ‖R i k‖≤2*c^(-D.α) := by
    have hmean' : ‖∫ y,K i y ∂μ‖≤c^(-D.α) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      exact (integral_mono (hrow i).1.norm (integrable_const _) (hKb i)).trans_eq (by simp)
    change ‖K i k-(∫ y,K i y ∂μ)‖≤2*c^(-D.α)
    exact (norm_sub_le _ _).trans ((add_le_add (hKb i k) hmean').trans_eq (by ring))
  have hRr (i : Phase) : Integrable (fun k=>R i k) μ := (hrow i).1.sub (integrable_const _)
  have hRc (k : Phase) : Integrable (fun i=>R i k) μ :=
    (integrable_const _).mono' (hRm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ae_of_all _ fun i=>hRb i k)
  refine ⟨hRm,hRb,?_,fun i=>(hRr i).norm,fun k=>(hRc k).norm,?_,?_⟩
  · intro i
    change (∫ k,K i k-(∫ y,K i y ∂μ) ∂μ)=0
    rw [integral_sub (hrow i).1 (integrable_const _)]
    simp
  · intro i
    refine (integral_mono (hRr i).norm ((hrow i).1.norm.add (integrable_const C)) (fun k=>?_)).trans ?_
    · exact (norm_sub_le _ _).trans (add_le_add le_rfl (hmean i))
    · rw [integral_add' (hrow i).1.norm (integrable_const _)]
      simp only [integral_const,probReal_univ,one_smul]
      linarith [(hrow i).2]
  · intro k
    refine (integral_mono (hRc k).norm ((hcol k).1.norm.add (integrable_const C)) (fun i=>?_)).trans ?_
    · exact (norm_sub_le _ _).trans (add_le_add le_rfl (hmean i))
    · rw [integral_add' (hcol k).1.norm (integrable_const _)]
      simp only [integral_const,probReal_univ,one_smul]
      linarith [(hcol k).2]

set_option maxHeartbeats 550000 in
theorem cut_mix_N2_mean_eq (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {r s : ℝ} (hr : r ∈ profileTimeInterval D.T) (hs : s ∈ profileTimeInterval D.T)
    {c B ν : ℝ} (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν) (z : Phase) :
    N2.centring D.α (D.F N) D.χ B c ν D.flow.Φ r s z =
      midAnnulusMean D.α D.χ c B ν (D.F N) r (D.flow.Φ r s z) := by
  let G := fun w => midAnnulusRaw D.α D.χ c B ν (D.flow.Φ r s z) w
  have hpair : Measurable (fun w : Phase => (D.flow.Φ r s z,w)) :=
    measurable_const.prodMk measurable_id
  have hG : Measurable G := by
    have H := (mid_annulus_raw_continuous D.hα.one_lt D.hχ hc hcB hν).measurable.comp hpair
    convert H using 1 <;> rfl
  have hmp := cut_mix_canonical_measure_preserving D hm N hN s hs r hr
  have H : (∫ w,G (D.flow.Φ r s w) ∂vlasovMeasure (D.F N) s) =
      ∫ w,G w ∂vlasovMeasure (D.F N) r := by
    rw [← hmp.map_eq,integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable]
  change (∫ w,N2.rawKernel D.α D.χ B c ν D.flow.Φ r s z w ∂vlasovMeasure (D.F N) s) = _
  simp_rw [mid_N2_raw_eq]
  change (∫ w,G (D.flow.Φ r s w) ∂vlasovMeasure (D.F N) s) = _
  rw [H]
  have hp := cut_mix_density_bracket D hm 0
  obtain ⟨_,_,hp⟩ := hp
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (D.meas N hN r hr).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal ((hp N r hr _).1)]
  rfl

end RieszChaos.ProofsB

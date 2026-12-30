module
public import RieszChaos.ProofsB.Mid.MidRetainedRow
public import RieszChaos.ProofsB.Mid.MidActualTransferRows
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs RieszChaos.N2 MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
/-- Actual instantaneous retained annulus first rows, with a
uniform bound independent of all microscopic scales. -/
theorem mid_retained_first_row {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 T,∀ c B ν : ℝ,0<c→c≤B→0<ν→
      let R := centredKernel α f χ B c ν Φ s s
      let μ := vlasovMeasure f s
      Measurable (Function.uncurry R) ∧ (∀ i k,‖R i k‖≤2*c^(-α)) ∧
      (∀ i,∫ k,R i k ∂μ=0) ∧ RowL1Bound μ R C := by
  obtain ⟨C,hC,HC⟩ := inddb_mu_kernel_unif hα hb hframe
  refine ⟨2*C,by positivity,?_⟩
  intro s hs c B ν hc hcB hν R μ
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  let K := rawKernel α χ B c ν Φ s s
  have hKm : Measurable (Function.uncurry K) := measurable_rawKernel_fixed hframe hs' hs' hχ (hc.trans_le hcB) hc hν
  have hKb (i k : Phase) : ‖K i k‖≤c^(-α) := norm_rawKernel_le_cpow (by linarith [hα.1]) hχ (hc.trans_le hcB) hc hν hcB Φ s s i k
  have hdom (i k : Phase) : ‖K i k‖≤‖rieszKernel α (position i-position k)‖ := by
    unfold K rawKernel relPos relVel
    rw [hframe.characteristics.identity s hs',hframe.characteristics.identity s hs',norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutFactor_abs_le_one hχ (hc.trans_le hcB) hc hν hcB _ _)
  have hrow (i : Phase) : Integrable (K i) μ ∧ ∫ k,‖K i k‖ ∂μ≤C := by
    have hm : Measurable (K i) := by
      change Measurable (Function.uncurry K ∘ (fun k : Phase=>(i,k)))
      exact hKm.comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (K i) μ := (integrable_const _).mono' hm.aestronglyMeasurable (ae_of_all _ (hKb i))
    have H := (lintegral_mono (fun k=>ENNReal.ofReal_le_ofReal (hdom i k))).trans (HC s hs' (position i))
    rw [←ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _=>norm_nonneg _)] at H
    exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp H⟩
  have hcol (k : Phase) : Integrable (fun i=>K i k) μ ∧ ∫ i,‖K i k‖ ∂μ≤C := by
    have hm : Measurable (fun i=>K i k) := by
      change Measurable (Function.uncurry K ∘ (fun i : Phase=>(i,k)))
      exact hKm.comp (measurable_id.prodMk measurable_const)
    have hi : Integrable (fun i=>K i k) μ := (integrable_const _).mono' hm.aestronglyMeasurable (ae_of_all _ fun i=>hKb i k)
    have hdom' (i : Phase) : ‖K i k‖≤‖rieszKernel α (position k-position i)‖ := by
      refine (hdom i k).trans_eq ?_
      rw [show position i-position k=-(position k-position i) by abel,pr_norm_riesz_neg]
    have H := (lintegral_mono (fun i=>ENNReal.ofReal_le_ofReal (hdom' i))).trans (HC s hs' (position k))
    rw [←ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _=>norm_nonneg _)] at H
    exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp H⟩
  have hmean (i : Phase) : ‖∫ y,K i y ∂μ‖≤C := (norm_integral_le_integral_norm _).trans (hrow i).2
  have hMm : Measurable (fun i=>∫ y,K i y ∂μ) := hKm.stronglyMeasurable.integral_prod_right'.measurable
  have hRm : Measurable (Function.uncurry R) := hKm.sub (hMm.comp measurable_fst)
  have hRb (i k : Phase) : ‖R i k‖≤2*c^(-α) := by
    have hmean' : ‖∫ y,K i y ∂μ‖≤c^(-α) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      exact (integral_mono (hrow i).1.norm (integrable_const _) (hKb i)).trans_eq (by simp)
    change ‖K i k-(∫ y,K i y ∂μ)‖≤2*c^(-α)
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
end RieszChaos.ProofsB

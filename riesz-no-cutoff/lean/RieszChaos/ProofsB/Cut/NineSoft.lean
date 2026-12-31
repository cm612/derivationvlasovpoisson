module
public import RieszChaos.ProofsB.Cut.NineSmall
public import RieszChaos.ProofsB.Mid.MidMutualSoftOuterFacts
public import RieszChaos.ProofsB.Mid.MidRetainedFirstRow
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs RieszChaos.N2 MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
theorem cut_nine_spatial (D : CutTrial) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ N s, s ∈ Icc 0 D.T → ∀ x : Pos,
      (∫⁻ v : Pos, ENNReal.ofReal (D.F N s (x,v))) ≤ M := by
  rcases D.regime with ⟨hF,hb,_⟩|⟨hm,_⟩
  · obtain ⟨M,hM,H⟩ := inddb_spatial_unif hb
    exact ⟨M,hM,fun N s hs => by rw [hF N]; exact H s (profileTimeInterval_subset hs)⟩
  · exact cut_swc_mix_spatial_mass D hm

theorem cut_nine_riesz (D : CutTrial) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ x : Pos,
      (∫⁻ z : Phase, ENNReal.ofReal ‖rieszKernel D.α (x-position z)‖ ∂vlasovMeasure (D.F N) s) ≤
        ENNReal.ofReal C := by
  obtain ⟨C,hC,HC⟩ := cut_nine_kin D
  refine ⟨C+1,by positivity,?_⟩
  intro N hn s hs x
  haveI := D.prob N hn s (profileTimeInterval_subset hs)
  have H := HC N hn s hs 1 one_pos x
  rw [Real.one_rpow,mul_one] at H
  have hα0 : 0 < D.α := by linarith [D.hα.1]
  calc
    _ ≤ ∫⁻ z : Phase, ENNReal.ofReal ‖ind_Kin D.α 1 (x-position z)‖ + 1 ∂vlasovMeasure (D.F N) s := by
      apply lintegral_mono
      intro z
      dsimp only
      unfold ind_Kin
      split
      · exact le_add_of_nonneg_right bot_le
      · rename_i h
        rw [norm_zero,ENNReal.ofReal_zero,zero_add,indb_kernel_norm_eq hα0]
        exact ENNReal.ofReal_le_one.mpr
          (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h) (neg_nonpos.mpr hα0.le))
    _ ≤ _ := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
        ENNReal.ofReal_add hC zero_le_one,ENNReal.ofReal_one]
      exact add_le_add H le_rfl

set_option maxHeartbeats 780000 in
theorem cut_nine_soft (D : CutTrial) {d : ℝ}
    (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-D.α) :
    ∃ C C₂ : ℝ,0≤C ∧ 0≤C₂ ∧ ∀ N, 1 ≤ N → ∀ s∈Icc 0 D.T,∀ B : ℝ,0<B→B≤1→
    let μ := vlasovMeasure (D.F N) s
    let K (i k : Phase) := regularisedKernel D.α D.χ B (position i-position k)
    let R (i k : Phase) := K i k-∫ y,K i y ∂μ
    Measurable (Function.uncurry R) ∧
    (∀ i k,‖R i k‖≤2*B^(-2+d)) ∧ (∀ i,∫ k,R i k ∂μ=0) ∧
    RowL1Bound μ R C ∧ (∀ i,∫ k,‖R i k‖^2 ∂μ≤(C₂*B^(-(1:ℝ)/2+d))^2) ∧
    (∀ i k : Phase, fderiv ℝ (fun v : Pos=>R (i.1,v) k) i.2=0) := by
  obtain ⟨C,hC,HC⟩ := cut_nine_riesz D
  obtain ⟨M,hMfinite,hM⟩ := cut_nine_spatial D
  obtain ⟨Cr,hCr,hr⟩ := mid_annulus_real_nonneg d D.α D.hα.1 hd hdhalf (by linarith)
  let C₂ := max M.toReal 0*Cr+1
  have hC₂ : 0≤C₂ := by unfold C₂; positivity
  refine ⟨2*C,Real.sqrt C₂,by positivity,Real.sqrt_nonneg _,?_⟩
  intro N hN s hs B hB hB1 μ K R
  haveI : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  obtain ⟨hKm,hKb,hdom,hKsym,_⟩ := mid_mutual_soft_outer_facts D.hχ D.hα.1 hB hB1 (by linarith : D.α≤2-d)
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
    have he (i : Phase) : ‖K i k‖=‖K k i‖ := hKsym i k
    simp_rw [he]
    exact ⟨hi,(hrow k).2⟩
  have hmean (i : Phase) : ‖∫ y,K i y ∂μ‖≤C := (norm_integral_le_integral_norm _).trans (hrow i).2
  have hMm : Measurable (fun i=>∫ y,K i y ∂μ) := hKm.stronglyMeasurable.integral_prod_right'.measurable
  have hRm : Measurable (Function.uncurry R) := hKm.sub (hMm.comp measurable_fst)
  have hRb (i k : Phase) : ‖R i k‖≤2*B^(-2+d) := by
    have hmean' : ‖∫ y,K i y ∂μ‖≤B^(-2+d) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      exact (integral_mono (hrow i).1.norm (integrable_const _) (hKb i)).trans_eq (by simp)
    exact (norm_sub_le _ _).trans ((add_le_add (hKb i k) hmean').trans_eq (by ring))
  have hRr (i : Phase) : Integrable (fun k=>R i k) μ := (hrow i).1.sub (integrable_const _)
  have hRc (k : Phase) : Integrable (fun i=>R i k) μ :=
    (integrable_const _).mono' (hRm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ae_of_all _ fun i=>hRb i k)
  refine ⟨hRm,hRb,?_,⟨fun i=>(hRr i).norm,fun k=>(hRc k).norm,?_,?_⟩,?_,?_⟩
  · intro i
    change (∫ k,K i k-(∫ y,K i y ∂μ) ∂μ)=0
    rw [integral_sub (hrow i).1 (integrable_const _)]
    simp
  · intro i
    refine (integral_mono (hRr i).norm ((hrow i).1.norm.add (integrable_const C)) (fun k=>(norm_sub_le _ _).trans (add_le_add le_rfl (hmean i)))).trans ?_
    rw [integral_add' (hrow i).1.norm (integrable_const _)]
    simp only [integral_const,probReal_univ,one_smul]
    linarith [(hrow i).2]
  · intro k
    refine (integral_mono (hRc k).norm ((hcol k).1.norm.add (integrable_const C)) (fun i=>(norm_sub_le _ _).trans (add_le_add le_rfl (hmean i)))).trans ?_
    rw [integral_add' (hcol k).1.norm (integrable_const _)]
    simp only [integral_const,probReal_univ,one_smul]
    linarith [(hcol k).2]
  · intro i
    have hK2 : Integrable (fun k=>‖K i k‖^2) μ :=
      (integrable_const ((B^(-2+d))^2)).mono' ((hKm.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun k=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hKb i k) 2)
    have hsoft (k : Phase) : ‖K i k‖≤‖ind_Kout D.α B (position i-position k)‖ := by
      by_cases hx : ‖position i-position k‖≤B
      · change ‖regularisedKernel D.α D.χ B (position i-position k)‖≤_
        rw [rk_regKernel_eq_zero_of_norm_le D.hχ hB hx,norm_zero]
        exact norm_nonneg _
      · unfold ind_Kout ind_Kin
        rw [if_neg hx,sub_zero]
        exact hdom i k
    have hfm := D.meas N hN s (profileTimeInterval_subset hs)
    have H := mid_kout_spatial_explicit D.α d D.hα.1 hd hdhalf (by linarith) (D.F N) s M.toReal Cr hfm
      (fun u=>by rw [ENNReal.ofReal_toReal hMfinite]; exact hM N s hs u) inferInstance hCr hr B hB hB1 (position i)
    have H' := (lintegral_mono (fun k=>ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hsoft k) 2))).trans H
    rw [←ofReal_integral_eq_lintegral_ofReal hK2 (ae_of_all _ fun _=>sq_nonneg _)] at H'
    have hrow' : ∫ k,‖K i k‖^2 ∂μ≤C₂*B^(-1+2*d) := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H'
    change (∫ k,‖K i k-(∫ y,K i y ∂μ)‖^2 ∂μ)≤_
    rw [mid_centered_vector_row (K i) (hrow i).1 hK2]
    refine (sub_le_self _ (sq_nonneg _)).trans (hrow'.trans_eq ?_)
    rw [mul_pow,Real.sq_sqrt hC₂,←Real.rpow_natCast,←Real.rpow_mul hB.le]
    congr 1; ring
  · intro i k
    change fderiv ℝ (fun v : Pos=>regularisedKernel D.α D.χ B (i.1-position k)-∫ y,regularisedKernel D.α D.χ B (i.1-position y) ∂μ) i.2=0
    simp
end RieszChaos.ProofsB

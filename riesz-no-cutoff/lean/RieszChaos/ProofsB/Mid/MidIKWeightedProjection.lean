module
public import RieszChaos.ProofsB.Mid.MidIKChordTransfer
public import RieszChaos.ProofsB.Mid.MidDominatedProjection
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- Integrate the transferred common-shift majorant in k and the Hessian
in i before taking the force m-second norm. All rough suprema used
solely for integrability. -/
theorem mid_ik_weighted_projection {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ}
    (M : Phase×Phase→ℝ) (D : Phase→ℝ) (F : Phase→Phase→Pos)
    (R : (Phase×Phase)→Phase→ℝ)
    (hMm : Measurable M) (hDm : Measurable D) (hFm : Measurable (Function.uncurry F))
    (hRm : Measurable (Function.uncurry R))
    {B K J E C₂ H κ BR : ℝ} (hB : 0≤B) (hK : 0≤K) (hJ : 0≤J) (hE : 0≤E)
    (hC₂ : 0≤C₂) (hH : 0≤H) (hκ : 0≤κ) (hBR : 0≤BR)
    (hMb : ∀ q,|M q|≤B) (hD0 : ∀ i,0≤D i) (hDb : ∀ i,D i≤K)
    (hFb : ∀ i m,‖F i m‖≤J) (hRb : ∀ q m,|R q m|≤BR)
    (hMr : ∀ i,∫ k,M (i,k)^2 ∂μ≤C₂^2)
    (hDr : ∫ i,D i ∂μ≤H)
    (hFr : ∀ i,∫ m,‖F i m‖^2 ∂μ≤κ^2)
    (htransfer : ∀ m,(∫⁻ q,ENNReal.ofReal |R q m| ∂(μ.prod μ))≤
      ENNReal.ofReal (((N:ℝ)⁻¹)^2*E)*(∫⁻ q,ENNReal.ofReal (M q^2*‖F q.1 m‖*D q.1) ∂(μ.prod μ))) :
    (∫ m,(∫ q,R q m ∂(μ.prod μ))^2 ∂μ)≤(E*C₂^2*H*κ/(N:ℝ)^2)^2 := by
  let ρ := μ.prod μ
  let a (q : Phase×Phase) := ((N:ℝ)⁻¹)^2*E*M q^2*D q.1
  let G (q : Phase×Phase) (m : Phase) := ‖F q.1 m‖
  let V (q : Phase×Phase) (m : Phase) := a q*G q m
  let Ba := ((N:ℝ)⁻¹)^2*E*B^2*K
  let L := ((N:ℝ)⁻¹)^2*E*C₂^2*H
  have hBa : 0≤Ba := by unfold Ba; positivity
  have hL : 0≤L := by unfold L; positivity
  have ham : Measurable a := ((hMm.pow_const 2).const_mul _).mul (hDm.comp measurable_fst)
  have ha0 (q : Phase×Phase) : 0≤a q := by unfold a; positivity [hD0 q.1]
  have hab (q : Phase×Phase) : a q≤Ba := by
    unfold a Ba
    have hM : M q^2≤B^2 := by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMb q) 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hM (by positivity)) (hDb q.1) (hD0 _) (by positivity)
  have hGm : Measurable (Function.uncurry G) := by
    have hmap : Measurable (fun q : (Phase×Phase)×Phase=>(q.1.1,q.2)) := measurable_fst.fst.prodMk measurable_snd
    exact (hFm.comp hmap).norm
  have hVm : Measurable (Function.uncurry V) := (ham.comp measurable_fst).mul hGm
  have hAi : Integrable a ρ := (integrable_const Ba).mono' ham.aestronglyMeasurable (ae_of_all _ fun q=>by rw [Real.norm_eq_abs,abs_of_nonneg (ha0 q)]; exact hab q)
  have haL : ∫ q,a q ∂ρ≤L := by
    rw [integral_prod _ hAi]
    have hDi : Integrable D μ := (integrable_const K).mono' hDm.aestronglyMeasurable (ae_of_all _ fun i=>by rw [Real.norm_eq_abs,abs_of_nonneg (hD0 i)]; exact hDb i)
    have hi := integral_mono hAi.integral_prod_left (hDi.const_mul (((N:ℝ)⁻¹)^2*E*C₂^2)) (fun i=>by
      change (∫ k,((N:ℝ)⁻¹)^2*E*M (i,k)^2*D i ∂μ)≤_
      simp_rw [integral_mul_const,integral_const_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMr i) (by positivity)) (hD0 i))
    rw [integral_const_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hDr (by positivity))
  have hVV (m : Phase) : Integrable (fun q=>V q m) ρ := by
    have hm : Measurable (fun q=>V q m) := hVm.comp (measurable_id.prodMk measurable_const)
    refine (integrable_const (Ba*J)).mono' hm.aestronglyMeasurable (ae_of_all _ fun q=>?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ha0 q) (norm_nonneg _))]
    exact mul_le_mul (hab q) (hFb q.1 m) (norm_nonneg _) hBa
  have hRI (m : Phase) : Integrable (fun q=>R q m) ρ := by
    have hm : Measurable (fun q=>R q m) := hRm.comp (measurable_id.prodMk measurable_const)
    exact (integrable_const BR).mono' hm.aestronglyMeasurable (ae_of_all _ fun q=>by rw [Real.norm_eq_abs]; exact hRb q m)
  have hp (m : Phase) : |∫ q,R q m ∂ρ|≤∫ q,V q m ∂ρ := by
    have H' := htransfer m
    have he (q : Phase×Phase) : ENNReal.ofReal (V q m)=ENNReal.ofReal (((N:ℝ)⁻¹)^2*E)*ENNReal.ofReal (M q^2*‖F q.1 m‖*D q.1) := by
      rw [←ENNReal.ofReal_mul (by positivity)]
      unfold V a G
      congr 1; ring
    have hm : Measurable (fun q : Phase×Phase=>ENNReal.ofReal (M q^2*‖F q.1 m‖*D q.1)) := by
      have hmap : Measurable (fun q : Phase×Phase=>(q.1,m)) := measurable_fst.prodMk measurable_const
      exact (((hMm.pow_const 2).mul (hFm.comp hmap).norm).mul (hDm.comp measurable_fst)).ennreal_ofReal
    have hEq : (∫⁻ q,ENNReal.ofReal (V q m) ∂ρ)=ENNReal.ofReal (((N:ℝ)⁻¹)^2*E)*(∫⁻ q,ENNReal.ofReal (M q^2*‖F q.1 m‖*D q.1) ∂ρ) := by
      simp_rw [he]
      exact lintegral_const_mul _ hm
    change (∫⁻ q,ENNReal.ofReal |R q m| ∂ρ)≤_ at H'
    rw [←hEq,←ofReal_integral_eq_lintegral_ofReal (hRI m).abs (ae_of_all _ fun _=>abs_nonneg _),
      ←ofReal_integral_eq_lintegral_ofReal (hVV m) (ae_of_all _ fun q=>mul_nonneg (ha0 q) (norm_nonneg _))] at H'
    have hpos : 0≤∫ q,V q m ∂ρ := integral_nonneg (fun q=>mul_nonneg (ha0 q) (norm_nonneg _))
    exact abs_integral_le_integral_abs.trans ((ENNReal.ofReal_le_ofReal_iff hpos).mp H')
  have HV := mid_dominated_projection_l2 (μ:=ρ) (ν:=μ) a G V ham hGm hVm hBa hJ hL hκ ha0 hab
    (fun _ _=>norm_nonneg _) (fun q m=>hFb q.1 m)
    (fun q m=>by unfold V; rw [abs_of_nonneg (mul_nonneg (ha0 q) (norm_nonneg _))]) haL (fun q=>hFr q.1)
  have hVm' : Measurable (fun m=>∫ q,V q m ∂ρ) := (hVm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hVb (m : Phase) : |∫ q,V q m ∂ρ|≤Ba*J := abs_integral_le_integral_abs.trans
    ((integral_mono (hVV m).abs (integrable_const _) (fun q=>by rw [abs_of_nonneg (mul_nonneg (ha0 q) (norm_nonneg _))]; exact mul_le_mul (hab q) (hFb q.1 m) (norm_nonneg _) hBa)).trans_eq (by simp))
  have hV2 : Integrable (fun m=>(∫ q,V q m ∂ρ)^2) μ := (integrable_const ((Ba*J)^2)).mono' (hVm'.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun m=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hVb m) 2)
  have H' := integral_mono_of_nonneg (ae_of_all _ fun m=>sq_nonneg (∫ q,R q m ∂ρ)) hV2 (ae_of_all _ fun m=>by
    change (∫ q,R q m ∂ρ)^2≤(∫ q,V q m ∂ρ)^2
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp m) 2)
  exact H'.trans (HV.trans_eq (by unfold L; ring))
end RieszChaos.ProofsB

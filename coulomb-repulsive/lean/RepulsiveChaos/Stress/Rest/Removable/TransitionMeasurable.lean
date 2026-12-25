module
public import RepulsiveChaos.Stress.Rest.Growing.TransitionInterval

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

/-! Bounded measurable version of the signed coarea and suffix estimates.
The crossing-pair telescope uses only the cap, not continuity of the scalar.
This is useful for gated scores with finitely many removal times. -/

theorem signed_level_coarea_measurable {r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r) {I g : ℝ → ℝ}
    (hI : Measurable I) {CI : ℝ} (hCI : ∀ t ∈ Icc 0 T, |I t| ≤ CI) (hg : Continuous g) (hsupp : ∀ ρ, ρ ∉ Icc (1 / 2 : ℝ) 1 → g ρ = 0) :
    Integrable (fun ρ => g ρ * ∑' t : ℝ, if regularCrossing r T ρ t then
      (if 0 < deriv r t then (1:ℝ) else -1)*I t else 0) ∧
    (∫ t in Ioo 0 T, g (r t) * deriv r t * I t) =
      ∫ ρ, g ρ * ∑' t : ℝ, if regularCrossing r T ρ t then
        (if 0 < deriv r t then (1 : ℝ) else -1) * I t else 0 := by
  classical
  let K := restClamp T
  let J := fun t => g (r t)*I (K t)
  let sg := fun t => if 0 < deriv r t then (1:ℝ) else -1
  let q := fun t => sg t * J t
  have hCI0 : 0 ≤ CI := (abs_nonneg _).trans (hCI 0 ⟨le_rfl,hT⟩)
  have hJ : Measurable J := (hg.comp hr.continuous).measurable.mul
    (hI.comp (restClamp_cont _).measurable)
  have hdr : Continuous (deriv r) := (contDiff_one_iff_deriv.mp hr).2
  have hsg : Measurable sg := Measurable.ite (measurableSet_lt measurable_const hdr.measurable)
    measurable_const measurable_const
  have hq : Measurable q := hsg.mul hJ
  have hb (u : ℝ) : |q u| = |J u| := by
    unfold q sg
    split <;> simp
  have hmajor : IntegrableOn (fun u => CI * |g (r u)| * |deriv r u|) (Ioo 0 T) volume :=
    ((continuous_const.mul (hg.comp hr.continuous).abs).mul hdr.abs).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hdom : IntegrableOn (fun u => |J u| * |deriv r u|) (Ioo 0 T) volume := by
    refine hmajor.mono' ((continuous_abs.measurable.comp hJ).mul hdr.abs.measurable).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    unfold J
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by
      rw [mul_comm CI]
      exact mul_le_mul_of_nonneg_left (hCI _ (restClamp_mem hT u)) (abs_nonneg _)) (abs_nonneg _)
  have hIp : IntegrableOn (fun u => max 0 (q u) * |deriv r u|) (Ioo 0 T) volume := by
    refine hdom.mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact ((measurable_const.max hq).mul hdr.abs.measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_max_left _ _) (abs_nonneg _))]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [← hb u]
      exact max_le (abs_nonneg _) (le_abs_self _)
  have hIm : IntegrableOn (fun u => max 0 (-q u) * |deriv r u|) (Ioo 0 T) volume := by
    refine hdom.mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact ((measurable_const.max hq.neg).mul hdr.abs.measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_max_left _ _) (abs_nonneg _))]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [← hb u]
      exact max_le (abs_nonneg _) (neg_le_abs _)
  obtain ⟨hInt,h⟩ := signed_crossing_coarea hT hr q hq hIp hIm
  have hleft (t : ℝ) (ht : t ∈ Ioo 0 T) : g (r t)*deriv r t*I t = q t * |deriv r t| := by
    have he : K t = t := restClamp_eq (Ioo_subset_Icc_self ht)
    unfold q sg J
    rw [he]
    split
    · rw [abs_of_pos ‹0 < deriv r t›]; ring
    · rw [abs_of_nonpos (le_of_not_gt ‹¬0 < deriv r t›)]; ring
  have hright (rho : ℝ) :
      (∑' t : ℝ, if regularCrossing r T rho t then q t else 0) =
        g rho * ∑' t : ℝ, if regularCrossing r T rho t then
        (if 0 < deriv r t then (1:ℝ) else -1)*I t else 0 := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro t
    by_cases ht : regularCrossing r T rho t
    · have he : K t = t := restClamp_eq (Ioo_subset_Icc_self ht.1)
      rw [if_pos ht,if_pos ht]
      unfold q J sg
      rw [he,ht.2.1]
      ring
    · rw [if_neg ht,if_neg ht,mul_zero]
  refine ⟨hInt.congr (Eventually.of_forall hright),?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hleft,h]
  exact integral_congr_ae (Eventually.of_forall hright)

theorem complete_difference_aemeasurable_measurable {r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hr : ContDiff ℝ 1 r) {I : ℝ → ℝ} (hI : Measurable I) :
    AEMeasurable (fun rho => ∑' e : ℝ × ℝ, if CompleteExcursion r T rho e then
      I e.2-I e.1 else 0) volume := by
  let J := fun t => I (restClamp T t)
  have hJ : Measurable J := hI.comp (restClamp_cont _).measurable
  let w := fun e : ℝ × ℝ => J e.2-J e.1
  have hw : Measurable w := (hJ.comp measurable_snd).sub (hJ.comp measurable_fst)
  refine (complete_sum_aemeasurable r hT hr w hw).congr (Eventually.of_forall fun rho => ?_)
  apply tsum_congr
  intro e
  by_cases he : CompleteExcursion r T rho e
  · have hleft : e.1 ∈ Icc 0 T := ⟨he.1,he.2.1.le.trans he.2.2.1⟩
    have hright : e.2 ∈ Icc 0 T := ⟨he.1.trans he.2.1.le,he.2.2.1⟩
    simp only [if_pos he,w,J,restClamp_eq hleft,restClamp_eq hright]
  · simp only [if_neg he]

/-- B4's abstract coarea formula. The two unmatched regular crossings cost
at most 2 times the integrand cap times the switch-derivative cap. -/
theorem generic_pair_level_formula_measurable {r : ℝ → ℝ} {T CI Cθ : ℝ} (hT : 0 ≤ T)
    (hr : ContDiff ℝ 1 r) {I : ℝ → ℝ} (hI : Measurable I)
    (hCI : ∀ u ∈ Icc 0 T, |I u| ≤ CI)
    (hθ : ∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ) :
    |(∫ u in Icc 0 T, deriv stressTheta (r u)*deriv r u*I u) -
      ∫ rho in Icc (1/2:ℝ) 1, deriv stressTheta rho *
        ∑' e : ℝ × ℝ, if CompleteExcursion r T rho e then (I e.2-I e.1) else 0| ≤ 2*Cθ*CI := by
  classical
  let g := deriv stressTheta
  let S := Icc (1/2:ℝ) 1
  let ν := volume.restrict S
  let X := fun rho => g rho * ∑' u : ℝ, if regularCrossing r T rho u then
        (if 0 < deriv r u then (1:ℝ) else -1)*I u else 0
  let Y := fun rho => g rho * ∑' e : ℝ × ℝ, if CompleteExcursion r T rho e then
      (I e.2-I e.1) else 0
  have hCI0 : 0 ≤ CI := (abs_nonneg _).trans (hCI 0 ⟨le_rfl,hT⟩)
  have hCθ0 : 0 ≤ Cθ := (hθ 0).1.trans (hθ 0).2
  obtain ⟨_,_,hθdiff,_,hθzero,_⟩ := theta_facts
  have hg : Continuous g := (contDiff_infty_iff_deriv.mp hθdiff).2.continuous
  have hsupp : ∀ rho, rho ∉ S → g rho = 0 := fun rho h => hθzero rho (fun hh => h (Ioo_subset_Icc_self hh))
  obtain ⟨hX,hXe⟩ := signed_level_coarea_measurable hT hr hI hCI hg hsupp
  have hXν : Integrable X ν := hX.integrableOn
  have hYae : AEMeasurable Y volume := hg.measurable.aemeasurable.mul (complete_difference_aemeasurable_measurable hT hr hI)
  have hYν : AEMeasurable Y ν := hYae.mono_measure Measure.restrict_le_self
  have hcrit : ∀ᵐ rho : ℝ ∂volume, rho ∉ CriticalValues r T := by
    rw [ae_iff]; simpa only [not_not,setOf_mem_eq] using criticalValues_null r T hr
  have h0 : ∀ᵐ rho : ℝ ∂volume, r 0 ≠ rho := by
    rw [ae_iff]; simp only [not_ne_iff]
    have he : {rho : ℝ | r 0 = rho} = {r 0} := by ext x; simp [eq_comm]
    rw [he,measure_singleton]
  have hT' : ∀ᵐ rho : ℝ ∂volume, r T ≠ rho := by
    rw [ae_iff]; simp only [not_ne_iff]
    have he : {rho : ℝ | r T = rho} = {r T} := by ext x; simp [eq_comm]
    rw [he,measure_singleton]
  have hdiff : ∀ᵐ rho ∂ν, |X rho-Y rho| ≤ 2*Cθ*CI := by
    apply ae_mono Measure.restrict_le_self
    filter_upwards [hcrit,h0,hT'] with rho hc hl hh
    obtain ⟨P,hP,he⟩ := crossing_sum_telescope hT hr hc hl hh I hCI
    have hsum : (∑' e : ℝ × ℝ, if CompleteExcursion r T rho e then I e.2-I e.1 else 0) =
        ∑ e ∈ P,(I e.2-I e.1) := by
      rw [tsum_eq_sum (s:=P)]
      · apply Finset.sum_congr rfl; intro e he'; rw [if_pos ((hP e).mp he')]
      · intro e he'; rw [if_neg (fun hh' => he' ((hP e).mpr hh'))]
    unfold X Y
    rw [← mul_sub,abs_mul,abs_of_nonneg (hθ rho).1,hsum]
    calc
      _ ≤ g rho*(2*CI) := mul_le_mul_of_nonneg_left he (hθ rho).1
      _ ≤ Cθ*(2*CI) := mul_le_mul_of_nonneg_right (hθ rho).2 (by positivity)
      _ = _ := by ring
  have hYI : Integrable Y ν := by
    haveI : IsFiniteMeasure ν := ⟨by simp [ν,S,Real.volume_Icc]⟩
    refine (hXν.norm.add (integrable_const (2*Cθ*CI))).mono' hYν.aestronglyMeasurable ?_
    filter_upwards [hdiff] with rho h
    change |Y rho| ≤ ‖X rho‖+2*Cθ*CI
    rw [Real.norm_eq_abs]
    have hy : |Y rho| ≤ |X rho|+|X rho-Y rho| := by
      have hh := abs_add_le (X rho) (Y rho-X rho)
      rw [show X rho+(Y rho-X rho)=Y rho by ring,abs_sub_comm (Y rho) (X rho)] at hh
      exact hh
    exact hy.trans (add_le_add le_rfl h)
  have hfull : (∫ rho,X rho) = ∫ rho in S,X rho := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with rho
    by_cases hm : rho ∈ S
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm]
      unfold X
      rw [hsupp rho hm,zero_mul]
  have hleft : (∫ u in Icc 0 T, g (r u)*deriv r u*I u) = ∫ rho in S,X rho := by
    rw [integral_Icc_eq_integral_Ioo,hXe]
    exact hfull
  change |(∫ u in Icc 0 T,g (r u)*deriv r u*I u) - ∫ rho in S,Y rho| ≤ _
  rw [hleft,← integral_sub hXν hYI,← Real.norm_eq_abs]
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,S,Real.volume_Icc]⟩
  have hnorm : ∀ᵐ u ∂ν, ‖X u-Y u‖ ≤ 2*Cθ*CI := hdiff.mono (fun u h => by simpa [Real.norm_eq_abs] using h)
  have hbound := norm_integral_le_of_norm_le_const (μ:=ν) (f:=fun u => X u-Y u) hnorm
  have hvol : ν.real univ ≤ 1 := by
    rw [measureReal_def,show ν univ = volume S by simp [ν],Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  exact hbound.trans (mul_le_of_le_one_right (by positivity) hvol)

theorem suffix_pair_level_formula_measurable {r I : ℝ → ℝ} {l T CI Cθ : ℝ}
    (hl : l ∈ Icc 0 T) (hr : ContDiff ℝ 1 r) (hI : Measurable I)
    (hCI : ∀ u ∈ Icc 0 T, |I u| ≤ CI)
    (hθ : ∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ) :
    |(∫ u in Icc l T, deriv stressTheta (r u)*deriv r u*I u) -
      ∫ ρ in Icc (1/2:ℝ) 1, deriv stressTheta ρ *
        ∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ l ≤ e.1 then I e.2-I e.1 else 0| ≤
      2*Cθ*CI := by
  let r' := fun t => r (t+l)
  let I' := fun t => I (t+l)
  have hT : 0 ≤ T-l := sub_nonneg.mpr hl.2
  have hshift : ∀ t ∈ Icc 0 (T-l), t+l ∈ Icc 0 T := by
    intro t ht
    exact ⟨by linarith [ht.1,hl.1],by linarith [ht.2]⟩
  have hr' : ContDiff ℝ 1 r' := hr.comp (contDiff_id.add contDiff_const)
  have hI' : Measurable I' := hI.comp (continuous_id.add continuous_const).measurable
  have hcap : ∀ t ∈ Icc 0 (T-l), |I' t| ≤ CI :=
    fun t ht => hCI _ (hshift t ht)
  have h := generic_pair_level_formula_measurable hT hr' hI' hcap hθ
  have hder (t : ℝ) : deriv r' t = deriv r (t+l) := by
    have hd := ((hr.differentiable (by norm_num)) (t+l)).hasDerivAt
    simpa only [r',Function.comp_def,mul_one,id_eq] using (hd.comp t ((hasDerivAt_id t).add_const l)).deriv
  have hleft : (∫ t in Icc 0 (T-l), deriv stressTheta (r' t)*deriv r' t*I' t) =
      ∫ t in Icc l T, deriv stressTheta (r t)*deriv r t*I t := by
    simp only [hder,r',I']
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hl.2]
    have hh := intervalIntegral.integral_comp_add_right
      (fun t => deriv stressTheta (r t)*deriv r t*I t) l (a := 0) (b := T-l)
    simpa using hh
  let E : ℝ × ℝ ≃ ℝ × ℝ :=
    { toFun := fun e => (e.1+l,e.2+l)
      invFun := fun e => (e.1-l,e.2-l)
      left_inv := by intro e; ext <;> simp
      right_inv := by intro e; ext <;> simp }
  have hright (ρ : ℝ) :
      (∑' e : ℝ × ℝ, if CompleteExcursion r' (T-l) ρ e then I' e.2-I' e.1 else 0) =
        ∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ l ≤ e.1 then I e.2-I e.1 else 0 := by
    rw [← E.tsum_eq (fun e : ℝ × ℝ => if CompleteExcursion r T ρ e ∧ l ≤ e.1 then I e.2-I e.1 else 0)]
    apply tsum_congr
    intro e
    change (if CompleteExcursion r' (T-l) ρ e then I (e.2+l)-I (e.1+l) else 0) =
      if CompleteExcursion r T ρ (e.1+l,e.2+l) ∧ l ≤ e.1+l then I (e.2+l)-I (e.1+l) else 0
    rw [complete_suffix_iff hl.1]
    split_ifs <;> rfl
  simp only [hleft,hright] at h
  exact h

theorem suffix_integral_le_measurable {r I : ℝ → ℝ} {l T CI Cθ M : ℝ}
    (hl : l ∈ Icc 0 T) (hr : ContDiff ℝ 1 r) (hI : Measurable I)
    (hCI : ∀ u ∈ Icc 0 T, |I u| ≤ CI)
    (hθ : ∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ)
    (hM : 0 ≤ M) (V : ℝ → ℝ≥0∞)
    (hV : AEMeasurable V (volume.restrict (Icc (1/2:ℝ) 1)))
    (hbound : ∀ᵐ ρ ∂volume.restrict (Icc (1/2:ℝ) 1),
      ENNReal.ofReal |∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ l ≤ e.1 then I e.2-I e.1 else 0| ≤
        ENNReal.ofReal M + V ρ) :
    ENNReal.ofReal |∫ u in Icc l T, deriv stressTheta (r u)*deriv r u*I u| ≤
      ENNReal.ofReal (2*Cθ*CI)+ENNReal.ofReal Cθ*(ENNReal.ofReal M+∫⁻ ρ in Icc (1/2:ℝ) 1,V ρ) := by
  let S := Icc (1/2:ℝ) 1
  let μ := volume.restrict S
  let F := fun ρ => ∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ l ≤ e.1 then I e.2-I e.1 else 0
  let X := ∫ u in Icc l T, deriv stressTheta (r u)*deriv r u*I u
  let Y := ∫ ρ in S, deriv stressTheta ρ * F ρ
  have hCθ0 : 0 ≤ Cθ := (hθ 0).1.trans (hθ 0).2
  have hCI0 : 0 ≤ CI := (abs_nonneg _).trans (hCI 0 ⟨le_rfl,hl.1.trans hl.2⟩)
  have hxy : |X-Y| ≤ 2*Cθ*CI := suffix_pair_level_formula_measurable hl hr hI hCI hθ
  have hY : ENNReal.ofReal |Y| ≤ ENNReal.ofReal Cθ*(ENNReal.ofReal M+∫⁻ ρ,V ρ ∂μ) := by
    calc
      _ ≤ ∫⁻ ρ, ENNReal.ofReal |deriv stressTheta ρ * F ρ| ∂μ := by
        simpa only [Y,Real.eNorm_eq_ofReal_abs] using
          (eNorm_integral_le_lintegral_eNorm (μ:=μ) (fun ρ => deriv stressTheta ρ * F ρ))
      _ ≤ ∫⁻ ρ, ENNReal.ofReal Cθ*(ENNReal.ofReal M+V ρ) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hbound] with ρ hρ
        rw [abs_mul,abs_of_nonneg (hθ ρ).1,ENNReal.ofReal_mul (hθ ρ).1]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hθ ρ).2) hρ
      _ = ENNReal.ofReal Cθ*((∫⁻ _ρ,ENNReal.ofReal M ∂μ)+∫⁻ ρ,V ρ ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left' aemeasurable_const]
      _ ≤ _ := by
        have hvol : μ univ ≤ 1 := by
          unfold μ S
          rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
          norm_num
        rw [lintegral_const]
        exact mul_le_mul_of_nonneg_left (add_le_add
          ((mul_le_mul_of_nonneg_left hvol bot_le).trans_eq (mul_one _)) le_rfl) bot_le
  calc
    _ ≤ ENNReal.ofReal (|X-Y|+|Y|) := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [sub_add_cancel] using abs_add_le (X-Y) Y
    _ = ENNReal.ofReal |X-Y|+ENNReal.ofReal |Y| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add (ENNReal.ofReal_le_ofReal hxy) hY

end RepulsiveChaos.StressRest

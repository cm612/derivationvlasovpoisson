module
public import RepulsiveChaos.Stress.Rest.CompleteEnum
public import RepulsiveChaos.Stress.Rest.Theta

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Complete-excursion sum with its two endpoint weights is measurable a.e.
for an arbitrary locally continuous time integrand. -/
theorem complete_difference_aemeasurable {r : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hr : ContDiff ℝ 1 r) {I : ℝ → ℝ} (hI : ContinuousOn I (Icc 0 T)) :
    AEMeasurable (fun rho => ∑' e : ℝ × ℝ, if CompleteExcursion r T rho e then
      I e.2-I e.1 else 0) volume := by
  let J := fun t => I (restClamp T t)
  have hJ : Continuous J := hI.comp_continuous (restClamp_cont _) (restClamp_mem hT)
  let w := fun e : ℝ × ℝ => J e.2-J e.1
  have hw : Measurable w := ((hJ.comp continuous_snd).sub (hJ.comp continuous_fst)).measurable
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
theorem generic_pair_level_formula {r : ℝ → ℝ} {T CI Cθ : ℝ} (hT : 0 ≤ T)
    (hr : ContDiff ℝ 1 r) {I : ℝ → ℝ} (hI : ContinuousOn I (Icc 0 T))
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
  obtain ⟨hX,hXe⟩ := signed_level_coarea_integrable hT hr hI hg hsupp
  have hXν : Integrable X ν := hX.integrableOn
  have hYae : AEMeasurable Y volume := hg.measurable.aemeasurable.mul (complete_difference_aemeasurable hT hr hI)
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

end RepulsiveChaos.StressRest

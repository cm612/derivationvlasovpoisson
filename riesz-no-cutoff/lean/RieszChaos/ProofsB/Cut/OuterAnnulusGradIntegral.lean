module

public import RieszChaos.ProofsB.Cut.OuterAnnulusGrad
public import RieszChaos.ProofsB.Cut.OuterAnnulusRegular

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped Interval

/-- First-mark velocity gradient of the exact full-annulus primitive. -/
noncomputable def cut_outer_annulus_grad (T h α : ℝ) (χ : ℝ → ℝ) (a r : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (x y : Phase) : ℝ :=
  ‖(fderiv ℝ (fun q : Phase × Phase => ∫ u in (0:ℝ)..h,
      mshF T h (bKernel (cut_annulus_pair α χ a r f)) Φ s q u) (x,y)).comp
    (((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)).prod
      (0 : Pos →L[ℝ] Phase))‖

set_option maxHeartbeats 690000 in
theorem cut_outer_annulus_grad_integral {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (hα₂ : α ≤ 2)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) :
    ∃ H > 0, ∃ C ≥ 0, ∀ a r h s : ℝ, 0 < a → a ≤ r → r ≤ 2*a →
      r ≤ h → h ≤ H → s ∈ Icc 0 T → ∀ x y : Phase,
      cut_outer_annulus_grad T h α χ a r f Φ s x y ≤
        ∫ u in (0:ℝ)..h, varSupGradBound α C r Φ s x y u := by
  obtain ⟨H,hH,C,hC,hbound⟩ := cut_outer_annulus_grad_point hf hα hα₂ hχ hΦ
  refine ⟨min H 1, lt_min hH zero_lt_one, C, hC, ?_⟩
  intro a r h s ha har hra hrh hh hs x y
  have hr : 0 < r := ha.trans_le har
  have hh0 := hr.trans_le hrh
  have hh1 := hh.trans (min_le_right H 1)
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let V : Set ℝ := (fun u : ℝ => (u, y)) ⁻¹' {q : ℝ × Phase |
    ‖position (Φ (micClamp T (s + q.1)) s x) - position (Φ (micClamp T (s + q.1)) s q.2)‖
      ≤ 2 * r}
  have hV : MeasurableSet V :=
    (shgVis_joint (r := r) hf.hT hΦ hs' x).preimage (measurable_id.prodMk measurable_const)
  let G : ℝ → ℝ := fun u => C * (r + u) *
    (r ^ (-1 - α) * V.indicator (fun _ => (1 : ℝ)) u + r ^ (2 - α))
  have hG : Measurable G :=
    (measurable_const.mul (measurable_const.add measurable_id)).mul
      ((measurable_const.mul (measurable_const.indicator hV)).add measurable_const)
  have hint : IntervalIntegrable (varSupGradBound α C r Φ s x y) volume 0 h := by
    have hGi : IntervalIntegrable G volume 0 h := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh0.le]
      let B := C * (r + h) * (r ^ (-1 - α) + r ^ (2 - α))
      have hBi : IntegrableOn (fun _ : ℝ => B) (Ioc (0 : ℝ) h) volume :=
        integrableOn_const measure_Ioc_lt_top.ne
      apply hBi.mono' hG.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 ≤ u := hu.1.le
      have hi : 0 ≤ V.indicator (fun _ => (1 : ℝ)) u :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have hi1 : V.indicator (fun _ => (1 : ℝ)) u ≤ 1 :=
        by
          by_cases hmem : u ∈ V
          · rw [indicator_of_mem hmem]
          · rw [indicator_of_notMem hmem]
            exact zero_le_one
      rw [Real.norm_of_nonneg (show 0 ≤ G u by dsimp [G]; positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hu.2 r) hC)
        (add_le_add_left (by simpa using
          (mul_le_mul_of_nonneg_left hi1 (Real.rpow_nonneg hr.le (-1 - α)))) _) (by positivity)
        (mul_nonneg hC (add_nonneg hr.le hh0.le))
    apply hGi.congr
    intro u hu
    rw [uIoc_of_le hh0.le] at hu
    unfold G varSupGradBound
    rw [← shgVis_eq hf.hT hs hh1 (Ioc_subset_Icc_self hu) x]
    congr 3
  unfold cut_outer_annulus_grad
  refine ContinuousLinearMap.opNorm_le_bound _
    (intervalIntegral.integral_nonneg hh0.le (fun u hu =>
      varSup_grad_nonneg hC hr Φ s x y hu.1)) fun v => ?_
  let β := bKernel (cut_annulus_pair α χ a r f)
  have hβc := cut_outer_annulus_continuousOn hα hf hχ ha har
  have hβd (t : ℝ) (ht : t ∈ profileTimeInterval T) (w : Phase × Phase) :
      DifferentiableAt ℝ (fun q : Phase × Phase => β t q.1 q.2) w :=
    (cut_outer_annulus_hasFDerivAt hα hf hχ ha har ht w).differentiableAt
  have hβpg := cut_outer_annulus_fderiv_continuousOn hα hf hχ ha har
  change ‖fderiv ℝ (fun q : Phase × Phase => ∫ u in (0:ℝ)..h, mshF T h β Φ s q u)
      (x,y) ((0,v),0)‖ ≤ _
  rw [mshInt_fderiv_apply hf.hT hΦ hh0 hβc hβd hβpg]
  let D := fun u : ℝ => mshDv T h β Φ s (x,y) u ((0,v),0)
  have hmap : Continuous (fun u : ℝ => (s,(x,y),u)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hD : Continuous D := (mshDv_continuous hf.hT hΦ h hβpg ((0,v),0)).comp hmap
  change ‖∫ u in (0 : ℝ)..h, D u‖ ≤
    (∫ u in (0 : ℝ)..h, varSupGradBound α C r Φ s x y u) * ‖v‖
  rw [← intervalIntegral.integral_mul_const]
  exact (intervalIntegral.norm_integral_le_integral_norm hh0.le).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo hh0.le
      hD.norm.continuousOn.intervalIntegrable (hint.mul_const _)
      (fun u hu => hbound a r h s ha har hra hrh (hh.trans (min_le_left H 1)) hs x y u
        (Ioo_subset_Ioc_self hu) v))

end RieszChaos.ProofsB

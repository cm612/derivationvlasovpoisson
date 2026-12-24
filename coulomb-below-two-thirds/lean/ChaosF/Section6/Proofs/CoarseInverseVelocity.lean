module
public import ChaosF.Section6.Proofs.CoarseShellBounds
public import ChaosF.Section6.Proofs.CoarseVisitCap

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Uniform expected inverse-cube relative speed restricted to a spatial
ball: the logarithm follows from the full spatial-velocity density. -/
theorem coarse_inverse_velocity {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s t : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad)
    (μ : Measure Phase) (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s)
    (z : Phase) (r a : ℝ) (hr : 0 < r) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫⁻ z', ({z' | ‖(φ t s z).1-(φ t s z').1‖ ≤ r}).indicator
      (fun z' => ENNReal.ofReal (((a+‖(φ t s z).2-(φ t s z').2‖)^3)⁻¹)) z' ∂μ ≤
      ENNReal.ofReal (K*r^3*(8*C*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/a)+2)+coarseMassK C c)) := by
  let d := fun z' : Phase => ‖(φ t s z).2-(φ t s z').2‖
  let S := {z' : Phase | ‖(φ t s z).1-(φ t s z').1‖ ≤ r}
  let T₁ := {z' : Phase | d z' ≤ 1}
  let g := fun z' => ENNReal.ofReal (((a+d z')^3)⁻¹)
  let M := K*C*RepulsiveChaos.spatialBallConstant^2*r^3
  have hC := hf.C_pos.le
  have hM : 0 ≤ M := by unfold M; positivity
  have hM₀ := coarseMassK_nonneg C c hf.C_pos.le
  have hc := (coarse_reference_transport hf hφ hs ht).1
  have hdm : Measurable d := (measurable_const.sub hc.measurable.snd).norm
  have hSm : MeasurableSet S := measurableSet_le (measurable_const.sub hc.measurable.fst).norm measurable_const
  have hT : MeasurableSet T₁ := measurableSet_le hdm measurable_const
  have hg : Measurable g := ENNReal.measurable_ofReal.comp ((measurable_const.add hdm).pow_const _).inv
  have hnear := coarse_shell_three μ d hdm (fun _ => norm_nonneg _) S hSm a 1 M ha ha1 hM
    (fun v hl hu => by
      have hh := coarse_transported_box_mass hf hφ hs ht μ K hK hμ (φ t s z).1 (φ t s z).2 r v hr.le (ha.trans_le hl).le
      change μ (S ∩ {z' | d z' ≤ v}) ≤ _
      have he : S ∩ {z' | d z' ≤ v} = {z' | ‖(φ t s z).1-(φ t s z').1‖ ≤ r ∧ ‖(φ t s z).2-(φ t s z').2‖ ≤ v} := rfl
      rw [he]
      exact hh)
  have hfar : ∫⁻ z', (S ∩ T₁ᶜ).indicator g z' ∂μ ≤ ENNReal.ofReal (K*coarseMassK C c*r^3) := by
    rw [lintegral_indicator (hSm.inter hT.compl)]
    calc
      _ ≤ ∫⁻ _z' in S ∩ T₁ᶜ, 1 ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hSm.inter hT.compl)] with z' hz'
        have hv : 1 < d z' := lt_of_not_ge hz'.2
        change ENNReal.ofReal (((a+d z')^3)⁻¹) ≤ 1
        rw [←ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (show 1 ≤ a+d z' by linarith))
      _ = μ (S ∩ T₁ᶜ) := by simp [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ μ S := measure_mono inter_subset_left
      _ ≤ _ := coarse_one_mass hf hφ hs ht μ K hK hμ _ r hr
  have he : S.indicator g = fun z' => (S ∩ T₁).indicator g z' + (S ∩ T₁ᶜ).indicator g z' := by
    funext z'
    by_cases hz : z' ∈ S <;> by_cases hzt : z' ∈ T₁ <;> simp [hz,hzt]
  have hlog : 0 ≤ Real.logb 2 (1/a) := Real.logb_nonneg (by norm_num) ((le_div_iff₀ ha).mpr (by simpa using ha1))
  change ∫⁻ z', S.indicator g z' ∂μ ≤ _
  rw [he,lintegral_add_left (hg.indicator (hSm.inter hT))]
  refine (add_le_add hnear hfar).trans_eq ?_
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold M
  ring
end ChaosF.Proofs

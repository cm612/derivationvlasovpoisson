module

public import RieszChaos.ProofsB.ExactCoulombCutoffL1
public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.ProofsB.ECM1SmoothKernel
public import RieszChaos.Proofs.Centring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Integrability of `z ↦ f_t(z) • K(x - x_z)` on phase space. -/
lemma soft_phase_riesz_kernel_integrable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) (x : Pos) :
    Integrable (fun z : Phase => f t z • rieszKernel 2 (x - z.1)) (volume : Measure Phase) := by
  have hF : Measurable (fun z : Phase => f t z • rieszKernel 2 (x - z.1)) :=
    (hf.regularity.slice_contDiff t ht).continuous.measurable.smul
      ((RieszChaos.ProofsB.measurable_rieszKernel 2).comp
        (measurable_const.sub measurable_fst))
  rw [Measure.volume_eq_prod, integrable_prod_iff hF.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall fun y =>
      (hf.classical.spatialDensity_integrable t ht y).smul_const (rieszKernel 2 (x - y))
  · have hfield := (hf.classical.field_integrable t ht x).norm
    refine hfield.congr (Filter.Eventually.of_forall fun y => ?_)
    have hρ := ecm1_spatialDensity_nonneg hf ht y
    calc ‖spatialDensity f t y • rieszKernel 2 (x - y)‖
        = spatialDensity f t y * ‖rieszKernel 2 (x - y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hρ]
      _ = ∫ v : Pos, ‖f t (y, v) • rieszKernel 2 (x - y)‖ := by
          rw [spatialDensity, ← integral_mul_const]
          congr 1
          funext v
          rw [norm_smul, Real.norm_of_nonneg (SoftProfileCoulomb.positive_at hf ht (y, v)).le]
      _ = ∫ v : Pos, ‖f t (y, v) • rieszKernel 2 (x - (y, v).1)‖ := by
          rfl

lemma soft_phase_fubini_riesz_field {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) (x : Pos) :
    ∫ z : Phase, f t z • rieszKernel 2 (x - z.1) = rieszField 2 f t x := by
  have hint := soft_phase_riesz_kernel_integrable hf ht x
  rw [Measure.volume_eq_prod,
    integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint)]
  unfold rieszField
  congr 1
  funext y
  show ∫ v : Pos, f t (y, v) • rieszKernel 2 (x - y) = spatialDensity f t y • rieszKernel 2 (x - y)
  rw [spatialDensity, integral_smul_const]

lemma soft_full_force_mean_integrable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) (x : Pos) :
    Integrable (fun z' : Phase => rieszKernel 2 (x - z'.1) - rieszField 2 f t x)
      (vlasovMeasure f t) := by
  rw [ecm1_vlasov_integrable hf ht]
  have e : (fun z' : Phase => f t z' • (rieszKernel 2 (x - z'.1) - rieszField 2 f t x)) =
      fun z' => f t z' • rieszKernel 2 (x - z'.1) - f t z' • rieszField 2 f t x := by
    funext z'; rw [smul_sub]
  rw [e]
  exact (soft_phase_riesz_kernel_integrable hf ht x).sub
    ((hf.classical.integrable t ht).smul_const _)

lemma soft_full_force_mean_second {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : SoftVlasovFrameFields T0 f Φ)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (x : Pos) :
    ∫ z' : Phase, (rieszKernel 2 (x - z'.1) - rieszField 2 f t x)
      ∂(vlasovMeasure f t) = 0 := by
  rw [ecm1_vlasov_integral hf ht]
  have e : (fun z' : Phase => f t z' • (rieszKernel 2 (x - z'.1) - rieszField 2 f t x)) =
      fun z' => f t z' • rieszKernel 2 (x - z'.1) - f t z' • rieszField 2 f t x := by
    funext z'; rw [smul_sub]
  rw [e, integral_sub (soft_phase_riesz_kernel_integrable hf ht x)
    ((hf.classical.integrable t ht).smul_const _),
    soft_phase_fubini_riesz_field hf ht x, integral_smul_const]
  have hmass : ∫ z : Phase, f t z = 1 := ecm1_mass_one hf hΦ hT0 ht
  rw [hmass, one_smul, sub_self]

lemma soft_rieszField_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun x : Pos => rieszField 2 f t x) := by
  have hcont : ContinuousOn (fun p : ℝ × Pos => rieszField 2 f p.1 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Pos)) := soft_rieszField_continuousOn hf
  have hmap : Continuous (fun x : Pos => (t, x)) := continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn
      ((fun p : ℝ × Pos => rieszField 2 f p.1 p.2) ∘ (fun x : Pos => (t, x)))
      (Set.univ : Set Pos) :=
    hcont.comp hmap.continuousOn (fun x _ => ⟨ht, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp).measurable

lemma soft_rieszField_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖rieszField 2 f t x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hf.field_boundedLipschitz.bounded
  refine ⟨C, hC0, fun t ht x => ?_⟩
  have h := hC t ht (x, (0 : Pos))
  unfold kernelRieszField at h
  have hpos : position (((x, (0 : Pos)) : Phase)) = x := rfl
  rw [hpos] at h
  exact h

lemma soft_full_force_weight_integrable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) (w : Pos) :
    Integrable (fun x : Pos =>
      ‖rieszKernel 2 (x - w) - rieszField 2 f t x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)))
      (volume : Measure Pos) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  obtain ⟨C, hC0, hC⟩ := soft_rieszField_bound hf
  have hv : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  have hI := (RieszChaos.Proofs.pr_kernel_weight_integrable hα w).add (hv.const_mul C)
  refine hI.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · refine ((((RieszChaos.ProofsB.measurable_rieszKernel 2).comp
      (measurable_id.sub_const w)).sub (soft_rieszField_measurable hf ht)).norm.mul ?_).aestronglyMeasurable
    exact (measurable_const.add measurable_norm).pow_const _
  · have hP0 : 0 ≤ (1 + ‖x‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hE := hC t ht x
    have hK := norm_sub_le (rieszKernel 2 (x - w)) (rieszField 2 f t x)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hP0)]
    show ‖rieszKernel 2 (x - w) - rieszField 2 f t x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)) ≤
      ‖rieszKernel 2 (x - w)‖ * (1 + ‖x‖) ^ (-(4 : ℝ)) + C * (1 + ‖x‖) ^ (-(4 : ℝ))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hP0

/-- **Soft full linearised kernel centring.** The physical linearised kernel
`T_t` is separately centred with respect to `f_t dz` for a soft Coulomb
profile. -/
theorem soft_linearisedKernel_separatelyCentred {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : SoftVlasovFrameFields T0 f Φ)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    IsSeparatelyCentredKernel (vlasovMeasure f t) (linearisedKernel 2 f t) := by
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · show ∫ z' : Phase, ⟪velocityScore f t z,
        rieszKernel 2 (z.1 - z'.1) - rieszField 2 f t z.1⟫_ℝ
        ∂(vlasovMeasure f t) = 0
    rw [integral_inner (soft_full_force_mean_integrable hf ht z.1),
      soft_full_force_mean_second hf hT0 hΦ ht z.1, inner_zero_right]
  · show ∫ z : Phase, ⟪velocityScore f t z,
        rieszKernel 2 (z.1 - z'.1) - rieszField 2 f t z.1⟫_ℝ
        ∂(vlasovMeasure f t) = 0
    have hGm : Measurable (fun x : Pos =>
        rieszKernel 2 (x - z'.1) - rieszField 2 f t x) :=
      ((RieszChaos.ProofsB.measurable_rieszKernel 2).comp (measurable_id.sub_const _)).sub
        (soft_rieszField_measurable hf ht)
    exact ecm1_velocity_centring hf ht hGm (soft_full_force_weight_integrable hf ht z'.1)

end RieszChaos.ProofsB

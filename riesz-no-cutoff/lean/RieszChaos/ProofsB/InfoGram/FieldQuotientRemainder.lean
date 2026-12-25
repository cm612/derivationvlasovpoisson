module

public import RieszChaos.ProofsB.InfoGram.LogQuotientRemainder

/-! # A relative density quotient controls the actual singular field quotient -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory

/-- For two actual soft profiles, the field quotient is linear in the
base-density weighted log quotient up to a residual controlled by
the true Coulomb row integral. There is no cutoff in either term. -/
theorem infoGram_field_quotient_remainder {T t h M : ℝ} {f g : ℝ→Phase→ℝ}
    (hf : SoftProfileCoulomb T f) (hg : SoftProfileCoulomb T g)
    (ht : t∈softTimeInterval T) (hh : h≠0) (hM : 0≤M) (hsmall : M*|h|≤1)
    (hLog : ∀ z,|Real.log (g t z)-Real.log (f t z)|≤M*|h|) (x : Pos) :
    let d (z : Phase) := (Real.log (g t z)-Real.log (f t z))/h
    ‖h⁻¹ • (rieszField 2 g t x-rieszField 2 f t x) -
      ∫ z : Phase,(f t z*d z) • rieszKernel 2 (x-z.1)‖ ≤
      (M^2*|h|)*(∫ z : Phase,f t z*‖rieszKernel 2 (x-z.1)‖) := by
  intro d
  let K (z : Phase) := rieszKernel 2 (x-z.1)
  have hfp (z : Phase) := SoftProfileCoulomb.positive_at hf ht z
  have hgp (z : Phase) := SoftProfileCoulomb.positive_at hg ht z
  have hfi : Integrable (fun z=>f t z • K z) := soft_phase_riesz_kernel_integrable hf ht x
  have hgi : Integrable (fun z=>g t z • K z) := soft_phase_riesz_kernel_integrable hg ht x
  have hk : Integrable (fun z=>f t z*‖K z‖) := by
    simpa only [norm_smul,Real.norm_of_nonneg (hfp _).le] using hfi.norm
  have hd (z : Phase) : |d z|≤M := by
    rw [show d z = (Real.log (g t z)-Real.log (f t z))/h from rfl,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hh)).mpr (hLog z)
  have hdm : Measurable d := by
    unfold d
    exact ((((hg.regularity.slice_contDiff t ht).continuous.measurable.log).sub
      ((hf.regularity.slice_contDiff t ht).continuous.measurable.log)).div_const _)
  have hdi : Integrable (fun z=>(f t z*d z) • K z) := by
    have H := hfi.bdd_smul M hdm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z=>by simpa only [Real.norm_eq_abs] using hd z)
    exact H.congr (Filter.Eventually.of_forall fun z=>by change d z • (f t z • K z) = _; rw [smul_smul,mul_comm])
  have hDif : Integrable (fun z=>h⁻¹ • (g t z • K z-f t z • K z)) := by
    have H := (hgi.sub hfi).bdd_smul |h⁻¹|
      (aestronglyMeasurable_const (b := h⁻¹))
      (Filter.Eventually.of_forall fun _ : Phase=>by rw [Real.norm_eq_abs])
    exact H.congr (Filter.Eventually.of_forall fun _=>rfl)
  rw [← soft_phase_fubini_riesz_field hg ht x,← soft_phase_fubini_riesz_field hf ht x]
  change ‖h⁻¹ • ((∫ z,g t z • K z)-(∫ z,f t z • K z)) -
    ∫ z,(f t z*d z) • K z‖ ≤ _
  rw [← integral_sub hgi hfi,← integral_smul,← integral_sub hDif hdi]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (hDif.sub hdi).norm (hk.const_mul _) ?_
  intro z
  change ‖h⁻¹ • (g t z • K z-f t z • K z) - (f t z*d z) • K z‖ ≤ (M^2*|h|)*(f t z*‖K z‖)
  rw [← sub_smul,smul_smul,← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm h⁻¹,← div_eq_mul_inv]
  have hr := infoGram_log_quotient_remainder (hfp z) (hgp z) hh hM (hLog z) hsmall
  exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans_eq (by ring)

end RieszChaos.ProofsB

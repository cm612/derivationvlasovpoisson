module

public import RieszChaos.ProofsB.InfoGram.ShortFieldParameter
public import RieszChaos.Proofs.PosteriorFisher

/-! # A normalized log difference controls the genuine Coulomb field increment -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

theorem infoGram_relative_field_change {T t M d : ℝ} {f g : ℝ→Phase→ℝ}
    (hf : SoftProfileCoulomb T f) (hg : SoftProfileCoulomb T g)
    (ht : t∈softTimeInterval T) (hM : 0 ≤ M) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hLog : ∀ z,|Real.log (g t z)-Real.log (f t z)| ≤ M*d) (x : Pos) :
    ‖rieszField 2 g t x-rieszField 2 f t x‖ ≤
      (Real.exp M*M*d)*(∫ p : Phase,f t p*‖rieszKernel 2 (x-p.1)‖) := by
  let K (p : Phase) := rieszKernel 2 (x-p.1)
  have hf0 (p : Phase) := SoftProfileCoulomb.positive_at hf ht p
  have hg0 (p : Phase) := SoftProfileCoulomb.positive_at hg ht p
  have hfi : Integrable (fun p=>f t p • K p) := soft_phase_riesz_kernel_integrable hf ht x
  have hgi : Integrable (fun p=>g t p • K p) := soft_phase_riesz_kernel_integrable hg ht x
  have hI : Integrable (fun p=>f t p*‖K p‖) := by
    simpa only [norm_smul,Real.norm_of_nonneg (hf0 _).le] using hfi.norm
  rw [← soft_phase_fubini_riesz_field hg ht x,← soft_phase_fubini_riesz_field hf ht x]
  change ‖((∫ p,g t p • K p)-(∫ p,f t p • K p))‖ ≤ _
  rw [← integral_sub hgi hfi,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hgi.sub hfi).norm (hI.const_mul _) ?_)
  intro p
  change ‖g t p • K p-f t p • K p‖ ≤ (Real.exp M*M*d)*(f t p*‖K p‖)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  have hh := RieszChaos.Proofs.density_diff_of_log_bound (f t p) (g t p) (M*d)
    (hf0 p) (hg0 p) (mul_nonneg hM hd) (hLog p)
  have hExp : Real.exp (M*d) ≤ Real.exp M := Real.exp_le_exp.mpr (mul_le_of_le_one_right hM hd₁)
  have hc := mul_le_mul_of_nonneg_right hExp (show 0 ≤ M*d by positivity)
  calc
    _ ≤ ((Real.exp (M*d)*(M*d))*f t p)*‖K p‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ ≤ ((Real.exp M*(M*d))*f t p)*‖K p‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (hf0 p).le) (norm_nonneg _)
    _ = _ := by ring

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.VariantSub.FisherEntryStability

/-! # Weighted and integral estimates from a uniform log-density error -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory

theorem variant_log_to_relative {f g e : ℝ} (hf : 0<f) (hg : 0<g) (he : 0≤e)
    (h : |Real.log f-Real.log g| ≤ e) :
    ‖f-g‖ ≤ (Real.exp e-1)*g := by
  have h' := abs_le.mp h
  have hl : Real.exp (-e)*g ≤ f := by
    rw [←Real.exp_log hg,←Real.exp_add,←Real.exp_log hf,Real.exp_le_exp]
    linarith
  have hu : f ≤ Real.exp e*g := by
    rw [←Real.exp_log hg,←Real.exp_add,←Real.exp_log hf,Real.exp_le_exp]
    linarith
  have hh : 1-Real.exp (-e) ≤ Real.exp e-1 := by
    have h₀ : 0<Real.exp e := Real.exp_pos _
    rw [Real.exp_neg]
    apply (le_of_mul_le_mul_right _ h₀)
    have heq : (1-(Real.exp e)⁻¹)*Real.exp e = Real.exp e-1 := by field_simp
    rw [heq]
    nlinarith [sq_nonneg (Real.exp e-1)]
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_,?_⟩
  · have := mul_le_mul_of_nonneg_right hh hg.le
    linarith
  · linarith

theorem variant_log_to_integral {f g : Phase→ℝ} {e : ℝ} (he : 0≤e)
    (hf : IsPositiveProbabilityDensity f) (hg : IsPositiveProbabilityDensity g)
    (h : ∀ z,|Real.log (f z)-Real.log (g z)|≤e) :
    (∫ z,‖f z-g z‖) ≤ Real.exp e-1 := by
  have hi := (hf.integrable.sub hg.integrable).norm
  calc
    _ ≤ ∫ z,(Real.exp e-1)*g z :=
      integral_mono hi (hg.integrable.const_mul _) (fun z=>variant_log_to_relative (hf.positive z) (hg.positive z) he (h z))
    _ = _ := by rw [integral_const_mul,hg.integral_eq_one,mul_one]

end RieszChaos.ProofsB

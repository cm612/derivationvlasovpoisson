module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

/-- A bounded density ratio transfers a positive row moment at its
original scale. -/
theorem signed_moment_of_domination {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    (C : ℝ) (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • ν) (f : α → ℝ)
    (hf : Integrable f ν) (hpos : ∀ z, 0 ≤ f z) :
    ∫ z, f z ∂μ ≤ C * ∫ z, f z ∂ν := by
  refine (integral_mono_measure hμ (ae_of_all _ hpos) (hf.smul_measure ENNReal.ofReal_ne_top)).trans_eq ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul]

/-- Changing a density by a relative error changes an arbitrary
signed/vector mean by that relative error times the absolute first
moment. The proof never passes to the second moment. -/
theorem signed_density_mean_change {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (ν : Measure α)
    (f g : α → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z) (δ : ℝ) (hδ : 0 ≤ δ)
    (hrel : ∀ z, |f z-g z| ≤ δ*g z) (X : α → E)
    (hX : AEStronglyMeasurable X ν)
    (hi : Integrable (fun z => g z • X z) ν) :
    ‖(∫ z, X z ∂(ν.withDensity fun z => ENNReal.ofReal (f z))) -
      (∫ z, X z ∂(ν.withDensity fun z => ENNReal.ofReal (g z)))‖ ≤
      δ*(∫ z, ‖X z‖ ∂(ν.withDensity fun z => ENNReal.ofReal (g z))) := by
  have hfi : Integrable (fun z => f z • X z) ν := by
    refine Integrable.mono' (hi.norm.const_mul (1+δ))
      (hf.aestronglyMeasurable.smul hX) (ae_of_all _ fun z => ?_)
    rw [norm_smul,Real.norm_of_nonneg (hf0 z)]
    change f z*‖X z‖ ≤ (1+δ)*‖g z • X z‖
    rw [norm_smul,Real.norm_of_nonneg (hg0 z),←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hh := (le_abs_self (f z-g z)).trans (hrel z)
    nlinarith
  have hin {F : α → ℝ} (hFm : Measurable F) (hFn : ∀ z, 0 ≤ F z) (Y : α → E) :
      (∫ z, Y z ∂(ν.withDensity fun z => ENNReal.ofReal (F z))) =
        ∫ z, F z • Y z ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun z => ENNReal.ofReal (F z))
      (ENNReal.measurable_ofReal.comp hFm) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hFn _)]
  have hinr : (∫ z, ‖X z‖ ∂(ν.withDensity fun z => ENNReal.ofReal (g z))) =
      ∫ z, g z * ‖X z‖ ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun z => ENNReal.ofReal (g z))
      (ENNReal.measurable_ofReal.comp hg) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hg0 _),smul_eq_mul]
  rw [hin hf hf0 X,hin hg hg0 X,hinr]
  rw [←integral_sub hfi hi]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb (z : α) : ‖f z • X z-g z • X z‖ ≤ δ*‖g z • X z‖ := by
    rw [←sub_smul,norm_smul,norm_smul,Real.norm_of_nonneg (hg0 z),Real.norm_eq_abs,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hrel z) (norm_nonneg _)
  have hh := integral_mono ((hfi.sub hi).norm) (hi.norm.const_mul δ) hb
  rw [integral_const_mul] at hh
  simpa only [Pi.sub_apply,norm_smul,Real.norm_of_nonneg (hg0 _),smul_eq_mul] using hh

end ChaosF.S7

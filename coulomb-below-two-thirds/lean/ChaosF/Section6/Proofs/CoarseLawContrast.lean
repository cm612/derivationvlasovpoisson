module
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal

/-- Two-sided relative domination implies a norm bound on the change of
a vector-valued mean. The residual positive measure is ≤ 2ε ν. -/
theorem coarse_law_contrast {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ε : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (hlo : ENNReal.ofReal (1-ε) • ν ≤ μ) (hhi : μ ≤ ENNReal.ofReal (1+ε) • ν)
    (f : α → V) (hf : Integrable f ν) :
    ‖(∫ z, f z ∂μ)-(∫ z, f z ∂ν)‖ ≤ 3*ε*∫ z, ‖f z‖ ∂ν := by
  let lo := ENNReal.ofReal (1-ε)
  let D := μ - lo • ν
  haveI : IsFiniteMeasure (lo • ν) := ⟨by simp [lo,Measure.smul_apply]⟩
  have hD : D + lo • ν = μ := Measure.sub_add_cancel_of_le hlo
  have hDle : D ≤ ENNReal.ofReal (2*ε) • ν := by
    apply Measure.sub_le_of_le_add
    have hh : ENNReal.ofReal (2*ε) • ν + lo • ν = ENNReal.ofReal (1+ε) • ν := by
      rw [←add_smul]
      unfold lo
      rw [←ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr he1)]
      congr 2; ring
    rw [hh]
    exact hhi
  have hfi : Integrable f (lo • ν) := hf.smul_measure ENNReal.ofReal_ne_top
  have hfd : Integrable f D := (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hDle
  have hnorm : (∫ z, ‖f z‖ ∂D) ≤ 2*ε*∫ z, ‖f z‖ ∂ν := by
    refine (integral_mono_measure hDle (ae_of_all _ fun z => norm_nonneg _) (hf.norm.smul_measure ENNReal.ofReal_ne_top)).trans_eq ?_
    rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  have hlo' : lo.toReal = 1-ε := ENNReal.toReal_ofReal (sub_nonneg.mpr he1)
  rw [←hD,integral_add_measure hfd hfi,integral_smul_measure,hlo']
  have heq : (∫ z, f z ∂D)+(1-ε) • (∫ z, f z ∂ν)-(∫ z, f z ∂ν) =
      (∫ z, f z ∂D)-ε • (∫ z, f z ∂ν) := by module
  rw [heq]
  calc
    _ ≤ ‖∫ z,f z ∂D‖+‖ε • ∫ z,f z ∂ν‖ := norm_sub_le _ _
    _ ≤ 2*ε*∫ z,‖f z‖ ∂ν+ε*∫ z,‖f z‖ ∂ν := by
      rw [norm_smul,Real.norm_of_nonneg he]
      exact add_le_add ((norm_integral_le_integral_norm _).trans hnorm)
        (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) he)
    _ = _ := by ring
end ChaosF.Proofs

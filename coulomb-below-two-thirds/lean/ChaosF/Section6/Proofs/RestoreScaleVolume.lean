module
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory
open CoulombCutoff (Pos)
open scoped ENNReal

/-- A force scales as length to the power -2, while the spatial
volume scales as length cubed. A unit-scale bound proportional
to d/ε therefore becomes proportional to d. -/
theorem restore_scale_translation_mass (ε d C : ℝ) (hε : 0 < ε) (hd : 0 ≤ d)
    (C0 : 0 ≤ C) (G : Pos → ℝ) (hG : Measurable G)
    (hm : (∫⁻ x : Pos, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal (C*(d/ε))) :
    (∫⁻ x : Pos, ENNReal.ofReal (ε^(-(2:ℝ))*G (ε⁻¹ • x))) ≤ ENNReal.ofReal (C*d) := by
  have he : 0 ≤ ε^(-(2:ℝ)) := Real.rpow_nonneg hε.le _
  simp_rw [ENNReal.ofReal_mul he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm' : Measurable (fun x : Pos => ε⁻¹ • x) := (continuous_id.const_smul ε⁻¹).measurable
  rw [←lintegral_map hG.ennreal_ofReal hm',Measure.map_addHaar_smul volume (inv_ne_zero hε.ne')]
  rw [show Module.finrank ℝ Pos = 3 from finrank_euclideanSpace_fin]
  simp only [inv_pow,inv_inv,abs_of_nonneg (pow_nonneg hε.le 3),lintegral_smul_measure,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)).trans_eq ?_
  rw [←ENNReal.ofReal_mul (pow_nonneg hε.le 3),←ENNReal.ofReal_mul he]
  congr 1
  rw [Real.rpow_neg hε.le,Real.rpow_two]
  field_simp [hε.ne'] <;> ring

end ChaosF.S6

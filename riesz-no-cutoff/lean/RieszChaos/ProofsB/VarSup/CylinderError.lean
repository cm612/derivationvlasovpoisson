module

public import RieszChaos.ProofsB.VarSup.CylinderSmooth
public import RieszChaos.ProofsB.VarSup.CylinderRatio

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- The absolute error under the endpoint tilt equals the sum of the two
masses minus twice the overlap under the reference law. -/
theorem varSup_cylinder_error {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) (h : P.Joint) (u v : processTimeInterval T) {d : ℕ}
    (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    letI := P.W.mΩ
    (∫ z, |Real.exp (P.logL v z - P.logL u z) - H (P.field a v z)| ∂P.tilt v) =
      1 + (∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a)) -
        2 * ∫ z, min (Real.exp (-P.logL u z))
          (Real.exp (-P.logL v z) * H (P.field a v z)) ∂P.W.μ := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let L (z : P.W.Ω) := Real.exp (-P.logL u z)
  let D (z : P.W.Ω) := Real.exp (-P.logL v z)
  let G (z : P.W.Ω) := D z * H (P.field a v z)
  let J (z : P.W.Ω) := |Real.exp (P.logL v z - P.logL u z) - H (P.field a v z)|
  have hD (z : P.W.Ω) : 0 ≤ D z := (Real.exp_pos _).le
  have hDm : AEMeasurable (fun z => ENNReal.ofReal (D z)) P.W.μ :=
    (Real.continuous_exp.measurable.comp_aemeasurable (varSup_cylinder_tilt P v).1.neg).ennreal_ofReal
  have hA := integral_withDensity_eq_integral_toReal_smul₀ hDm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) J
  have hchange : (∫ z, J z ∂P.tilt v) = ∫ z, D z * J z ∂P.W.μ := by
    refine hA.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    change (ENNReal.ofReal (D z)).toReal • J z = D z * J z
    rw [ENNReal.toReal_ofReal (hD z), smul_eq_mul]
  have hLi : Integrable L P.W.μ := (varSup_cylinder_tilt P u).2.1
  have hL1 : (∫ z, L z ∂P.W.μ) = 1 := (varSup_cylinder_tilt P u).2.2.1
  have hfield := varSup_cylinder_field_meas P a v
  obtain ⟨hGi, hGint⟩ := varSup_cylinder_integral P v (P.field a v) hfield H
  have hG : (∫ z, G z ∂P.W.μ) = ∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a) := by
    rw [show (∫ z, G z ∂P.W.μ) = ∫ z, H (P.field a v z) ∂P.tilt v from hGint,
      ← integral_map hfield.aemeasurable H.continuous.aestronglyMeasurable,
      varSup_cylinder_smooth P h a v]
  have hpoint (z : P.W.Ω) : D z * J z = L z + G z - 2 * min (L z) (G z) := by
    have hprod : D z * Real.exp (P.logL v z - P.logL u z) = L z := by
      change Real.exp (-P.logL v z) * Real.exp (P.logL v z - P.logL u z) = _
      rw [← Real.exp_add]
      congr 1
      ring
    change D z * |Real.exp (P.logL v z - P.logL u z) - H (P.field a v z)| = _
    rw [← abs_of_nonneg (hD z), ← abs_mul, mul_sub, hprod]
    change |L z - G z| = _
    rcases le_total (L z) (G z) with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
  change (∫ z, J z ∂P.tilt v) = 1 + (∫ x, H x ∂multivariateGaussian 0 (varSupTestGram a)) -
    2 * ∫ z, min (L z) (G z) ∂P.W.μ
  rw [hchange]
  simp_rw [hpoint]
  have hGi' : Integrable G P.W.μ := hGi
  have hmin : Integrable (fun z => min (L z) (G z)) P.W.μ := hLi.inf hGi'
  have hsub := integral_sub (hLi.add hGi') (hmin.const_mul 2)
  simp only [Pi.add_apply] at hsub
  rw [hsub, integral_add hLi hGi', integral_const_mul, hG, hL1]

end RieszChaos.ProofsB

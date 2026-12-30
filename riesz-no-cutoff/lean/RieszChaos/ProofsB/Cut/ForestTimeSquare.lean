module

public import RieszChaos.ProofsB.Cut.ForestExceptional

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal

theorem cut_forest_time_square {μ : Measure ℝ} (hμ : μ univ ≤ 1)
    (f : ℝ → ℝ) (hf : Measurable f) :
    ENNReal.ofReal ((∫ u, |f u| ∂μ)^2) ≤
    (∫⁻ u, ENNReal.ofReal ((f u)^2) ∂μ) + (∫⁻ u, ENNReal.ofReal ((f u)^2) ∂μ) := by
  let F := fun u => ENNReal.ofReal |f u|
  let G := fun u => ENNReal.ofReal ((f u)^2)
  have hF : Measurable F := hf.abs.ennreal_ofReal
  have hG : Measurable G := (hf.pow_const (2:ℕ)).ennreal_ofReal
  have hx : ENNReal.ofReal (∫ u, |f u| ∂μ) ≤ ∫⁻ u, F u ∂μ := by
    have h := eNorm_integral_le_lintegral_eNorm (μ := μ) (fun u => |f u|)
    simp only [Real.eNorm_eq_ofReal_abs,abs_abs] at h
    exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans h
  rw [ENNReal.ofReal_pow (integral_nonneg fun _ => abs_nonneg _),sq]
  refine (mul_le_mul' hx hx).trans ?_
  rw [← lintegral_mul_const _ hF]
  calc
    _ ≤ ∫⁻ u, G u + (∫⁻ v, G v ∂μ) ∂μ := by
      refine lintegral_mono fun u => ?_
      rw [← lintegral_const_mul _ hF]
      refine le_trans (b := ∫⁻ v, G u + G v ∂μ) (lintegral_mono fun v => ?_) ?_
      · unfold F G
        rw [← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (|f u| - |f v|),sq_abs (f u),sq_abs (f v)])
      · rw [lintegral_add_left measurable_const,lintegral_const]
        exact add_le_add (mul_le_of_le_one_right' hμ) le_rfl
    _ ≤ _ := by
      rw [lintegral_add_left hG,lintegral_const]
      exact add_le_add le_rfl (mul_le_of_le_one_right' hμ)

end RieszChaos.ProofsB

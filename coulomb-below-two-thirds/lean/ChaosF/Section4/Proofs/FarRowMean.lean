module
public import ChaosF.Section6.Proofs.CoarseShellBounds
public import ChaosF.Section6.Proofs.CoarseMass

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Uniform first moment of the regularized inverse-square kernel,
using only ball mass and probability. -/
theorem far_row_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ω → ℝ) (hr : Measurable r) (hr0 : ∀ z, 0 ≤ r z)
    (d M : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (hM : 0 ≤ M)
    (hball : ∀ l > 0, μ {z | r z ≤ l} ≤ ENNReal.ofReal (M*l^3)) :
    ∫⁻ z, ENNReal.ofReal ((max d (r z)^2)⁻¹) ∂μ ≤ ENNReal.ofReal (64*M+1) := by
  have hshell := coarse_shell_two μ r hr hr0 univ MeasurableSet.univ d 1 M hd hd1 hM
    (fun l hl _ => by simpa using hball l (hd.trans_le hl))
  let S := {z | r z ≤ 1}
  have hS : MeasurableSet S := measurableSet_le hr measurable_const
  let W := fun z => S.indicator (fun z => ENNReal.ofReal (((d+r z)^2)⁻¹)) z
  have hW : Measurable W := (ENNReal.measurable_ofReal.comp (((measurable_const.add hr).pow_const 2).inv)).indicator hS
  have hpt (z : Ω) : ENNReal.ofReal ((max d (r z)^2)⁻¹) ≤ 4*W z+1 := by
    by_cases hz : z∈S
    · unfold W
      rw [indicator_of_mem hz]
      have hmax : 0 < max d (r z) := hd.trans_le (le_max_left _ _)
      have hsum : 0 < d+r z := by linarith [hr0 z]
      have h2 : d+r z ≤ 2*max d (r z) := by linarith [le_max_left d (r z),le_max_right d (r z)]
      have hle : ((max d (r z))^2)⁻¹ ≤ 4*((d+r z)^2)⁻¹ := by
        rw [inv_eq_one_div,inv_eq_one_div,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 2*max d (r z)+(d+r z) by positivity)]
      exact ((ENNReal.ofReal_le_ofReal hle).trans_eq (by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat])).trans le_self_add
    · have hh : 1 ≤ max d (r z) := (le_of_not_ge hz).trans (le_max_right _ _)
      have hle : ((max d (r z))^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      exact (ENNReal.ofReal_le_one.mpr hle).trans le_add_self
  calc
    _ ≤ ∫⁻ z, 4*W z+1 ∂μ := lintegral_mono hpt
    _ = 4*(∫⁻ z, W z ∂μ)+1 := by
      rw [lintegral_add_right _ measurable_const,lintegral_const_mul _ hW,lintegral_const]
      simp
    _ ≤ 4*ENNReal.ofReal (16*M*1)+1 := by
      gcongr
      simpa only [univ_inter] using hshell
    _ = _ := by
      rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),←ENNReal.ofReal_one,
        ←ENNReal.ofReal_add (by positivity) zero_le_one]
      congr 1
      ring
end ChaosF.Proofs

module
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
namespace ChaosF.S6
open MeasureTheory
open CoulombCutoff (Pos)

/-- The normalized one-sided density gives the physical density by the
inverse affine map and the inverse cube of the length scale. -/
theorem frozen_density_rescale (a : Pos) (r : ℝ) (hr : r ≠ 0)
    (u : Pos → ℝ) (D : Pos → Pos) :
    (∫ x, u x • D (a+r • x)) =
      ∫ y, (|(r^3)⁻¹| * u (r⁻¹ • (y-a))) • D y := by
  let H (z : Pos) := u (r⁻¹ • (z-a)) • D z
  calc
    _ = ∫ x, H (r • x+a) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change u x • D (a+r • x) = u (r⁻¹ • ((r • x+a)-a)) • D (r • x+a)
      rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ hr,one_smul,add_comm a]
    _ = |(r^3)⁻¹| • ∫ x, H (x+a) := by
      have h := MeasureTheory.Measure.integral_comp_smul (volume : Measure Pos) (fun z => H (z+a)) r
      simpa only [finrank_euclideanSpace_fin] using h
    _ = |(r^3)⁻¹| • ∫ y, H y := by rw [integral_add_right_eq_self H a]
    _ = _ := by
      rw [←integral_smul]
      simp only [H,smul_smul]

end ChaosF.S6

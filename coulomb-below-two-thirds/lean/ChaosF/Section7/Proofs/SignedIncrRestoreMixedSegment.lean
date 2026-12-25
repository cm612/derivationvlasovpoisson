module

public import ChaosF.Section7.Proofs.SignedIncrRestoreFineMajorant
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Changing the base point with a fixed shift is paid by the derivative
translation majorant evaluated on the two shift segments. The right side
uses a nonnegative integral and does not require integrability on every
segment passing through the singularity. -/
theorem signed_restore_mixed_segment (D : Pos → Pos) (H : Pos → ℝ)
    (hHm : Measurable H) (hH : ∀ x, 0 ≤ H x)
    (x y q : Pos) (a W : ℝ) (hq : ‖q‖ ≤ a) (hW : 0 ≤ W)
    (hbound : ∀ u ∈ Icc (0:ℝ) 1,
      a*‖fderiv ℝ D (x+u • q)-fderiv ℝ D (y+u • q)‖ ≤
        W*(H (x+u • q)+H (y+u • q)))
    (hx : IntegrableOn (fun u : ℝ => fderiv ℝ D (x+u • q) q) (Icc (0:ℝ) 1))
    (hy : IntegrableOn (fun u : ℝ => fderiv ℝ D (y+u • q) q) (Icc (0:ℝ) 1))
    (hxFTC : D (x+q)-D x = ∫ u in Icc (0:ℝ) 1,fderiv ℝ D (x+u • q) q)
    (hyFTC : D (y+q)-D y = ∫ u in Icc (0:ℝ) 1,fderiv ℝ D (y+u • q) q) :
    ENNReal.ofReal ‖(D (x+q)-D x)-(D (y+q)-D y)‖ ≤
      ENNReal.ofReal W * ∫⁻ u in Icc (0:ℝ) 1,
        (ENNReal.ofReal (H (x+u • q))+ENNReal.ofReal (H (y+u • q))) := by
  let I := Icc (0:ℝ) 1
  let ν : Measure ℝ := volume.restrict I
  let f : ℝ → Pos := fun u => fderiv ℝ D (x+u • q) q-fderiv ℝ D (y+u • q) q
  have hf : Integrable f ν := Integrable.sub hx hy
  have hlim (u : ℝ) (hu : u ∈ I) : ‖f u‖ ≤ W*(H (x+u • q)+H (y+u • q)) := by
    calc
      _ ≤ ‖fderiv ℝ D (x+u • q)-fderiv ℝ D (y+u • q)‖*‖q‖ :=
        (fderiv ℝ D (x+u • q)-fderiv ℝ D (y+u • q)).le_opNorm q
      _ ≤ a*‖fderiv ℝ D (x+u • q)-fderiv ℝ D (y+u • q)‖ := by
        rw [mul_comm a]
        exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
      _ ≤ _ := hbound u hu
  rw [hxFTC,hyFTC,←integral_sub hx hy]
  change ENNReal.ofReal ‖∫ u,f u ∂ν‖ ≤ _
  calc
    _ ≤ ENNReal.ofReal (∫ u,‖f u‖ ∂ν) :=
      ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
    _ = ∫⁻ u,ENNReal.ofReal ‖f u‖ ∂ν :=
      ofReal_integral_eq_lintegral_ofReal hf.norm (ae_of_all _ fun _ => norm_nonneg _)
    _ ≤ ∫⁻ u,ENNReal.ofReal (W*(H (x+u • q)+H (y+u • q))) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact ENNReal.ofReal_le_ofReal (hlim u hu)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul hW,ENNReal.ofReal_add (hH _) (hH _)]
      have hmap (v : Pos) : Measurable (fun u : ℝ => ENNReal.ofReal (H (v+u • q))) :=
        (hHm.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable).ennreal_ofReal
      exact lintegral_const_mul _ ((hmap x).add (hmap y))

end ChaosF.S7

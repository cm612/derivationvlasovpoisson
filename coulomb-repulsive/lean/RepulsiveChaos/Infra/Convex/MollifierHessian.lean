module

public import RepulsiveChaos.Infra.Convex.Mollifier
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Derivatives of the convolution with a fixed compact smooth kernel. -/

@[expose] public section
namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology Convolution

theorem compact_gradient {d : ℕ} {f : Space d → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (gradient f) := by
  unfold gradient
  exact (hf.fderiv ℝ).comp_left (map_zero _)

theorem contDiff_gradient_one {d : ℕ} {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) := by
  unfold gradient
  exact (toDual ℝ (Space d)).symm.toContinuousLinearMap.contDiff.comp (hf.fderiv_right (by norm_num))

private theorem lsmul_precompR {d : ℕ} (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (lsmul ℝ ℝ (E := F)).precompR (Space d) = lsmul ℝ ℝ (E := Space d →L[ℝ] F) := by
  ext r A
  rfl

theorem gradient_convolution_scalar {d : ℕ} {f η : Space d → ℝ}
    (hf : LocallyIntegrable f volume) (hηc : HasCompactSupport η) (hη : ContDiff ℝ 1 η) :
    gradient (f ⋆[lsmul ℝ ℝ, volume] η) = f ⋆[lsmul ℝ ℝ, volume] gradient η := by
  funext x
  have h := (hηc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf hη x).fderiv
  rw [lsmul_precompR] at h
  unfold gradient
  rw [h, convolution_lsmul_swap, convolution_lsmul_swap]
  calc
    _ = ∫ z, (toDual ℝ (Space d)).symm (f (x-z) • fderiv ℝ η z) :=
      ((toDual ℝ (Space d)).symm.toLinearIsometry.integral_comp_comm _).symm
    _ = _ := by simp only [map_smul]

theorem hessian_convolution_scalar {d : ℕ} {f η : Space d → ℝ}
    (hf : LocallyIntegrable f volume) (hηc : HasCompactSupport η) (hη : ContDiff ℝ 2 η)
    (x : Space d) :
    fderiv ℝ (gradient (f ⋆[lsmul ℝ ℝ, volume] η)) x =
      ∫ z, f (x-z) • fderiv ℝ (gradient η) z := by
  rw [gradient_convolution_scalar hf hηc (hη.of_le (by norm_num))]
  have h := ((compact_gradient hηc).hasFDerivAt_convolution_right
    (lsmul ℝ ℝ) hf (contDiff_gradient_one hη) x).fderiv
  rw [lsmul_precompR, convolution_lsmul_swap] at h
  exact h


noncomputable def kernelHessian (d : ℕ) (z : Space d) : Space d →L[ℝ] Space d :=
  fderiv ℝ (gradient (smoothingKernel d)) z

theorem kernelHessian_continuous (d : ℕ) : Continuous (kernelHessian d) :=
  (contDiff_gradient_one (smoothingKernel_smooth d (n := 2))).continuous_fderiv one_ne_zero

theorem kernelHessian_support (d : ℕ) : tsupport (kernelHessian d) ⊆ Metric.closedBall 0 1 := by
  rw [← smoothingKernel_support d]
  unfold kernelHessian gradient
  apply (tsupport_fderiv_subset ℝ).trans
  exact (tsupport_comp_subset (g := (toDual ℝ (Space d)).symm) (map_zero _) _).trans
    (tsupport_fderiv_subset ℝ)

theorem kernelHessian_compact (d : ℕ) : HasCompactSupport (kernelHessian d) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    ((subset_tsupport _).trans (kernelHessian_support d))

noncomputable def kernelHessianMass (d : ℕ) : ℝ :=
  ∫ z, ‖kernelHessian d z‖

theorem kernelHessianMass_nonneg (d : ℕ) : 0 ≤ kernelHessianMass d :=
  integral_nonneg (fun _ => norm_nonneg _)

private theorem kernelHessian_weight_integrable {d : ℕ} {f : Space d → ℝ} (hf : Continuous f) :
    Integrable (fun z => f (-z) • kernelHessian d z) volume := by
  have hc : Continuous (fun z : Space d => f (-z) • kernelHessian d z) :=
    (hf.comp continuous_neg).smul (kernelHessian_continuous d)
  have hs : HasCompactSupport (fun z : Space d => f (-z) • kernelHessian d z) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) 1) ?_
    intro z hz
    apply kernelHessian_support d
    apply subset_tsupport
    intro hK
    apply hz
    change f (-z) • kernelHessian d z = 0
    rw [hK]
    ext w
    simp only [smul_apply, zero_apply, smul_zero]
  exact hc.integrable_of_hasCompactSupport hs

set_option maxHeartbeats 600000 in
theorem fixed_convolution_hessian_bound {d : ℕ} {f g : Space d → ℝ}
    (hf : Continuous f) (hg : Continuous g) {B : ℝ} (_hB : 0 ≤ B)
    (hclose : ∀ z ∈ Metric.closedBall (0 : Space d) 1, ‖f z-g z‖ ≤ B) :
    ‖fderiv ℝ (gradient (f ⋆[lsmul ℝ ℝ, volume] smoothingKernel d)) 0 -
      fderiv ℝ (gradient (g ⋆[lsmul ℝ ℝ, volume] smoothingKernel d)) 0‖ ≤
      B * kernelHessianMass d := by
  have hs := smoothingKernel_smooth d (n := 2)
  rw [hessian_convolution_scalar hf.locallyIntegrable (smoothingKernel_compact d) hs,
    hessian_convolution_scalar hg.locallyIntegrable (smoothingKernel_compact d) hs]
  simp only [zero_sub]
  let K := kernelHessian d
  change ‖(∫ z, f (-z) • K z) - (∫ z, g (-z) • K z)‖ ≤ _
  unfold kernelHessianMass
  have hin := integral_sub (kernelHessian_weight_integrable hf) (kernelHessian_weight_integrable hg)
  change (∫ z, f (-z) • K z - g (-z) • K z) = _ at hin
  rw [← hin]
  have hc : (∫ z, B * ‖K z‖) = B * ∫ z, ‖K z‖ := integral_const_mul _ _
  rw [← hc]
  apply norm_integral_le_of_norm_le
  · exact ((kernelHessian_continuous d).norm.integrable_of_hasCompactSupport
      (kernelHessian_compact d).norm).const_mul _
  filter_upwards with z
  rw [show f (-z) • K z - g (-z) • K z = (f (-z)-g (-z)) • K z from (sub_smul _ _ _).symm,
    norm_smul]
  by_cases hz : z ∈ Metric.closedBall (0 : Space d) 1
  · exact mul_le_mul_of_nonneg_right (hclose (-z) (by simpa [Metric.mem_closedBall, dist_zero_right]
      using hz)) (norm_nonneg _)
  · have hK : K z = 0 := Function.notMem_support.mp (fun hs => hz (kernelHessian_support d (subset_tsupport _ hs)))
    simp [hK]


theorem mollify_translate_rescale {d : ℕ} (t : ℝ) (φ : Space d → ℝ) (x : Space d) :
    (fun u : Space d => mollify t φ (x+t • u)) =
      (fun z : Space d => φ (x+t • z)) ⋆[lsmul ℝ ℝ, volume] smoothingKernel d := by
  funext u
  rw [convolution_lsmul_swap]
  simp only [mollify, smul_eq_mul, smul_sub, add_sub_assoc]

theorem gradient_translate_rescale {d : ℕ} (t : ℝ) (φ : Space d → ℝ) (x : Space d) :
    gradient (fun u : Space d => φ (x+t • u)) =
      fun u => t • gradient φ (x+t • u) := by
  funext u
  unfold gradient
  rw [show fderiv ℝ (fun v : Space d => φ (x+t • v)) u =
    t • fderiv ℝ (fun z : Space d => φ (x+z)) (t • u) from
    fderiv_comp_smul (f := fun z : Space d => φ (x+z)) (x := u) t,
    fderiv_comp_add_left, map_smul]

theorem hessian_translate_rescale {d : ℕ} (t : ℝ) (φ : Space d → ℝ) (x : Space d) :
    fderiv ℝ (gradient (fun u : Space d => φ (x+t • u))) 0 =
      (t^2) • fderiv ℝ (gradient φ) x := by
  rw [gradient_translate_rescale, show (fun u : Space d => t • gradient φ (x+t • u)) =
    t • ((fun z : Space d => gradient φ (x+z)) ∘ (fun u : Space d => t • u)) from rfl,
    fderiv_const_smul_field]
  change t • fderiv ℝ (fun u : Space d => gradient φ (x+t • u)) 0 = _
  rw [show fderiv ℝ (fun u : Space d => gradient φ (x+t • u)) 0 =
    t • fderiv ℝ (fun z : Space d => gradient φ (x+z)) (t • 0) from
    fderiv_comp_smul (f := fun z : Space d => gradient φ (x+z)) (x := 0) t,
    fderiv_comp_add_left, smul_zero, add_zero, smul_smul, pow_two]

end RepulsiveChaos.ConvexProof

module

public import RieszChaos.Main.ProcessData
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace RieszChaos.ProofsB

open Filter Set
open scoped Topology

/-- At every process time, the spatial test is continuously differentiable. -/
theorem varSup_test_cd {α T : ℝ} {f : ℝ → Phase → ℝ} (_hf : BaseProfile α T f)
    (φ : ProcessTest f T) {u : ℝ} (hu : u ∈ processTimeInterval T) :
    ContDiff ℝ 1 (φ.toFun u) := by
  rw [← contDiffOn_univ]
  exact φ.contDiff.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => ⟨hu, mem_univ x⟩)

/-- Uniform control of the spatial derivative of the time derivative makes
the spatial derivatives of the tests Lipschitz in time. -/
theorem varSup_test_lip {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (φ : ProcessTest f T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ processTimeInterval T, ∀ v ∈ processTimeInterval T, ∀ x,
      ‖fderiv ℝ (φ.toFun u) x - fderiv ℝ (φ.toFun v) x‖ ≤ L * dist u v := by
  obtain ⟨L, hL, hbound⟩ := φ.bound_time_deriv_spatial
  let I := processTimeInterval T
  have htime (x : Phase) (w : ℝ) (hw : w ∈ I) :
      HasDerivWithinAt (fun t => φ.toFun t x) (timeDerivOn T φ.toFun w x) I w := by
    have hc := φ.contDiff.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun t ht => (⟨ht, mem_univ x⟩ : (t, x) ∈ I ×ˢ (univ : Set Phase)))
    exact (hc.differentiableOn one_ne_zero w hw).hasDerivWithinAt
  refine ⟨L, hL, fun u hu v hv x => ?_⟩
  rw [← fderiv_fun_sub ((varSup_test_cd hf φ hu).differentiable one_ne_zero x)
    ((varSup_test_cd hf φ hv).differentiable one_ne_zero x)]
  refine norm_fderiv_le_of_lip' ℝ (mul_nonneg hL dist_nonneg) (Eventually.of_forall fun y => ?_)
  let F (t : ℝ) := φ.toFun t y - φ.toFun t x
  have hF (w : ℝ) (hw : w ∈ I) :
      HasDerivWithinAt F (timeDerivOn T φ.toFun w y - timeDerivOn T φ.toFun w x) I w :=
    (htime y w hw).sub (htime x w hw)
  have hFd (w : ℝ) (hw : w ∈ I) :
      ‖timeDerivOn T φ.toFun w y - timeDerivOn T φ.toFun w x‖ ≤ L * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (φ.contDiff_time_deriv w hw).differentiable one_ne_zero z)
      (fun z _ => hbound w hw z) convex_univ (mem_univ x) (mem_univ y)
  have hdiff := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hF hFd hv hu
  change ‖(φ.toFun u y - φ.toFun v y) - (φ.toFun u x - φ.toFun v x)‖ ≤ _
  rw [dist_eq_norm, show (φ.toFun u y - φ.toFun v y) - (φ.toFun u x - φ.toFun v x) =
    F u - F v by unfold F; ring]
  exact hdiff.trans_eq (by ring)

end RieszChaos.ProofsB

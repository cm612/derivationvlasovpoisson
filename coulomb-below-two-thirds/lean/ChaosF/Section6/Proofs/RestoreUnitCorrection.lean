module
public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory
open scoped ENNReal

noncomputable def restoreAnnularField (x : Pos) : Pos :=
  ‖x‖^(-sigmaStar) • x - ‖x‖^(-(3:ℝ)) • x

theorem restore_annular_field_constants :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      (∀ x, ‖x‖ ∈ Icc (1/2:ℝ) (5/4) → ‖restoreAnnularField x‖ ≤ K) ∧
      (∀ (d : ℝ) (x y : Pos), d < 1/4 → ‖x‖ ∈ Icc (1/2:ℝ) (5/4) →
        ‖x-y‖ ≤ d → ‖restoreAnnularField x-restoreAnnularField y‖ ≤ L*d) := by
  let S := closedBall (0:Pos) 2 ∩ {x : Pos | (1/4:ℝ) ≤ ‖x‖}
  have hS : IsCompact S := (isCompact_closedBall (0:Pos) 2).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hcont (x : Pos) (hx : x ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) restoreAnnularField x := by
    have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Pos => ‖y‖) x := contDiffAt_norm ℝ hx
    have hr := norm_ne_zero_iff.mpr hx
    unfold restoreAnnularField
    exact ((hn.rpow_const_of_ne hr).smul contDiffAt_id).sub
      ((hn.rpow_const_of_ne hr).smul contDiffAt_id)
  have hne (x : Pos) (hx : x ∈ S) : x ≠ 0 := by
    have hr : (1/4:ℝ) ≤ ‖x‖ := hx.2
    exact norm_pos_iff.mp (by linarith)
  obtain ⟨K,hK⟩ := hS.exists_bound_of_continuousOn
    (show ContinuousOn restoreAnnularField S from
      fun x hx => (hcont x (hne x hx)).continuousAt.continuousWithinAt)
  obtain ⟨L,hL⟩ := hS.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ restoreAnnularField) S from
      fun x hx => ((hcont x (hne x hx)).continuousAt_fderiv (by simp)).continuousWithinAt)
  refine ⟨max 0 K,max 0 L,le_max_left _ _,le_max_left _ _,?_,?_⟩
  · intro x hx
    exact (hK x ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using (hx.2.trans (by norm_num : (5/4:ℝ) ≤ 2)),
      (by norm_num : (1/4:ℝ) ≤ 1/2).trans hx.1⟩).trans (le_max_right _ _)
  · intro d x y hd hx hxy
    let U := closedBall x (1/4)
    have hsub : U ⊆ S := by
      intro z hz
      have hz' : ‖z-x‖ ≤ 1/4 := by simpa [U,Metric.mem_closedBall,dist_eq_norm] using hz
      have ha := (norm_add_le (z-x) x)
      rw [sub_add_cancel] at ha
      have hb := norm_sub_norm_le x z
      rw [norm_sub_rev] at hb
      exact ⟨by rw [Metric.mem_closedBall,dist_zero_right]; linarith [hx.2],
        show (1/4:ℝ) ≤ ‖z‖ by linarith [hx.1]⟩
    have hxU : x ∈ U := by simp [U,show (0:ℝ) ≤ 1/4 by norm_num]
    have hyU : y ∈ U := by
      rw [show U = closedBall x (1/4) from rfl,Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]
      exact hxy.trans hd.le
    have hh := (convex_closedBall x (1/4)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hcont z (hne z (hsub hz))).differentiableAt (by simp))
      (fun z hz => (hL z (hsub hz)).trans (le_max_right 0 L)) hxU hyU
    rw [norm_sub_rev (restoreAnnularField y),norm_sub_rev y] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hxy (le_max_left _ _))

end ChaosF.S6

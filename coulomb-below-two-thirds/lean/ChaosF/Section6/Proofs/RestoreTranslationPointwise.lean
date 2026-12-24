module
public import ChaosF.Section6.Proofs.RestoreFarTranslation

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory Metric

noncomputable def restoreTranslationKernel (D : Pos → Pos) (C ε ρ d : ℝ) (x : Pos) : ℝ :=
  (closedBall (0:Pos) (3*d)).indicator (fun y => ‖D y‖) x +
  (closedBall (0:Pos) (2*ρ)).indicator
    (fun y => 8*C*d*((max ε ‖y‖)^3)⁻¹*(1+2*ε/‖y‖)) x

theorem restore_translation_nonneg (D : Pos → Pos) (C ε ρ d : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) (hd : 0 ≤ d) (x : Pos) :
    0 ≤ restoreTranslationKernel D C ε ρ d x := by
  classical
  unfold restoreTranslationKernel
  apply add_nonneg
  · rw [Set.indicator_apply]; split_ifs <;> positivity
  · rw [Set.indicator_apply]; split_ifs <;> positivity

theorem restore_translation_measurable {D : Pos → Pos} (hD : Measurable D) (C ε ρ d : ℝ) :
    Measurable (restoreTranslationKernel D C ε ρ d) := by
  unfold restoreTranslationKernel
  refine (hD.norm.indicator measurableSet_closedBall).add ((?_ : Measurable fun y : Pos =>
    8*C*d*((max ε ‖y‖)^3)⁻¹*(1+2*ε/‖y‖)).indicator measurableSet_closedBall)
  fun_prop

theorem restore_translation_pointwise (D : Pos → Pos) (C ε ρ d : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) (hd : 0 ≤ d)
    (hD : ∀ x : Pos, x ≠ 0 → DifferentiableAt ℝ D x ∧
      ‖fderiv ℝ D x‖ ≤ C*((max ε ‖x‖)^3)⁻¹*(1+ε/‖x‖))
    (hzero : ∀ x : Pos, ρ ≤ ‖x‖ → D x = 0)
    (x y : Pos) (hxy : ‖x-y‖ ≤ d) :
    ‖D x-D y‖ ≤ restoreTranslationKernel D C ε ρ d x + restoreTranslationKernel D C ε ρ d y := by
  classical
  let U := closedBall (0:Pos) (3*d)
  let V := closedBall (0:Pos) (2*ρ)
  let f (x : Pos) := U.indicator (fun z => ‖D z‖) x
  let g (x : Pos) := V.indicator (fun z => 8*C*d*((max ε ‖z‖)^3)⁻¹*(1+2*ε/‖z‖)) x
  have hf (z : Pos) : 0 ≤ f z := by unfold f; rw [indicator_apply]; split_ifs <;> positivity
  have hg (z : Pos) : 0 ≤ g z := by unfold g; rw [indicator_apply]; split_ifs <;> positivity
  change ‖D x-D y‖ ≤ (f x+g x)+(f y+g y)
  by_cases hx : ‖x‖ ≤ 2*d
  · have hdx : x ∈ U := by
      rw [show U = closedBall (0:Pos) (3*d) from rfl,Metric.mem_closedBall,dist_zero_right]
      linarith
    have hdy : y ∈ U := by
      have h := norm_sub_norm_le y x
      rw [norm_sub_rev] at h
      rw [show U = closedBall (0:Pos) (3*d) from rfl,Metric.mem_closedBall,dist_zero_right]
      linarith
    have he : ‖D x‖+‖D y‖ = f x+f y := by simp only [f,indicator_of_mem hdx,indicator_of_mem hdy]
    exact (norm_sub_le _ _).trans (he.le.trans (by linarith [hg x,hg y]))
  by_cases hfar : x ∈ V
  · have h := restore_far_translation D C ε d hC hε hd hD x y (lt_of_not_ge hx) hxy
    have hle : ‖D x-D y‖ ≤ g x := by simpa only [g,indicator_of_mem hfar] using h
    exact hle.trans (by linarith [hf x,hf y,hg y])
  · have hr : 2*ρ < ‖x‖ := by
      simpa [V,Metric.mem_closedBall,dist_zero_right,not_le] using hfar
    have hy : ρ ≤ ‖y‖ := by
      have hh := norm_sub_norm_le x y
      linarith
    have hρx : ρ ≤ ‖x‖ := by linarith [norm_nonneg x]
    rw [hzero x hρx,hzero y hy,sub_self,norm_zero]
    linarith [hf x,hf y,hg x,hg y]

end ChaosF.S6

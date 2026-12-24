module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Part F, Section 3: the smooth test function of the encounter count (prefix `ec_`)

Generic facts on a smooth bump `ψ` on a finite dimensional inner product space: values in `[0,1]`, `ψ = 1` on the ball of radius `5`,
support in the ball of radius `10`, and bounded first derivative with Lipschitz first derivative (for compactly supported `C^∞` functions). -/

@[expose] public section

namespace ChaosF.Proofs

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth bump with `ψ = 1` on the ball of radius `5`, support in the ball of radius `10`, values in `[0,1]`. -/
noncomputable def ec_bump (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ContDiffBump (0 : E) :=
  ⟨5, 10, by norm_num, by norm_num⟩

lemma ec_bump_props (ψ : ContDiffBump (0 : E)) :
    ContDiff ℝ 2 ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x, ‖x‖ ≤ ψ.rIn → ψ x = 1) ∧
      (∀ x, ψ.rOut ≤ ‖x‖ → ψ x = 0) ∧ HasCompactSupport ψ := by
  refine ⟨ψ.contDiff (n := 2), fun x => ⟨ψ.nonneg, ψ.le_one⟩, fun x hx => ?_, fun x hx => ?_, ψ.hasCompactSupport⟩
  · exact ψ.one_of_mem_closedBall (x := x) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)
  · exact ψ.zero_of_le_dist (x := x) (by rw [dist_zero_right]; exact hx)

set_option maxHeartbeats 400000 in
/-- Bounded first derivative and Lipschitz first derivative of a smooth compactly supported function. -/
lemma ec_smooth_bounds {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∃ L L2 : ℝ, 0 ≤ L ∧ (∀ x, ‖fderiv ℝ ψ x‖ ≤ L) ∧ 0 ≤ L2 ∧ ∀ x y, ‖fderiv ℝ ψ x - fderiv ℝ ψ y‖ ≤ L2 * ‖x - y‖ := by
  have hψ1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (m := 1) (by norm_num)
  have hc1 : HasCompactSupport (fderiv ℝ ψ) := HasCompactSupport.fderiv (𝕜 := ℝ) hc
  have hc2 : HasCompactSupport (fderiv ℝ (fderiv ℝ ψ)) := HasCompactSupport.fderiv (𝕜 := ℝ) hc1
  have h1 : Continuous (fderiv ℝ ψ) := ContDiff.continuous_fderiv hψ (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) := ContDiff.continuous_fderiv hψ1 (by norm_num)
  obtain ⟨L, hL⟩ := Continuous.bounded_above_of_compact_support
    (Continuous.norm (f := fun x => fderiv ℝ ψ x) h1) (HasCompactSupport.norm (f := fun x => fderiv ℝ ψ x) hc1)
  obtain ⟨L2, hL2⟩ := Continuous.bounded_above_of_compact_support
    (Continuous.norm (f := fun x => fderiv ℝ (fderiv ℝ ψ) x) h2)
    (HasCompactSupport.norm (f := fun x => fderiv ℝ (fderiv ℝ ψ) x) hc2)
  have hdiff : Differentiable ℝ (fderiv ℝ ψ) := ContDiff.differentiable hψ1 (by norm_num)
  have hd : ∀ z ∈ (univ : Set E), DifferentiableAt ℝ (fderiv ℝ ψ) z := fun z _ => hdiff z
  have hb : ∀ z ∈ (univ : Set E), ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ max L2 0 := fun z _ => by
    have := hL2 z
    rw [norm_norm] at this
    exact this.trans (le_max_left _ _)
  refine ⟨max L 0, max L2 0, le_max_right _ _, fun x => ?_, le_max_right _ _, fun x y => ?_⟩
  · have := hL x
    rw [norm_norm] at this
    exact this.trans (le_max_left _ _)
  · have := Convex.norm_image_sub_le_of_norm_fderiv_le hd hb convex_univ (mem_univ x) (mem_univ y)
    rw [norm_sub_rev (fderiv ℝ ψ x), norm_sub_rev x y]
    exact this

end ChaosF.Proofs

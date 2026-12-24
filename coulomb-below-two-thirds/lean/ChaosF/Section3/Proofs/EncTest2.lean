module

public import ChaosF.Section3.Proofs.EncTest
public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Part F, Section 3: the test function on phase space (prefix `ec_`)

The product bump `ec_theta z = ψ z.1 * ψ z.2` on `Phase`, its smoothness, range, plateau and support,
and the bounds of its first derivative (for a general finite dimensional normed space). -/

@[expose] public section

namespace ChaosF.Proofs

open Set Filter Topology

set_option maxHeartbeats 400000 in
/-- Bounded first derivative and Lipschitz first derivative of a smooth compactly supported function,
on any normed space (the proof uses only convexity). -/
lemma ec_smooth_bounds_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : E → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∃ L L2 : ℝ, 0 ≤ L ∧ (∀ x, ‖fderiv ℝ ψ x‖ ≤ L) ∧ 0 ≤ L2 ∧
      ∀ x y, ‖fderiv ℝ ψ x - fderiv ℝ ψ y‖ ≤ L2 * ‖x - y‖ := by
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

/-- The product bump on phase space: `ψ z.1 * ψ z.2` with the one-dimensional-type bump `ec_bump`. -/
noncomputable def ec_theta (z : Phase) : ℝ := ec_bump Pos z.1 * ec_bump Pos z.2

lemma ec_theta_contDiff : ContDiff ℝ 2 ec_theta := by
  have h := (ec_bump_props (ec_bump Pos)).1
  have h1 : ContDiff ℝ 2 (fun z : Phase => ec_bump Pos z.1) := h.comp contDiff_fst
  have h2 : ContDiff ℝ 2 (fun z : Phase => ec_bump Pos z.2) := h.comp contDiff_snd
  exact h1.mul h2

lemma ec_theta_range (z : Phase) : 0 ≤ ec_theta z ∧ ec_theta z ≤ 1 := by
  obtain ⟨-, hr, -⟩ := ec_bump_props (ec_bump Pos)
  have a := hr z.1
  have b := hr z.2
  unfold ec_theta
  exact ⟨mul_nonneg a.1 b.1, by nlinarith [a.1, a.2, b.1, b.2]⟩

lemma ec_theta_one {z : Phase} (hz : ‖z‖ ≤ 5) : ec_theta z = 1 := by
  obtain ⟨-, -, hone, -, -⟩ := ec_bump_props (ec_bump Pos)
  have h1 : ‖z.1‖ ≤ 5 := (norm_fst_le z).trans hz
  have h2 : ‖z.2‖ ≤ 5 := (norm_snd_le z).trans hz
  unfold ec_theta
  rw [hone z.1 (by simpa [ec_bump] using h1), hone z.2 (by simpa [ec_bump] using h2)]
  norm_num

lemma ec_theta_zero {z : Phase} (hz : 10 ≤ ‖z‖) : ec_theta z = 0 := by
  obtain ⟨-, -, -, hzero, -⟩ := ec_bump_props (ec_bump Pos)
  unfold ec_theta
  rw [Prod.norm_def, le_max_iff] at hz
  rcases hz with h | h
  · have h' : (ec_bump Pos).rOut ≤ ‖z.1‖ := by simpa [ec_bump] using h
    rw [hzero z.1 h', zero_mul]
  · have h' : (ec_bump Pos).rOut ≤ ‖z.2‖ := by simpa [ec_bump] using h
    rw [hzero z.2 h', mul_zero]

end ChaosF.Proofs

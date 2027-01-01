module

public import VPFPChaos.Tracking.Interface.A3
public import VPFPChaos.Tracking.Interface.A2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A3 support: an explicit radial mollifier

We build a smooth radial probability density supported in the closed ball of radius
`1/2`, proving `trkA2_Mollifier φ` so that block A2 can be instantiated without
carrying a mollifier as an extra parameter of `trkA3All`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology

open VPFPChaos.Tracking.Interface

/-- The unnormalised smooth radial bump supported in the ball of radius `1/2`. -/
noncomputable def trkA3_bump (x : Pos) : ℝ :=
  Real.smoothTransition ((1 / 4 - ‖x‖ ^ 2) / (1 / 8))

/-- The bump is nonnegative. -/
lemma trkA3_bump_nonneg (x : Pos) : 0 ≤ trkA3_bump x :=
  Real.smoothTransition.nonneg _

/-- The bump is smooth. -/
lemma trkA3_bump_contDiff : ContDiff ℝ (⊤ : ℕ∞) trkA3_bump := by
  unfold trkA3_bump
  refine Real.smoothTransition.contDiff.comp ?_
  exact (contDiff_const.sub (contDiff_norm_sq (𝕜 := ℝ) (E := Pos) (n := (⊤ : ℕ∞)))).div_const _

/-- The bump vanishes outside the half-ball. -/
lemma trkA3_bump_eq_zero_of_half_le {x : Pos} (hx : (1 : ℝ) / 2 ≤ ‖x‖) :
    trkA3_bump x = 0 := by
  unfold trkA3_bump
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : (1 / 4 : ℝ) ≤ ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

/-- The support of the bump lies in the half-ball. -/
lemma trkA3_bump_support {x : Pos} (hx : trkA3_bump x ≠ 0) : ‖x‖ ≤ 1 / 2 := by
  by_contra h
  exact hx (trkA3_bump_eq_zero_of_half_le (le_of_not_ge h))

/-- The bump has compact support. -/
lemma trkA3_bump_hasCompactSupport : HasCompactSupport trkA3_bump := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Pos) (1 / 2)) ?_
  intro x hx
  have hle := trkA3_bump_support hx
  simpa [mem_closedBall, dist_zero_right] using hle

/-- The bump is integrable. -/
lemma trkA3_bump_integrable : Integrable trkA3_bump (volume : Measure Pos) :=
  trkA3_bump_contDiff.continuous.integrable_of_hasCompactSupport
    trkA3_bump_hasCompactSupport

/-- The integral of the bump is positive. -/
lemma trkA3_bump_integral_pos : 0 < ∫ x, trkA3_bump x := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Pos))
    trkA3_bump_contDiff.continuous trkA3_bump_integrable trkA3_bump_nonneg ?_
  unfold trkA3_bump
  have h : (1 / 4 - ‖(0 : Pos)‖ ^ 2) / (1 / 8) = 2 := by
    norm_num
  rw [h, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

/-- The explicit radial mollifier `φ(x) = c φ_0(x)`, with `c` the inverse mass. -/
noncomputable def trkA3_mollifier (x : Pos) : ℝ :=
  (∫ y, trkA3_bump y)⁻¹ * trkA3_bump x

/-- The normalised bump integrates to one. -/
lemma trkA3_mollifier_integral : ∫ x, trkA3_mollifier x = 1 := by
  unfold trkA3_mollifier
  rw [integral_const_mul]
  have hI : (∫ y, trkA3_bump y) ≠ 0 := ne_of_gt trkA3_bump_integral_pos
  field_simp [hI]

/-- The explicit radial mollifier is a valid `trkA2_Mollifier`. -/
theorem trkA3_mollifier_spec : trkA2_Mollifier trkA3_mollifier := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold trkA3_mollifier trkA3_bump
    exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _))
  · intro x
    unfold trkA3_mollifier
    exact mul_nonneg (inv_nonneg.mpr trkA3_bump_integral_pos.le) (trkA3_bump_nonneg x)
  · refine ⟨fun r : ℝ => (∫ y, trkA3_bump y)⁻¹ *
        Real.smoothTransition ((1 / 4 - r ^ 2) / (1 / 8)), fun x => ?_⟩
    unfold trkA3_mollifier trkA3_bump
    rfl
  · intro x hx
    unfold trkA3_mollifier at hx
    have hbinv : (∫ y, trkA3_bump y)⁻¹ ≠ 0 :=
      inv_ne_zero (ne_of_gt trkA3_bump_integral_pos)
    have hb : trkA3_bump x ≠ 0 := by
      intro h
      exact hx (by simp [h])
    exact trkA3_bump_support hb
  · exact trkA3_mollifier_integral

/-- There exists a mollifier satisfying `trkA2_Mollifier`. -/
theorem trkA3_exists_mollifier : ∃ φ : Pos → ℝ, trkA2_Mollifier φ :=
  ⟨trkA3_mollifier, trkA3_mollifier_spec⟩

end VPFPChaos.Tracking.A3

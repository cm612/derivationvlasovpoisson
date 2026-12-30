module

public import RieszChaos.ProofsB.Mid.MidEnlargedImpulse

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval
set_option backward.isDefEq.respectTransparency false

/-- Symmetry of the absolute residence impulse: either fixed-mark
row can be used on the jointly shifted phase pair. -/
theorem mid_ball_impulse_symm (α : ℝ) (Φ : ℝ→ℝ→Phase→Phase)
    (s L a : ℝ) (p z : Phase) :
    midBallImpulse α Φ s L a p z=midBallImpulse α Φ s L a z p := by
  unfold midBallImpulse
  apply intervalIntegral.integral_congr
  intro u _
  have he : ‖relPos Φ (s+u) s z p‖=‖relPos Φ (s+u) s p z‖ := by
    unfold relPos
    exact norm_sub_rev _ _
  simp [Set.indicator,he]

/-- Symmetry and nonnegativity of the entire enlarged dyadic majorant. -/
theorem mid_enlarged_impulse_symm_nonneg (α : ℝ) (Φ : ℝ→ℝ→Phase→Phase)
    (s L B c : ℝ) (hL : 0≤L) (hB : 0<B) (p z : Phase) :
    midEnlargedImpulse α Φ s L B c p z=midEnlargedImpulse α Φ s L B c z p ∧
    0 ≤ midEnlargedImpulse α Φ s L B c p z := by
  constructor
  · unfold midEnlargedImpulse
    congr 1
    exact Finset.sum_congr rfl (fun j _=>mid_ball_impulse_symm α Φ s L (2*shellA B j) p z)
  · unfold midEnlargedImpulse
    refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _=>?_))
    unfold midBallImpulse
    rw [intervalIntegral.integral_of_le hL]
    apply integral_nonneg
    intro u
    exact indicator_nonneg (fun _ _=>Real.rpow_nonneg (by positivity [shellA_pos hB j]) _) _

end RieszChaos.ProofsB

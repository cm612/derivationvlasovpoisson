module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.S7
open Set Metric
open scoped NNReal

/-- Small distortion on the radius-three ball gives a common
radius-two inverse domain after a small change of the center. -/
theorem signed_incr_map_covers_inner_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Nontrivial X] (f : X → X) (c : X)
    (hf : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ X) (ball (0:X) 3) (1/4:ℝ≥0))
    (hc : dist (f 0) c ≤ 1/8) :
    ball c 2 ⊆ f '' ball (0:X) 3 := by
  let e : X ≃L[ℝ] X := ContinuousLinearEquiv.refl ℝ X
  have hsub : closedBall (0:X) (23/8) ⊆ ball 0 3 := by
    intro x hx
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by norm_num))
  have hs := hf.surjOn_closedBall_of_nonlinearRightInverse e.toNonlinearRightInverse
    (by norm_num : (0:ℝ) ≤ 23/8) hsub
  have hN : ((e.toNonlinearRightInverse.nnNorm : ℝ)⁻¹) = 1 := by
    simp [e,ContinuousLinearEquiv.toNonlinearRightInverse,ContinuousLinearMap.norm_id]
  intro y hy
  have hy' : dist y (f 0) ≤ ((e.toNonlinearRightInverse.nnNorm : ℝ)⁻¹ - (1/4:ℝ≥0))*(23/8) := by
    have h0 := dist_triangle y c (f 0)
    have h1 := mem_ball.mp hy
    rw [dist_comm (f 0) c] at hc
    rw [hN]
    norm_num
    linarith
  obtain ⟨x,hx,hxy⟩ := hs (mem_closedBall.mpr hy')
  exact ⟨x,hsub hx,hxy⟩

/-- The image of the initial support lies strictly inside the common
inverse domain, leaving a collar on which the density is zero. -/
theorem signed_incr_map_small_support {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → X) (c : X)
    (hf : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ X) (ball (0:X) 3) (1/4:ℝ≥0))
    (hc : dist (f 0) c ≤ 1/8) :
    f '' closedBall (0:X) 1 ⊆ ball c (3/2) := by
  rintro y ⟨x,hx,rfl⟩
  have hx' : ‖x‖ ≤ 1 := by simpa [mem_closedBall,dist_zero_right] using hx
  have hxb : x ∈ ball (0:X) 3 := by
    rw [mem_ball,dist_zero_right]
    linarith
  have h := hf x hxb 0 (mem_ball_self (by norm_num))
  simp only [ContinuousLinearMap.id_apply,sub_zero,NNReal.coe_div,NNReal.coe_one,NNReal.coe_natCast] at h
  have h4 : ((4 : ℝ≥0) : ℝ) = 4 := by norm_num
  rw [h4] at h
  have h1 := norm_add_le (f x-f 0-x) x
  rw [sub_add_cancel] at h1
  have h2 := dist_triangle (f x) (f 0) c
  change dist (f x) c < 3/2
  simp only [dist_eq_norm] at h2 ⊢
  linarith [show ‖f 0-c‖ ≤ 1/8 by simpa only [dist_eq_norm] using hc]

end ChaosF.S7

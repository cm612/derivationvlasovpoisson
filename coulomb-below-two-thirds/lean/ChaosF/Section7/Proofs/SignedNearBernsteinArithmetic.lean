module
public import ChaosF.Section7.Proofs.SignedTubeEnvelope

@[expose] public section
namespace ChaosF.S7

/-- The two Bernstein errors after scaling the near envelope by the
quadratic clipping Lipschitz constant. The three dimensionless
smallness checks also cover the linear case when `Γ ≥ 1`. -/
theorem signed_near_bernstein_arithmetic
    (W B q h y A Γ t : ℝ) (hW : 0 < W) (hB : 0 ≤ B) (hq : 0 ≤ q)
    (hh : 0 ≤ h) (hy : 0 ≤ y) (hA : 0 ≤ A) (hΓ : 1 ≤ Γ) (ht : 0 ≤ t)
    (hAq : A^2=q*h)
    (h₁ : t*Γ*A*y ≤ 1) (h₂ : t*Γ^2*h*y^2 ≤ 1) (h₃ : t*Γ^2*B ≤ W) :
    let D := W*q*h*y+B*(Γ*A)
    let V := q*h*W*(W*h*y^2+B)
    t*D ≤ 2*W*A ∧ Real.sqrt (t*V) ≤ Real.sqrt 2*W*A ∧
      (Γ*A)*(t*D) ≤ 2*W*A^2 ∧ (Γ*A)*Real.sqrt (t*V) ≤ Real.sqrt 2*W*A^2 := by
  let D := W*q*h*y+B*(Γ*A)
  let V := q*h*W*(W*h*y^2+B)
  have hΓ0 : 0 ≤ Γ := by linarith
  have hΓ2 : Γ ≤ Γ^2 := by nlinarith [mul_nonneg hΓ0 (sub_nonneg.mpr hΓ)]
  have hL : Γ*(t*D) ≤ 2*W*A := by
    unfold D
    rw [show Γ*(t*(W*q*h*y+B*(Γ*A))) =
        W*A*(t*Γ*A*y)+A*(t*Γ^2*B) by linear_combination (- W*y*Γ*t)*hAq]
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show (0:ℝ)≤W*A by positivity),
      mul_le_mul_of_nonneg_left h₃ hA]
  have hT : 0 ≤ t*D := by unfold D; positivity
  have hS : Γ^2*(t*V) ≤ 2*W^2*A^2 := by
    unfold V
    rw [show Γ^2*(t*(q*h*W*(W*h*y^2+B))) =
        W^2*A^2*(t*Γ^2*h*y^2)+W*A^2*(t*Γ^2*B) by linear_combination (-Γ^2*t*W*(W*h*y^2+B))*hAq]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (mul_le_mul_of_nonneg_left h₃ (by positivity))).trans_eq (by ring)
  have hSqrt : Γ*Real.sqrt (t*V) ≤ Real.sqrt 2*W*A := by
    have h := Real.sqrt_le_sqrt hS
    have hE : Real.sqrt (Γ^2*(t*V)) = Γ*Real.sqrt (t*V) := by
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hΓ0]
    have hE' : Real.sqrt (2*W^2*A^2) = Real.sqrt 2*W*A := by
      rw [show 2*W^2*A^2 = 2*(W*A)^2 by ring,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by positivity),mul_assoc]
    rwa [hE,hE'] at h
  change t*D ≤ _ ∧ Real.sqrt (t*V) ≤ _ ∧ (Γ*A)*(t*D) ≤ _ ∧ (Γ*A)*Real.sqrt (t*V) ≤ _
  refine ⟨(by nlinarith [mul_le_mul_of_nonneg_right hΓ hT, hL]),
    (by nlinarith [mul_le_mul_of_nonneg_right hΓ (Real.sqrt_nonneg (t*V)),hSqrt]),?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hL hA]
  · nlinarith [mul_le_mul_of_nonneg_right hSqrt hA]

end ChaosF.S7

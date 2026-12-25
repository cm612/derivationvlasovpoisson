module

public import ChaosF.Section7.Proofs.SignedHuberConvex

@[expose] public section
namespace ChaosF.S7

/-- Doubling the centred source sum in the colour Jensen step costs
at most four for the linearly continued quadratic penalty. -/
theorem signed_huber_double (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    signedHuber p (2*r) ≤ 4*signedHuber p r := by
  by_cases h : r ≤ p
  · have h' := (signed_huber_bounds p (2*r) hp (by positivity)).2
    unfold signedHuber
    rw [if_pos h]
    exact h'.trans_eq (by ring)
  · have hh : ¬2*r ≤ p := by linarith
    unfold signedHuber
    rw [if_neg h,if_neg hh]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr (le_of_not_ge h)),sq_nonneg p]

theorem signed_huber_double_phase (p : ℝ) (hp : 0 ≤ p) (z : Phase) :
    signedHuber p ‖(2:ℝ) • z‖ ≤ 4*signedHuber p ‖z‖ := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact signed_huber_double p _ hp (norm_nonneg _)

end ChaosF.S7

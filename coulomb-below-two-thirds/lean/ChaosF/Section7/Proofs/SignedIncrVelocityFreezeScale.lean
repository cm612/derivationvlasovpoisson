module

public import ChaosF.Section7.Proofs.SignedIncrSuffixScales

@[expose] public section
namespace ChaosF.S7
open Filter S6

/-- Freezing the velocity switch in the selection row loses less than
the second-order cancellation factor, even with logarithmic costs. -/
theorem signed_incr_velocity_freeze_scale (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N≥N₀, C*logScale N^m*(scYv N/scUv N) ≤ (scRho N/scRf N)^2 := by
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small C 0.143336 1 m (by norm_num) (by norm_num))
  refine ⟨max 2 N₁,?_⟩
  intro N hN
  let x : ℝ := N
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<N by omega)
  have hy : scYv N/scUv N=x^(-0.271:ℝ) := by
    unfold scYv scUv powScale
    rw [←Real.rpow_sub hx]
    norm_num [eta,x]
  have hρ : scRho N/scRf N=x^(-0.063832:ℝ) := by
    unfold scRho scRf powScale
    rw [←Real.rpow_sub hx]
    norm_num [eta,x]
  have h₀ : C*logScale N^m*x^(-0.143336:ℝ) ≤ 1 := h₁ N (by omega)
  rw [hy,hρ,←Real.rpow_mul_natCast hx.le]
  have ha : (-0.271:ℝ) = -0.143336 + -0.127664 := by norm_num
  have hb : (-0.063832:ℝ)*(2:ℕ) = -0.127664 := by norm_num
  rw [ha,hb,Real.rpow_add hx,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans_eq (one_mul _)

end ChaosF.S7

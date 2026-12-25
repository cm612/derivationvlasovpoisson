module
public import ChaosF.Section7.Proofs.SignedIncrVelocityFreezeScale
public import ChaosF.Section7.Proofs.SignedIncrAffineRowScale
public import ChaosF.Section7.Proofs.SignedIncrOuterMarker
public import ChaosF.Section7.Proofs.SignedIncrMapScales

@[expose] public section
namespace ChaosF.S7
open S6

/-- The five small errors in the signed offset argument are all
no larger than the cancellation gain, even with the fixed
logarithmic component budget. -/
theorem signed_incr_signed_small_scales (C₁ C₂ C₃ C₄ C₅ : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L : Restart N, L.Outer →
      C₁*(scRf N) ≤ (scRho N/scRf N)^2 ∧
      C₂*logScale N^m*(hMark N)^2 ≤ (scRho N/scRf N)^2 ∧
      C₃*logScale N^m*(scYv N/scUv N) ≤ (scRho N/scRf N)^2 ∧
      C₄*logScale N^m*(scTau N)^2 ≤ (scRho N/scRf N)^2 ∧
      C₅*(scRf N/scBf N) ≤ (scRho N/scRf N)^2 := by
  obtain ⟨N₁,h₁⟩ := signed_incr_affine_row_scale C₁ 0
  obtain ⟨N₂,h₂⟩ := signed_incr_marker_square_scale C₂ m
  obtain ⟨N₃,h₃⟩ := signed_incr_velocity_freeze_scale C₃ m
  obtain ⟨N₄,h₄⟩ := signed_incr_affine_row_scale C₄ m
  obtain ⟨N₅,h₅⟩ := signed_incr_suffix_scales C₅ 0
  refine ⟨max 2 (max N₁ (max N₂ (max N₃ (max N₄ N₅)))),?_⟩
  intro N hn L ho
  have hR : scRf N ≤ (scTau N)^2 := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    unfold scRf scTau powScale
    rw [←Real.rpow_mul_natCast (show 0 ≤ (N:ℝ) by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hN
    norm_num [eta]
  have h₁' : C₁*scRf N ≤ (scRho N/scRf N)^2 := by
    by_cases hc : 0 ≤ C₁
    · exact (mul_le_mul_of_nonneg_left hR hc).trans (by simpa using h₁ N (by omega))
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (by unfold scRf powScale; positivity)).trans
        (sq_nonneg _)
  exact ⟨h₁',h₂ N (by omega),h₃ N (by omega),h₄ N (by omega),
    by simpa using (h₅ N (by omega) L ho).2.2⟩

/-- The series of logarithmic factors in the smooth amplitude
comes from at most six powers of the coarse component budget. -/
theorem signed_incr_signed_log_budget (z C : ℝ) (m : ℕ)
    (hz : 1 ≤ z) :
    (1+(C*z^m)^2)^3 ≤ (1+C^2)^3*z^(6*m) := by
  have hz₀ : 0 ≤ z := by linarith
  have h1 : 1 ≤ z^m := one_le_pow₀ hz
  have h2 : 1 ≤ (z^m)^2 := one_le_pow₀ h1
  have hP : 1+(C*z^m)^2 ≤ (1+C^2)*(z^m)^2 := by
    rw [mul_pow,add_mul,one_mul]
    linarith
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(C*z^m)^2) hP 3
  refine hh.trans_eq ?_
  rw [mul_pow,←pow_mul,←pow_mul]
  congr 1
  ring

end ChaosF.S7

module

public import RieszChaos.ProofsB.SwiCut

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Power monotonicity of `N ^ x` for `N ≥ 1`. -/
theorem swi_rpow_le_of_le {N : ℕ} (hN : 1 ≤ N) {x y : ℝ} (h : x ≤ y) :
    (N : ℝ) ^ x ≤ (N : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

/-- The switch minimiser radius, `θ_b = N^{(h - b)/(1+p)}` written as a power of `N`. -/
theorem swi_theta_eq_rpow (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    predictionTheta row N (signB row N) =
      (N : ℝ) ^ ((-(row.b : ℝ) + row.h) * (1 / (1 + predictionP row))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold predictionTheta signB signH lengthScale
  rw [← Real.rpow_sub hN0, ← Real.rpow_mul hN0.le]
  congr 1
  ring

/-- `m³ ≪ b` on the two rows of `eq:scales`. -/
theorem swi_scale_m_cube_le_b (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      signm row N ^ 3 ≤ (N : ℝ) ^ (-c) * signB row N := by
  refine ⟨1 / 20, by norm_num, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have e1 : signm row N ^ 3 = (N : ℝ) ^ (-(3 * (row.m : ℝ))) := by
    unfold signm lengthScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    push_cast
    ring
  have e2 : (N : ℝ) ^ (-(1 / 20 : ℝ)) * signB row N =
      (N : ℝ) ^ (-(1 / 20 : ℝ) + -(row.b : ℝ)) := by
    unfold signB lengthScale
    rw [Real.rpow_add hN0]
  rw [e1, e2]
  apply swi_rpow_le_of_le hN
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- `b/m ≪ θ`, that is `b ≤ N^{-c} m θ_b`, on the two rows of `eq:scales`. -/
theorem swi_scale_b_le_m_theta (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      signB row N ≤ (N : ℝ) ^ (-c) * signm row N * predictionTheta row N (signB row N) := by
  refine ⟨1 / 20, by norm_num, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [swi_theta_eq_rpow row hN]
  have e : (N : ℝ) ^ (-(1 / 20 : ℝ)) * signm row N *
      (N : ℝ) ^ ((-(row.b : ℝ) + row.h) * (1 / (1 + predictionP row))) =
      (N : ℝ) ^ (-(1 / 20 : ℝ) + -(row.m : ℝ) +
        (-(row.b : ℝ) + row.h) * (1 / (1 + predictionP row))) := by
    unfold signm lengthScale
    rw [mul_comm, ← mul_assoc, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    ring
  rw [e]
  unfold signB lengthScale
  apply swi_rpow_le_of_le hN
  rcases hrow with rfl | rfl <;> norm_num [predictionP, scalesRowSubcritical, scalesRowCoulomb]

/-- `b/θ^p ≪ m`, that is `b ≤ N^{-c} m θ_b^p`, on the two rows of `eq:scales`. -/
theorem swi_scale_b_le_m_theta_p (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      signB row N ≤ (N : ℝ) ^ (-c) * signm row N *
        predictionTheta row N (signB row N) ^ predictionP row := by
  refine ⟨1 / 20, by norm_num, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [swi_theta_eq_rpow row hN, ← Real.rpow_mul hN0.le]
  have e : (N : ℝ) ^ (-(1 / 20 : ℝ)) * signm row N *
      (N : ℝ) ^ ((-(row.b : ℝ) + row.h) * (1 / (1 + predictionP row)) * predictionP row) =
      (N : ℝ) ^ (-(1 / 20 : ℝ) + -(row.m : ℝ) +
        (-(row.b : ℝ) + row.h) * (1 / (1 + predictionP row)) * predictionP row) := by
    unfold signm lengthScale
    rw [mul_comm, ← mul_assoc, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    ring
  rw [e]
  unfold signB lengthScale
  apply swi_rpow_le_of_le hN
  rcases hrow with rfl | rfl <;> norm_num [predictionP, scalesRowSubcritical, scalesRowCoulomb]

end RieszChaos.ProofsB

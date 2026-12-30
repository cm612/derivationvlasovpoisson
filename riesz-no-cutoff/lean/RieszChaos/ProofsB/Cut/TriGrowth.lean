module

public import RieszChaos.ProofsB.Cut.TriPowerLoss

@[expose] public section

namespace RieszChaos.ProofsB

/-- All speed-dependent coefficients of the two-prediction E2 rows cost
only the indicated powers of the mark truncation. -/
theorem cut_tri_growth {p C B : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ K₂ K₃ K₁ : ℝ, 0 ≤ K₂ ∧ 0 ≤ K₃ ∧ 0 ≤ K₁ ∧
    ∀ P : ℝ, 1 ≤ P →
      let V := 2 * P
      let A := C * (1 + V)
      let M := 1 + B * (1 + P)
      M ≤ K₁ * P ∧
      2 * (4 * A + 1)^2 + (6 * (4 : ℝ)^p)^2 ≤ K₂ * P^2 ∧
      2 * (2 * A + 1)^2 + (6 * (4 : ℝ)^p)^2 ≤ K₂ * P^2 ∧
      (4 * A)^3 + (12 * (Real.sqrt (1 + V^2))^p) ^ (3 / (1 + p)) ≤ K₃ * P^3 := by
  let S := (6 * (4 : ℝ)^p)^2
  let T := (12 * (3 : ℝ)^p) ^ (3 / (1 + p))
  refine ⟨2 * (12*C+1)^2 + S, (12*C)^3 + T, 1 + 2*B, by positivity, by positivity,
    by positivity, ?_⟩
  intro P hP V A M
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hA : 0 ≤ A := by dsimp [A,V]; positivity
  have hA' : 4 * A ≤ 12 * C * P := by
    dsimp [A,V]
    nlinarith only [mul_le_mul_of_nonneg_left hP hC]
  have hA'' : 4 * A + 1 ≤ (12 * C + 1) * P := by linarith
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 4*A+1) hA'' 2
  have hP₂ : 1 ≤ P^2 := by simpa using pow_le_pow_left₀ zero_le_one hP 2
  have hS := mul_le_mul_of_nonneg_left hP₂ (show 0 ≤ S from sq_nonneg _)
  have ht₂ : 2*(4*A+1)^2 + S ≤ (2*(12*C+1)^2 + S)*P^2 := by
    rw [mul_pow] at h₂
    nlinarith only [h₂,hS]
  have ht₂' : 2*(2*A+1)^2+S ≤ 2*(4*A+1)^2+S := by
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2*A+1)
      (show 2*A+1 ≤ 4*A+1 by linarith) 2
    linarith
  have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ 4*A) hA' 3
  have hT := cut_tri_truncation_root hP hp
  refine ⟨?_, ht₂, ht₂'.trans ht₂, ?_⟩
  · dsimp [M]
    nlinarith only [hP,mul_le_mul_of_nonneg_left hP hB]
  · dsimp [V]
    rw [mul_pow] at h₃
    nlinarith only [h₃,hT]

end RieszChaos.ProofsB

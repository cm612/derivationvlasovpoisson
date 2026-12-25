module
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs

/-- The exact clipped trapezoid identity before estimates and
coefficient replacements. The cross-error terms here must be paid
at their own endpoint, not on an intersected exceptional list. -/
theorem central_endpoint_identity (P₀ P₁ θ₁ θ₂ L₁₀ L₂₀ L₁₁ L₂₁ : ℝ) :
    let Δ := P₁-P₀
    let L₁ := L₁₀+L₁₁
    let L₂ := L₂₀+L₂₁
    let D := (1-θ₁)*(1-θ₂)*(Δ-(L₁+L₂)/2)
    Δ=((1-θ₁)*L₁+(1-θ₂)*L₂)/2+(θ₁+θ₂)*Δ+D-
      (θ₁*θ₂*Δ+(θ₂*(1-θ₁)*L₁+θ₁*(1-θ₂)*L₂)/2) := by
  dsimp
  ring

/-- Absolute bound on the clipped trapezoid cross-error, expressed
using the two separately weighted endpoints. -/
theorem central_endpoint_cross (P₀ P₁ θ₁ θ₂ L₁₀ L₂₀ L₁₁ L₂₁ W₀ W₁ b₁ b₂ : ℝ)
    (hθ₁ : θ₁∈Set.Icc (0:ℝ) 1) (hθ₂ : θ₂∈Set.Icc (0:ℝ) 1)
    (hW₀ : 0≤W₀) (hW₁ : 0≤W₁) (hb₁ : 0≤b₁) (hb₂ : 0≤b₂)
    (hP₀ : |P₀|≤W₀) (hP₁ : |P₁|≤W₁)
    (hL₁₀ : |(1-θ₁)*L₁₀|≤W₀*b₁) (hL₂₀ : |(1-θ₂)*L₂₀|≤W₀*b₂)
    (hL₁₁ : |(1-θ₁)*L₁₁|≤W₁*b₁) (hL₂₁ : |(1-θ₂)*L₂₁|≤W₁*b₂) :
    |θ₁*θ₂*(P₁-P₀)+(θ₂*(1-θ₁)*(L₁₀+L₁₁)+θ₁*(1-θ₂)*(L₂₀+L₂₁))/2|≤
      (W₀+W₁)*(θ₁*θ₂+θ₂*b₁+θ₁*b₂) := by
  have hθ₁' : 0≤θ₁ := hθ₁.1
  have hθ₂' : 0≤θ₂ := hθ₂.1
  have h₀ : |θ₁*θ₂*(P₁-P₀)|≤θ₁*θ₂*(W₀+W₁) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤θ₁*θ₂)]
    exact mul_le_mul_of_nonneg_left ((abs_sub P₁ P₀).trans (by linarith)) (by positivity)
  have h₁ : |θ₂*(1-θ₁)*(L₁₀+L₁₁)|≤θ₂*((W₀+W₁)*b₁) := by
    rw [show θ₂*(1-θ₁)*(L₁₀+L₁₁)=θ₂*((1-θ₁)*L₁₀+(1-θ₁)*L₁₁) by ring,abs_mul,abs_of_nonneg hθ₂']
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) hθ₂'
  have h₂ : |θ₁*(1-θ₂)*(L₂₀+L₂₁)|≤θ₁*((W₀+W₁)*b₂) := by
    rw [show θ₁*(1-θ₂)*(L₂₀+L₂₁)=θ₁*((1-θ₂)*L₂₀+(1-θ₂)*L₂₁) by ring,abs_mul,abs_of_nonneg hθ₁']
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) hθ₁'
  have h₃ : |(θ₂*(1-θ₁)*(L₁₀+L₁₁)+θ₁*(1-θ₂)*(L₂₀+L₂₁))/2|≤
      (θ₂*((W₀+W₁)*b₁)+θ₁*((W₀+W₁)*b₂))/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (by norm_num)
  exact (abs_add_le _ _).trans (by
    nlinarith only [h₀,h₃,show 0≤θ₂*((W₀+W₁)*b₁) by positivity,show 0≤θ₁*((W₀+W₁)*b₂) by positivity])

end ChaosF.Proofs

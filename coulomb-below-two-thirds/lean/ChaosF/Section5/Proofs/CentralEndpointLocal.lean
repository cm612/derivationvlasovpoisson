module
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs

/-- Algebraic contribution of one endpoint. The sign multiplies
only the primitive terms; both linear trapezoid terms have the
same sign. -/
noncomputable def centralEndpointTerm (σ P θ₁ θ₂ L₁ L₂ : ℝ) : ℝ :=
    (L₁+L₂)/2+σ*(θ₁+θ₂)*P-σ*θ₁*θ₂*P-(θ₂*L₁+θ₁*L₂)/2

noncomputable def centralEndpointLinear (σ P θ₁ L₁ : ℝ) : ℝ := L₁/2+σ*θ₁*P

theorem central_endpoint_local_error (σ P θ₁ θ₂ L₁ L₂ t₁ t₂ l₁ l₂ W φ₁ φ₂ r₁ r₂ d₁ d₂ : ℝ)
    (hσ : |σ|≤1) (hW : 0≤W) (hθ₁ : 0≤θ₁) (hθ₂ : 0≤θ₂)
    (hP : |P|≤W) (hL₁ : |L₁|≤W*φ₁) (hL₂ : |L₂|≤W*φ₂)
    (ht₁ : |θ₁-t₁|≤r₁) (ht₂ : |θ₂-t₂|≤r₂)
    (hl₁ : |L₁-l₁|≤W*d₁) (hl₂ : |L₂-l₂|≤W*d₂) :
    |centralEndpointTerm σ P θ₁ θ₂ L₁ L₂-
      centralEndpointLinear σ P t₁ l₁-centralEndpointLinear σ P t₂ l₂|≤
      W*(r₁+d₁+r₂+d₂+θ₁*(θ₂+φ₂)+θ₂*(θ₁+φ₁)) := by
  have hb (x : ℝ) : |σ*x*P|≤W*|x| := by
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_of_le_one_left (abs_nonneg x) hσ
    exact (mul_le_mul h₁ hP (abs_nonneg _) (abs_nonneg _)).trans_eq (by ring)
  have ht₁' := (hb (θ₁-t₁)).trans (mul_le_mul_of_nonneg_left ht₁ hW)
  have ht₂' := (hb (θ₂-t₂)).trans (mul_le_mul_of_nonneg_left ht₂ hW)
  have hθ := hb (θ₁*θ₂)
  rw [abs_of_nonneg (mul_nonneg hθ₁ hθ₂)] at hθ
  have hl₁' : |(L₁-l₁)/2|≤W*d₁/2 := by rw [abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]; exact div_le_div_of_nonneg_right hl₁ (by norm_num)
  have hl₂' : |(L₂-l₂)/2|≤W*d₂/2 := by rw [abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]; exact div_le_div_of_nonneg_right hl₂ (by norm_num)
  have he₁ : |θ₂*L₁/2|≤W*θ₂*φ₁/2 := by
    rw [abs_div,abs_mul,abs_of_nonneg hθ₂,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hL₁ hθ₂).trans_eq (by ring)) (by norm_num)
  have he₂ : |θ₁*L₂/2|≤W*θ₁*φ₂/2 := by
    rw [abs_div,abs_mul,abs_of_nonneg hθ₁,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hL₂ hθ₁).trans_eq (by ring)) (by norm_num)
  unfold centralEndpointTerm centralEndpointLinear
  rw [show (L₁+L₂)/2+σ*(θ₁+θ₂)*P-σ*θ₁*θ₂*P-(θ₂*L₁+θ₁*L₂)/2-(l₁/2+σ*t₁*P)-(l₂/2+σ*t₂*P)=
    ((L₁-l₁)/2+σ*(θ₁-t₁)*P)+((L₂-l₂)/2+σ*(θ₂-t₂)*P)-
      (σ*(θ₁*θ₂)*P+(θ₂*L₁/2+θ₁*L₂/2)) by ring]
  have htri := abs_sub
    (((L₁-l₁)/2+σ*(θ₁-t₁)*P)+((L₂-l₂)/2+σ*(θ₂-t₂)*P))
    (σ*(θ₁*θ₂)*P+(θ₂*L₁/2+θ₁*L₂/2))
  have htri₁ := abs_add_le ((L₁-l₁)/2+σ*(θ₁-t₁)*P) ((L₂-l₂)/2+σ*(θ₂-t₂)*P)
  have htri₂ := abs_add_le (σ*(θ₁*θ₂)*P) (θ₂*L₁/2+θ₁*L₂/2)
  have hd₁ : 0≤W*d₁ := (abs_nonneg _).trans hl₁
  have hd₂ : 0≤W*d₂ := (abs_nonneg _).trans hl₂
  have hφ₁ : 0≤W*φ₁ := (abs_nonneg _).trans hL₁
  have hφ₂ : 0≤W*φ₂ := (abs_nonneg _).trans hL₂
  nlinarith only [htri,htri₁,htri₂,abs_add_le ((L₁-l₁)/2) (σ*(θ₁-t₁)*P),
    abs_add_le ((L₂-l₂)/2) (σ*(θ₂-t₂)*P),abs_add_le (θ₂*L₁/2) (θ₁*L₂/2),
    ht₁',ht₂',hl₁',hl₂',he₁,he₂,hθ,hd₁,hd₂,mul_nonneg hθ₁ hφ₂,mul_nonneg hθ₂ hφ₁,
    mul_nonneg hW (mul_nonneg hθ₁ hθ₂)]

end ChaosF.Proofs

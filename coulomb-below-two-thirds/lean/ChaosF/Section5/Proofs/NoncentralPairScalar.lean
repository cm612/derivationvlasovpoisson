module
public import ChaosF.Section5.Proofs.NoncentralScalar

@[expose] public section
namespace ChaosF.Proofs

/-- The two endpoint positive majorants control the error of
replacing the pair difference by its clipped linear variation. -/
theorem nc_pair_scalar
    (P₀ P₁ L₁ L₂ Wy Wz e₁ e₂ c₁ c₂ R₁ R₂ B₁ B₂ K : ℝ)
    (hWy : 0≤Wy) (hWz : 0≤Wz) (he₁ : 0≤e₁) (he₂ : 0≤e₂)
    (hc₁ : 0≤c₁) (hc₂ : 0≤c₂) (hR₁ : 0≤R₁) (hR₂ : 0≤R₂)
    (hB₁ : 0≤B₁) (hB₂ : 0≤B₂) (hK : 1≤K)
    (hP₀ : |P₀|≤Wy) (hP₁ : |P₁|≤Wz) (hL₁ : |L₁|≤Wy*c₁) (hL₂ : |L₂|≤Wy*c₂)
    (hy₁ : min 1 (e₁^2)≤K*(ncF0 c₁+R₁)) (hy₂ : min 1 (e₂^2)≤K*(ncF0 c₂+R₂))
    (hz₁ : min 1 (e₁^2)≤K*B₁) (hz₂ : min 1 (e₂^2)≤K*B₂)
    (hsmall : e₁≤1→e₂≤1→
      |P₁-P₀-L₁-L₂|≤Wy*(e₁^2+e₂^2+R₁+R₂+2*ncF0 c₁+2*ncF0 c₂)) :
    |P₁-P₀-L₁-L₂|≤(3*K+2)*(Wy*(ncF0 c₁+R₁+ncF0 c₂+R₂)+Wz*(B₁+B₂)) := by
  have hcn₁ : 0≤ncF0 c₁ := mul_nonneg hc₁ (le_min hc₁ zero_le_one)
  have hcn₂ : 0≤ncF0 c₂ := mul_nonneg hc₂ (le_min hc₂ zero_le_one)
  have hK0 : 0≤K := zero_le_one.trans hK
  by_cases hs : e₁≤1 ∧ e₂≤1
  · have h₁ : e₁^2≤1 := pow_le_one₀ he₁ hs.1
    have h₂ : e₂^2≤1 := pow_le_one₀ he₂ hs.2
    rw [min_eq_right h₁] at hy₁
    rw [min_eq_right h₂] at hy₂
    have hpos : 0≤ncF0 c₁+R₁+ncF0 c₂+R₂ := by positivity
    have he : e₁^2+e₂^2+R₁+R₂+2*ncF0 c₁+2*ncF0 c₂≤(K+2)*(ncF0 c₁+R₁+ncF0 c₂+R₂) :=
      by nlinarith only [hy₁,hy₂,hR₁,hR₂]
    refine (hsmall hs.1 hs.2).trans ((mul_le_mul_of_nonneg_left he hWy).trans ?_)
    have hh := mul_le_mul_of_nonneg_right (show K+2≤3*K+2 by linarith) (mul_nonneg hWy hpos)
    nlinarith only [hh,show 0≤(3*K+2)*(Wz*(B₁+B₂)) by positivity]
  · have hl : 1<e₁ ∨ 1<e₂ := by by_cases h : e₁≤1; exact Or.inr (lt_of_not_ge (fun h'=>hs ⟨h,h'⟩)); exact Or.inl (lt_of_not_ge h)
    let S := min 1 (e₁^2)+min 1 (e₂^2)
    have hS : 1≤S := by
      rcases hl with h₁|h₂
      · unfold S; rw [min_eq_left (by nlinarith : 1≤e₁^2)]; linarith [le_min zero_le_one (sq_nonneg e₂)]
      · unfold S; rw [min_eq_left (by nlinarith : 1≤e₂^2)]; linarith [le_min zero_le_one (sq_nonneg e₁)]
    have hSy : S≤K*(ncF0 c₁+R₁+ncF0 c₂+R₂) := by unfold S; nlinarith only [hy₁,hy₂]
    have hSz : S≤K*(B₁+B₂) := by unfold S; nlinarith only [hz₁,hz₂]
    have hL₁' : c₁≤S+ncF0 c₁ := nc_large_linear e₁ e₂ c₁ he₁ he₂ hc₁ hl
    have hL₂' : c₂≤S+ncF0 c₂ := nc_large_linear e₁ e₂ c₂ he₁ he₂ hc₂ hl
    have htri : |P₁-P₀-L₁-L₂|≤|P₁|+|P₀|+|L₁|+|L₂| := by
      linarith only [abs_sub P₁ P₀,abs_sub (P₁-P₀) L₁,abs_sub (P₁-P₀-L₁) L₂]
    have h₁ := mul_le_mul_of_nonneg_left hS hWy
    have h₂ := mul_le_mul_of_nonneg_left hS hWz
    have h₃ := mul_le_mul_of_nonneg_left hL₁' hWy
    have h₄ := mul_le_mul_of_nonneg_left hL₂' hWy
    have h₅ := mul_le_mul_of_nonneg_left hSy (show 0≤3*Wy by positivity)
    have h₆ := mul_le_mul_of_nonneg_left hSz hWz
    refine htri.trans ?_
    nlinarith only [hP₀,hP₁,hL₁,hL₂,h₁,h₂,h₃,h₄,h₅,h₆,
      show 0≤Wy*(ncF0 c₁+R₁+ncF0 c₂+R₂) by positivity,
      show 0≤Wy*(R₁+R₂) by positivity,show 0≤(2*K+2)*Wz*(B₁+B₂) by positivity]

end ChaosF.Proofs

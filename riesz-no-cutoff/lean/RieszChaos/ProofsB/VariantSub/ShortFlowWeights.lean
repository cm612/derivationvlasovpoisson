module

public import RieszChaos.ProofsB.InfoData.PerturbUniformBracket
public import RieszChaos.ProofsB.InfoData.PerturbPhaseHolderWeight

/-! # Uniform weight of a short backward characteristic -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff

theorem variant_short_flow_weights {T R : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (hR : 0 ≤ R) (hRT : T*R ≤ 1)
    {E : ℝ→Pos→Pos} {φ : ℝ→ℝ→Phase→Phase}
    (hE : ∀ t∈Icc (-T) T,∀ x,‖E t x‖≤R)
    (hφ : IsTimeDepFlow (vlasovField E) φ) :
    ∀ t∈Icc (-T) T,∀ z,w1PhaseWeight (φ 0 t z)≤(21:ℝ)^10*w1PhaseWeight z := by
  intro t ht z
  let y := φ 0 t z
  have hy : 1≤japaneseBracket y := (le_max_left _ _).trans (w1_jb_norm_comparison y).1
  have hy' : ‖y‖≤japaneseBracket y := (le_max_right _ _).trans (w1_jb_norm_comparison y).1
  have h0 : (0:ℝ)∈Icc (-T) T := ⟨by linarith,hT⟩
  have H := norm_le_vlasovRadius (γ:=fun r=>φ r t z) (g:=fun r=>E r (φ r t z).1)
    hT hR (fun r _=>hφ.deriv t z r) (fun r hr=>hE r hr _) h0 ht (le_rfl : ‖y‖≤‖y‖)
  rw [hφ.self] at H
  have hT₂ : T^2*R≤1 := by
    rw [pow_two,mul_assoc]
    exact mul_le_one₀ hT₁ (mul_nonneg hT hR) hRT
  have hb : vlasovRadius T R ‖y‖≤10*japaneseBracket y := by
    unfold vlasovRadius
    have h₁ := mul_le_mul_of_nonneg_left hy' (show 0≤2*T by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hT₁ (norm_nonneg y)
    have h₃ := mul_le_mul_of_nonneg_right hRT (show 0≤japaneseBracket y by positivity [japaneseBracket_pos y])
    have h₄ := mul_le_mul_of_nonneg_right hT₂ (show 0≤japaneseBracket y by positivity [japaneseBracket_pos y])
    nlinarith [mul_le_mul_of_nonneg_left hy (show 0≤T*R by positivity),
      mul_le_mul_of_nonneg_left hy (show 0≤T^2*R by positivity)]
  have hbr : japaneseBracket z≤21*japaneseBracket y := by
    have := (w1_jb_norm_comparison z).2
    linarith [H.trans hb]
  have hPow := pow_le_pow_left₀ (japaneseBracket_pos z).le hbr 10
  change w1PhaseWeight y≤_
  unfold w1PhaseWeight
  rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀
    (pow_pos (japaneseBracket_pos y) _) (pow_pos (japaneseBracket_pos z) _),one_mul]
  simpa only [mul_pow] using hPow

end RieszChaos.ProofsB

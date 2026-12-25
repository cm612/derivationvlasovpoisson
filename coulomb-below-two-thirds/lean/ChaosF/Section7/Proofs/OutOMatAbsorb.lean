module

public import ChaosF.Section7.Proofs.OutOMatPay

/-! # Sum of the six outer matrix bounds -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7

theorem out_o_mat_absorb (K A h D U C γ R r τ M B V t : ℝ)
    (hK : 1 ≤ K) (hA : 0 ≤ A) (hAK : A ≤ K) (hh : 0 ≤ h)
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hC : 0 ≤ C) (hCK : C ≤ (3+K)*D)
    (hg : 0 ≤ γ) (hg₁ : γ ≤ 1) (hhg : h^2 ≤ γ)
    (hR : 0 < R) (hr : 0 < r) (hτ : 0 ≤ τ)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hV : 0 ≤ V) (ht : 0 ≤ t)
    (hDR : h*D ≤ R) (hDr : h^2*D ≤ h*r)
    (h₁ : τ*(M*h*r) ≤ t) (h₂ : τ*B ≤ t)
    (h₃ : τ*(h/r*U*τ^2) ≤ t) (h₄ : τ*(h^2*V) ≤ t) :
    K * (2 * (h^2*C) * (τ*(A*M)) + (16*h/R*C)*(τ*(A*B)) +
      (h^2+16*γ*K+32*γ)*t + (32*h/r*U)*(τ*(A*τ^2)) +
      (32*γ)*(τ*(A*(M*h*r))) + 2*h^2*(τ*(A*V))) ≤ 1000000*K^10*t := by
  have hk : 0 ≤ K := zero_le_one.trans hK
  have hu : 3+K ≤ 4*K := by linarith
  have h₅ : h^2*C ≤ 4*K*(h*r) := by
    calc
      _ ≤ h^2*((4*K)*D) := by gcongr; exact hCK.trans (by gcongr)
      _ = 4*K*(h^2*D) := by ring
      _ ≤ _ := by gcongr
  have h₆ : 16*h/R*C ≤ 64*K := by
    calc
      _ ≤ 16*h/R*((4*K)*D) := by gcongr; exact hCK.trans (by gcongr)
      _ = 64*K*(h*D/R) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hR).mpr hDR)
  have h₇ : h^2+16*γ*K+32*γ ≤ 49*K := by
    linarith only [mul_le_mul_of_nonneg_right hg₁ hk,hK,hg₁,hhg]
  have ha : 32*γ ≤ 32 := by linarith
  calc
    _ ≤ K * (2 * (4*K*(h*r)) * (τ*(K*M)) + (64*K)*(τ*(K*B)) +
      (49*K)*t + (32*h/r*U)*(τ*(K*τ^2)) + 32*(τ*(K*(M*h*r))) +
      2*h^2*(τ*(K*V))) := by gcongr
    _ = K * (8*K^2*(τ*(M*h*r)) + 64*K^2*(τ*B) + (49*K)*t +
      32*K*(τ*(h/r*U*τ^2)) + 32*K*(τ*(M*h*r)) + 2*K*(τ*(h^2*V))) := by ring
    _ ≤ K * (8*K^2*t + 64*K^2*t + (49*K)*t + 32*K*t + 32*K*t + 2*K*t) := by gcongr
    _ = (72*K^3+115*K^2)*t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      linarith only [pow_le_pow_right₀ hK (by decide : 3 ≤ 10),
        pow_le_pow_right₀ hK (by decide : 2 ≤ 10),pow_nonneg hk 10]) ht

end ChaosF.Proofs

module

public import ChaosF.Section7.Proofs.SignedIncrRestoreFinalPrice

@[expose] public section
namespace ChaosF.S7
open S6

theorem signed_restore_class_price {ι : Type*} (I : Finset ι) (b c : ι → ℝ)
    (g R ε D Q V P C₁ C₃ L : ℝ)
    (hg : 1 ≤ g) (hR : 0 < R) (hε : 0 < ε) (hgE : g ≤ R/ε)
    (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hP : 0 ≤ P) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hL : 0 ≤ L)
    (hb : ∀ k ∈ I, 0 ≤ b k) (hc : ∀ k ∈ I, 0 ≤ c k)
    (hB : (∑ k ∈ I,b k) ≤ 2) (hD : (∑ k ∈ I,c k) ≤ D) :
    let B := ∑ k ∈ I,b k
    let Δ := ∑ k ∈ I,c k
    let K := 3*(V*C₁*Q)+2*C₁*Q+(C₃*Q)*(1+P)
    (V*g*B)*(C₁*L*(Q*D)) + C₁*L*(2*Q*Δ) +
      (Q*Δ+(Q*D-Q*Δ)*(P*R*B/ε))*(C₃*L) ≤
      L*K*(∑ k ∈ I, (g*c k+(R/ε)*((D-c k)*b k))) := by
  let B := ∑ k ∈ I,b k
  let Δ := ∑ k ∈ I,c k
  let K := 3*(V*C₁*Q)+2*C₁*Q+(C₃*Q)*(1+P)
  have hB₀ : 0 ≤ B := Finset.sum_nonneg hb
  have hΔ : 0 ≤ Δ := Finset.sum_nonneg hc
  have hK : 0 ≤ K := by unfold K; positivity
  have h₁ := signed_restore_scalar_price (V*C₁*Q) (2*C₁*Q) (C₃*Q) P g (R/ε) B D Δ
    (by positivity) (by positivity) (by positivity) hP hg hgE hB₀ hB hΔ hD
  have h₂ := signed_incr_restore_split_price I b c g (R/ε) D (by positivity) hb hc
  change _ ≤ L*K*_
  calc
    _ = L*((V*C₁*Q)*(g*B*D)+(2*C₁*Q)*Δ+(C₃*Q)*(Δ+(D-Δ)*(P*(R/ε)*B))) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ L*(K*(g*Δ+(R/ε)*((D-Δ)*B))) := mul_le_mul_of_nonneg_left h₁ hL
    _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ (mul_nonneg hL hK)

end ChaosF.S7

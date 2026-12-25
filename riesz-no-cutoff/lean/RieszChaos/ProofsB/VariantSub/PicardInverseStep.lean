module

public import RieszChaos.ProofsB.VariantSub.VariantFieldStability
public import RieszChaos.ProofsB.VariantSub.WeightedTransportDifference
public import CoulombCutoff.Infra.VP.LocalFlow

/-! # Uniform inverse-characteristic Picard difference for the variant -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff
open scoped NNReal

set_option maxHeartbeats 800000 in
theorem variant_picard_inverse_step :
    ∃ C : ℝ,0≤C ∧
    ∀ {α ρ : ℝ} {χ : ℝ → ℝ},VariantTailCutoff χ → 1<α → α≤2 → 0≤ρ →
    ∀ {T B B₁ A d : ℝ},0≤T → 0≤B → 0≤B₁ → 0≤A → 0≤d →
    ∀ {g : Phase → ℝ},Differentiable ℝ g →
      (∀ z,‖g z‖≤B*w1PhaseWeight z) →
      (∀ z,‖fderiv ℝ g z‖≤B₁*w1PhaseWeight z) →
    ∀ (Ψ Ω : ℝ → Phase → Phase),
      (∀ s,Continuous (Ψ s)) → (∀ s,Continuous (Ω s)) →
      (∀ s z,w1PhaseWeight (Ψ s z)≤A*w1PhaseWeight z) →
      (∀ s z,w1PhaseWeight (Ω s z)≤A*w1PhaseWeight z) →
      (∀ s z,‖Ψ s z-Ω s z‖≤d) →
    ∀ (K : NNReal), let E₁ := variantRieszField α ρ χ (fun s z=>g (Ψ s z))
    let E₂ := variantRieszField α ρ χ (fun s z=>g (Ω s z))
    (∀ s,LipschitzWith K (E₁ s)) →
    ∀ {φ₁ φ₂ : ℝ → ℝ → Phase → Phase},
      IsTimeDepFlow (CoulombCutoff.vlasovField E₁) φ₁ → IsTimeDepFlow (CoulombCutoff.vlasovField E₂) φ₂ →
      ∀ t∈Icc (-T) T,∀ z,‖φ₁ 0 t z-φ₂ 0 t z‖≤
        (Real.exp ((max (1:NNReal) K:ℝ)*T)*T*C*(2*B+B₁*3^10)*A)*d := by
  obtain ⟨C,hC,H⟩ := variant_weighted_field_stability
  refine ⟨C,hC,?_⟩
  intro α ρ χ hχ hα hα₂ hρ T B B₁ A d hT hB hB₁ hA hd
    g hg hg₀ hg₁ Ψ Ω hcΨ hcΩ hΨ hΩ hClose K E₁ E₂ hLip φ₁ φ₂ hφ₁ hφ₂ t ht z
  let D := (2*B+B₁*3^10)*A*d
  have hD : 0≤D := by dsimp [D]; positivity
  have hField (s : ℝ) (x : Pos) : ‖E₁ s x-E₂ s x‖≤C*D := by
    have h₁ (z : Phase) : ‖g (Ψ s z)‖≤(B*A)*(japaneseBracket z^10)⁻¹ :=
      (hg₀ _).trans ((mul_le_mul_of_nonneg_left (hΨ s z) hB).trans_eq (by unfold w1PhaseWeight; ring))
    have h₂ (z : Phase) : ‖g (Ω s z)‖≤(B*A)*(japaneseBracket z^10)⁻¹ :=
      (hg₀ _).trans ((mul_le_mul_of_nonneg_left (hΩ s z) hB).trans_eq (by unfold w1PhaseWeight; ring))
    have h₃ (z : Phase) : ‖g (Ψ s z)-g (Ω s z)‖≤D*(japaneseBracket z^10)⁻¹ :=
      (variant_weighted_transport_difference hg hB hB₁ hg₀ hg₁
        (Ψ s) (Ω s) hA hd (hΨ s) (hΩ s) (hClose s) z).trans_eq
        (by unfold D w1PhaseWeight; ring)
    have hs := H hχ hα hα₂ hρ (fun z=>g (Ψ s z)) (fun z=>g (Ω s z))
      (hg.continuous.comp (hcΨ s)) (hg.continuous.comp (hcΩ s))
      (by positivity : 0≤B*A) (by positivity : 0≤B*A) hD h₁ h₂ h₃ x
    exact hs
  have H' := timedepFlow_sub_le (lipschitzWith_vlasovField hLip)
    hφ₁ hφ₂ (continuous_const (y:=C*D))
    (s:=(0:ℝ)) (t:=t) (fun s _ y=>by rw [norm_vlasovField_sub]; exact hField s y.1) z
  rw [zero_sub,abs_neg,intervalIntegral.integral_const,smul_eq_mul,zero_sub,abs_mul,abs_neg,
    abs_of_nonneg (mul_nonneg hC hD)] at H'
  have ht' : |t|≤T := abs_le.mpr ht
  calc
    _ ≤ _ := H'
    _ ≤ Real.exp ((max (1:NNReal) K:ℝ)*T)*(T*(C*D)) :=
      mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht' (by positivity)))
        (mul_le_mul_of_nonneg_right ht' (by positivity)) (by positivity) (Real.exp_pos _).le
    _ = _ := by dsimp [D]; ring

end RieszChaos.ProofsB

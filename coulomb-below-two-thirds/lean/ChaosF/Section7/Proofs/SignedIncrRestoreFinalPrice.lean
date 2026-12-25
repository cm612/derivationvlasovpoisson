module

public import ChaosF.Section7.Proofs.SignedIncrRestorePrice

@[expose] public section
namespace ChaosF.S7
open S6

/-- Absorb the change of the multiplier in the direct and mixed
restoration charges, with the same two edge prices. -/
theorem signed_restore_scalar_price (A₁ A₂ A₃ P g E B D Δ : ℝ)
    (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂) (h₃ : 0 ≤ A₃) (hP : 0 ≤ P)
    (hg : 1 ≤ g) (hgE : g ≤ E) (hB : 0 ≤ B) (hB₂ : B ≤ 2)
    (hΔ : 0 ≤ Δ) (hD : Δ ≤ D) :
    A₁*(g*B*D)+A₂*Δ+A₃*(Δ+(D-Δ)*(P*E*B)) ≤
      (3*A₁+A₂+A₃*(1+P))*(g*Δ+E*((D-Δ)*B)) := by
  let X := g*Δ
  let Y := E*((D-Δ)*B)
  have hdiff := sub_nonneg.mpr hD
  have hg₀ : 0 ≤ g := zero_le_one.trans hg
  have hE := hg₀.trans hgE
  have hX : 0 ≤ X := mul_nonneg hg₀ hΔ
  have hY : 0 ≤ Y := mul_nonneg hE (mul_nonneg hdiff hB)
  have ht : g*B*D ≤ 2*X+Y := by
    have hB' := mul_le_mul_of_nonneg_right hB₂ (mul_nonneg hg₀ hΔ)
    have hg' := mul_le_mul_of_nonneg_right hgE (mul_nonneg hdiff hB)
    dsimp [X,Y]
    nlinarith only [hB',hg']
  have hΔ' : Δ ≤ X := le_mul_of_one_le_left hΔ hg
  have hw : Δ+(D-Δ)*(P*E*B) ≤ X+P*Y := by dsimp [Y]; nlinarith only [hΔ']
  have hsum : A₁*(g*B*D)+A₂*Δ+A₃*(Δ+(D-Δ)*(P*E*B)) ≤
      A₁*(2*X+Y)+A₂*X+A₃*(X+P*Y) :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht h₁)
      (mul_le_mul_of_nonneg_left hΔ' h₂)) (mul_le_mul_of_nonneg_left hw h₃)
  have h₄ := mul_nonneg (add_nonneg h₁ (mul_nonneg h₃ hP)) hX
  have h₅ := mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) h₁) h₂) h₃) hY
  exact hsum.trans (by nlinarith only [h₄,h₅])

end ChaosF.S7

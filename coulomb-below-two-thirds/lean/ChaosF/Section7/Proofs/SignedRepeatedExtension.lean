module
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.S7

/-- The repeated visit test only extends the right time endpoint.
The explicit extension both preserves a short window and supplies
a reverse-duration bound of order of the velocity ceiling. -/
theorem signed_repeated_extension (r τ U Cf : ℝ) (hr : 0 < r) (hτ : 0 < τ)
    (hU : 0 ≤ U) (hCf : 0 ≤ Cf) (hrτ : r ≤ τ)
    (hτ₁ : τ ≤ 1) (hsmall : Cf*τ^2 ≤ 1/8) :
    let δ := r/(8*(U+Cf*(τ+1)+1))
    0 < δ ∧ δ ≤ τ/8 ∧
      2*(U+Cf*(τ+δ))*δ ≤ r ∧ Cf*(τ+δ)^2 ≤ 1/4 ∧
      r/δ = 8*(U+Cf*(τ+1)+1) := by
  let d := U+Cf*(τ+1)+1
  let δ := r/(8*d)
  have hd : 1≤d := by unfold d; nlinarith [mul_nonneg hCf hτ.le]
  have hd₀ : 0<d := by linarith
  have hden : 0<8*d := by positivity
  have hδ : 0<δ := by unfold δ; positivity
  have hδτ : δ≤τ/8 := by
    unfold δ
    apply (div_le_iff₀ hden).mpr
    calc
      r ≤ τ := hrτ
      _ ≤ τ*d := le_mul_of_one_le_right hτ.le hd
      _ = _ := by ring
  have hδ₁ : δ≤1 := by linarith
  have hside : U+Cf*(τ+δ)≤d := by
    unfold d
    linarith [mul_le_mul_of_nonneg_left (show τ+δ≤τ+1 by linarith) hCf]
  change 0 < δ ∧ δ ≤ τ/8 ∧
      2*(U+Cf*(τ+δ))*δ ≤ r ∧ Cf*(τ+δ)^2 ≤ 1/4 ∧ r/δ=8*d
  refine ⟨hδ,hδτ,?_,?_,?_⟩
  · calc
      _ ≤ (8*d)*δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = r := by unfold δ; field_simp
  · calc
      _ ≤ Cf*((9/8)*τ)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (show τ+δ≤(9/8)*τ by linarith) 2) hCf
      _ = (81/64)*(Cf*τ^2) := by ring
      _ ≤ _ := by linarith
  · unfold δ
    field_simp

end ChaosF.S7

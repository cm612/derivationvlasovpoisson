module

public import ChaosF.Section7.Proofs.ArrDirectBound

/-! # Combining the coefficient bounds for direct pairs -/

@[expose] public section
namespace ChaosF.Proofs

private theorem arr_direct_ceil {A Y : ℝ} (hA : A ∈ Set.Ioc 0 Y) :
    (⌈A⌉₊ : ℝ) ≤ 1+Y := by
  have hlt := Nat.ceil_lt_add_one hA.1.le
  linarith only [hlt, hA.2]

theorem arr_direct_scale {A B C D X Y τ : ℝ}
    (hA : A ∈ Set.Ioc 0 Y) (hB : B ∈ Set.Ioc 0 Y) (hC : C ∈ Set.Ioc 0 Y)
    (hD : D ∈ Set.Ioc 0 Y) (hX : X ∈ Set.Ioc 0 Y) :
    C*((2*⌈A⌉₊:ℕ):ℝ)*(B*τ^2) + D*(X*τ^2)*((3*(⌈A⌉₊+⌈B⌉₊)^2:ℕ):ℝ) ≤
      14*(1+Y)^4*τ^2 := by
  have hY : 0 ≤ Y := hA.1.le.trans hA.2
  have hA' := arr_direct_ceil hA
  have hB' := arr_direct_ceil hB
  have hB₀ := hB.1.le
  have hC₀ := hC.1.le
  have hD₀ := hD.1.le
  have hX₀ := hX.1.le
  have hB₁ : B ≤ 1+Y := by linarith only [hB.2]
  have hC₁ : C ≤ 1+Y := by linarith only [hC.2]
  have hD₁ : D ≤ 1+Y := by linarith only [hD.2]
  have hX₁ : X ≤ 1+Y := by linarith only [hX.2]
  push_cast
  calc
    _ ≤ (1+Y)*(2*(1+Y))*((1+Y)*τ^2) +
        (1+Y)*((1+Y)*τ^2)*(3*((1+Y)+(1+Y))^2) := by gcongr
    _ = 2*(1+Y)^3*τ^2 + 12*(1+Y)^4*τ^2 := by ring
    _ ≤ 2*(1+Y)^4*τ^2 + 12*(1+Y)^4*τ^2 := by
      have hp : (1+Y)^3 ≤ (1+Y)^4 :=
        pow_le_pow_right₀ (by linarith only [hY]) (by decide)
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (sq_nonneg τ))
        le_rfl
    _ = _ := by ring

end ChaosF.Proofs

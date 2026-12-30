module

public import RieszChaos.ProofsB.VarSup.ProcessOuterAbs

/-! # Powers in the outer-force estimate (TeX 900–912) -/

@[expose] public section
namespace RieszChaos.ProofsB

theorem varSup_outer_scaling {C₁ C₂ M B d r h b : ℝ} (N : ℕ) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M) (hB : 0 ≤ B) (hr : 0 < r) (hh : 0 < h)
    (hz : h ≤ 1) (hb' : 0 < b) :
    let A := C₁ * Real.sqrt h * r ^ d
    let G := C₂ * h ^ (3/2:ℝ) * r ^ (-1 + d)
    A^2 = C₁^2 * h * r^(2*d) ∧ G^2 = C₂^2 * h^3 * r^(2*(-1+d)) ∧
      2 * (M*A) + 3 * (N:ℝ)^(-(1/2:ℝ)) * (G * (B * b^(-1/2+d))) ≤
        (2*M*C₁+3*C₂*B) * (h^(-(1/2:ℝ))*r^d +
          (N:ℝ)^(-(1/2:ℝ))*h^(3/2:ℝ)*r^(-1+d)*b^(-1/2+d)) := by
  intro A G
  let C := 2 * M * C₁ + 3 * C₂ * B
  refine ⟨?_,?_,?_⟩
  · unfold A
    rw [mul_pow, mul_pow, Real.sq_sqrt hh.le, ← Real.rpow_mul_natCast hr.le]
    norm_num
    ring_nf
    exact Or.inl trivial
  · unfold G
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hh.le, ← Real.rpow_mul_natCast hr.le]
    norm_num
    ring_nf
    exact Or.inl trivial
  have hpow : Real.sqrt h ≤ h ^ (-(1/2:ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hh hz (by norm_num)
  rw [mul_add (2*M*C₁+3*C₂*B)]
  apply add_le_add
  · calc
      _ = (2*M*C₁) * (Real.sqrt h * r^d) := by unfold A; ring
      _ ≤ C * (h^(-(1/2:ℝ)) * r^d) := by
        have hle : 2*M*C₁ ≤ C := le_add_of_nonneg_right (by positivity)
        gcongr
  · calc
      _ = (3*C₂*B) * ((N:ℝ)^(-(1/2:ℝ)) * h^(3/2:ℝ) * r^(-1+d) * b^(-1/2+d)) := by
        unfold G
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end RieszChaos.ProofsB

module
public import ChaosF.Section7.RestartDefs

@[expose] public section
namespace ChaosF.S7
open S6

/-- A polynomial tolerance for averaging over colours pays the uniform
caps in impulse units; its reciprocal only contributes a polynomial
factor to the exceptional probability. -/
theorem signed_colour_cap_scale {N : ℕ} (hN : 1 ≤ N) (L : Restart N)
    (W : ℝ) (hW : 0 ≤ W) :
    let δ := ((N:ℝ)^4)⁻¹
    let p := T0 L
    δ*(W*(2*(N:ℝ)*p))  ≤  2*W*L.sq ∧
      δ*(W*(2*(N:ℝ)*p)^2)  ≤  4*W*L.sq^2 ∧
      p*(δ*(W*((N:ℝ)*p)))  ≤  W*L.sq^2 := by
  dsimp only
  let x : ℝ := N
  have hx : 1 ≤ x := by change (1:ℝ) ≤ (N:ℝ); exact_mod_cast hN
  have hx₀ : 0<x := by linarith
  have hΓ : scGam N  ≤  x := by
    change x^(108819*eta) ≤ x
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [eta])).trans_eq (Real.rpow_one x)
  have hΓ₀ : 0 ≤ scGam N := by unfold scGam powScale; positivity
  have hA : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hp : T0 L  ≤  x*L.sq := mul_le_mul_of_nonneg_right hΓ hA
  have hp₀ : 0 ≤ T0 L := mul_nonneg hΓ₀ hA
  have h₂ : x^2 ≤ x^4 := pow_le_pow_right₀ hx (by decide)
  have h₃ : x^3 ≤ x^4 := pow_le_pow_right₀ hx (by decide)
  change (x^4)⁻¹*(W*(2*x*T0 L))  ≤  _ ∧
      (x^4)⁻¹*(W*(2*x*T0 L)^2)  ≤  _ ∧
      T0 L*((x^4)⁻¹*(W*(x*T0 L)))  ≤  _
  have hmul : W*(2*x*T0 L)  ≤  (2*W*L.sq)*x^4 := by
    calc
      _  ≤  W*(2*x*(x*L.sq)) := by gcongr
      _ = (2*W*L.sq)*x^2 := by ring
      _  ≤  _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hsq : W*(2*x*T0 L)^2  ≤  (4*W*L.sq^2)*x^4 := by
    calc
      _  ≤  W*(2*x*(x*L.sq))^2 := by gcongr
      _ = _ := by ring
  have hflag : T0 L*(W*(x*T0 L))  ≤  (W*L.sq^2)*x^4 := by
    calc
      _  ≤  (x*L.sq)*(W*(x*(x*L.sq))) := by gcongr
      _ = (W*L.sq^2)*x^3 := by ring
      _  ≤  _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
  refine ⟨?_,?_,?_⟩
  · rw [mul_comm,←div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity : 0<x^4)).mpr hmul
  · rw [mul_comm,←div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity : 0<x^4)).mpr hsq
  · rw [show T0 L*((x^4)⁻¹*(W*(x*T0 L)))= (T0 L*(W*(x*T0 L)))/(x^4) by ring]
    exact (div_le_iff₀ (by positivity : 0<x^4)).mpr hflag

end ChaosF.S7

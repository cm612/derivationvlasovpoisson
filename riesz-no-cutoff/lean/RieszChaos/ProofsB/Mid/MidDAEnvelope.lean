module
public import RieszChaos.ProofsB.Mid.MidDAScaleAlgebra
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
/-- Convert the physical DA bound with the exact weighted derivative
rates, all approximation factors taken out as a single arbitrary Q. -/
theorem mid_DA_envelope (a : MidScales) (N : ℕ) (hN : 0<N)
    {α d₀ τ Q C Cw CF CE Cg J : ℝ}
    (hQ : 1 ≤ Q) (hC : 0 ≤ C) (hCw : 0 ≤ Cw) (hCF : 0 ≤ CF) (hCE : 0 ≤ CE) (hCg : 0 ≤ Cg) (hJ : 0 ≤ J)
    (hCJ : C*J ≤ Q) (hCwJ : Cw*J ≤ Q) (hCFQ : CF ≤ Q) (hCEQ : CE ≤ Q) (hCgQ : Cg ≤ Q)
    (hr : 0<a.r N) (hh : 0<a.h N) (hc : 0<a.c N) (hB : 0<a.B N) (hL : 0<a.L N) (hL1 : a.L N ≤ 1) (he : 0<a.e N) (hν : 0<a.nu N)
    (hBd : a.B N^d₀ ≤ Q*a.B N^a.d) (hcPow : a.c N^(-τ) ≤ Q)
    (hBpow : a.B N^(2-α) ≤ a.B N^a.d) (hBpow2 : a.B N^(4-2*α) ≤ a.B N^(2*a.d))
    (hF : CF*(N:ℝ)^(-(1+d₀)/3) ≤ Q*(N:ℝ)^(-(1+a.d)/3)) :
    let D := Cg*midD a N
    let W := Cg*a.r N^a.d
    let R := C*J*a.L N^2*a.B N^d₀
    let Rw := Cw*J*(a.c N^(-τ)*a.B N^(2-α)+(a.nu N)⁻¹*a.B N^(4-2*α)+a.L N^2*a.B N^d₀)
    let F := CF*(N:ℝ)^(-(1+d₀)/3)
    2*((N:ℝ≥0∞)*ENNReal.ofReal F*(ENNReal.ofReal D*ENNReal.ofReal R)+ENNReal.ofReal W*ENNReal.ofReal R+
      ENNReal.ofReal D*ENNReal.ofReal Rw+ENNReal.ofReal (3*CE)*(ENNReal.ofReal D*ENNReal.ofReal R)) ≤ ENNReal.ofReal (10*Q^4*midRawResidualScale a N) := by
  intro D W R Rw F
  have hD : 0 ≤ D := by unfold D midD; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hRw : 0 ≤ Rw := by unfold Rw; positivity
  have hF₀ : 0 ≤ F := by unfold F; positivity
  have hQ0 : 0 ≤ Q := by linarith
  have hDQ : D ≤ Q*midD a N := by unfold D; exact mul_le_mul_of_nonneg_right hCgQ (by unfold midD; positivity)
  have hWQ : W ≤ Q*a.r N^a.d := by unfold W; gcongr
  have hRQ : R ≤ Q^2*a.L N^2*a.B N^a.d := by
    unfold R
    calc _ ≤ Q*a.L N^2*(Q*a.B N^a.d) := by gcongr
      _ = _ := by ring
  have hRwQ : Rw ≤ Q^2*(a.B N^a.d+(a.nu N)⁻¹*a.B N^(2*a.d)+a.L N^2*a.B N^a.d) := by
    unfold Rw
    calc _ ≤ Q*(Q*a.B N^a.d+(a.nu N)⁻¹*a.B N^(2*a.d)+a.L N^2*(Q*a.B N^a.d)) := by gcongr
      _ ≤ Q*(Q*a.B N^a.d+Q*((a.nu N)⁻¹*a.B N^(2*a.d))+a.L N^2*(Q*a.B N^a.d)) := by
        apply mul_le_mul_of_nonneg_left _ hQ0
        exact add_le_add (add_le_add le_rfl (le_mul_of_one_le_left (by positivity : 0 ≤ (a.nu N)⁻¹*a.B N^(2*a.d)) hQ)) le_rfl
      _ = _ := by ring
  have H := mid_DA_scale_algebra a N hr hh hc hB hL hL1 he hν hN hQ hD hW hR hRw hF₀ hCE hDQ hWQ hRQ hRwQ hF hCEQ
  have hconv : ENNReal.ofReal (2*((N:ℝ)*F*(D*R)+W*R+D*Rw+3*CE*(D*R))) =
      2*((N:ℝ≥0∞)*ENNReal.ofReal F*(ENNReal.ofReal D*ENNReal.ofReal R)+ENNReal.ofReal W*ENNReal.ofReal R+
      ENNReal.ofReal D*ENNReal.ofReal Rw+ENNReal.ofReal (3*CE)*(ENNReal.ofReal D*ENNReal.ofReal R)) := by
    repeat rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.ofReal_mul (show 0 ≤ (N:ℝ)*F by positivity),ENNReal.ofReal_mul (show 0 ≤ (N:ℝ) by positivity),ENNReal.ofReal_mul hD,ENNReal.ofReal_mul hW,ENNReal.ofReal_natCast]
    norm_num
  rw [←hconv]
  exact ENNReal.ofReal_le_ofReal H
end RieszChaos.ProofsB

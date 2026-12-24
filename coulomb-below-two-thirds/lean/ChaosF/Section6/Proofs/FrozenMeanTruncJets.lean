module
public import ChaosF.Section6.Proofs.GuardKernel
public import ChaosF.Section5.Proofs.TangentFlowC3

@[expose] public section
namespace ChaosF.S6
open ChaosF.Proofs

/-- After the first derivative, each derivative of the truncated force
costs at most one extra inverse radius. This is canceled by the size
of the linear part of the normalized affine path. -/
theorem frozen_affine_trunc_jet {B : ℕ → ℝ} {r : ℝ} {K : Pos → Pos}
    (hK : IsTrunc B r K) (hr : 0<r) (A L₀ : ℝ) (hA : 0≤A) (hL₀ : 0≤L₀)
    (L : Pos →L[ℝ] Pos) (hL : ‖L‖≤L₀*r) (b z x : Pos)
    (hx : ‖(L x+b)-z‖≤A*r) (j : ℕ) (hj : 1≤j) :
    ‖iteratedFDeriv ℝ j (fun y => K (L y+b)) x‖ ≤
      max 0 (B j) * L₀^j * (1+A)^3 * r * ((r+‖z‖)^3)⁻¹ := by
  let u := r+‖L x+b‖
  let v := r+‖z‖
  have hu : 0<u := by dsimp [u]; positivity
  have hv : 0<v := by dsimp [v]; positivity
  have hru : r≤u := le_add_of_nonneg_right (norm_nonneg _)
  have huv : v≤(1+A)*u := by
    have h := norm_sub_le (L x+b) (L x+b-z)
    rw [sub_sub_cancel] at h
    dsimp [u,v] at *
    nlinarith [mul_nonneg hA (norm_nonneg (L x+b))]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 1 m]
  have hpow : (u ^ (-(2 + ((m+1:ℕ) : ℝ)))) = (u ^ (3+m))⁻¹ := by
    rw [show 2+((m+1:ℕ):ℝ) = ((3+m:ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg hu.le,Real.rpow_natCast]
  have hb : ‖iteratedFDeriv ℝ (m+1) K (L x+b)‖ ≤ max 0 (B (m+1)) * (u ^ (3+m))⁻¹ := by
    have h := hK.bounds (m+1) (L x+b)
    change _ ≤ B (m+1)*(u ^ (-(2+((m+1:ℕ):ℝ)))) at h
    rw [hpow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hq : ‖iteratedFDeriv ℝ (m+1) (fun y => K (L y+b)) x‖ ≤
      max 0 (B (m+1)) * (u ^ (3+m))⁻¹ * (L₀*r)^(m+1) := by
    apply (norm_iteratedFDeriv_affine_le K L b (m+1) (hK.smooth.of_le (by simp)) x).trans
    exact mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) (by positivity)
  have hm : r^m≤u^m := pow_le_pow_left₀ hr.le hru _
  have hc : v^3≤(1+A)^3*u^3 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ hv.le huv _
  have hprod : r^m*v^3≤u^m*((1+A)^3*u^3) :=
    mul_le_mul hm hc (by positivity) (by positivity)
  apply hq.trans
  have hrat : (u^(3+m))⁻¹*r^(m+1)≤(1+A)^3*r*(v^3)⁻¹ := by
    rw [←div_eq_inv_mul, ←div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [pow_succ r,pow_add]
    convert mul_le_mul_of_nonneg_right hprod hr.le using 1 <;> ring
  rw [mul_pow]
  calc
    _ = (max 0 (B (m+1))*L₀^(m+1))*((u^(3+m))⁻¹*r^(m+1)) := by ring
    _ ≤ (max 0 (B (m+1))*L₀^(m+1))*((1+A)^3*r*(v^3)⁻¹) :=
      mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = _ := by ring

end ChaosF.S6

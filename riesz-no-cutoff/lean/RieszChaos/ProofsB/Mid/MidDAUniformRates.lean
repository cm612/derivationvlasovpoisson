module
public import RieszChaos.ProofsB.Mid.MidDAEnvelope
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 700000
/-- Uniform DA algebra once the three tiny exponent approximation
bounds are available. This is independent of the particle kernels. -/
theorem mid_DA_rate_uniform (a : MidScales) (N : ℕ) (hN0 : 0<N) (hn : (1:ℝ) ≤ N)
    {α d₀ τ ε η C Cw CF CE Cg Cj J : ℝ}
    (hε : 0<ε) (hεη : 4*ε ≤ η)
    (hC : 0 ≤ C) (hCw : 0 ≤ Cw) (hCF : 0 ≤ CF) (hCE : 0 ≤ CE) (hCg : 0 ≤ Cg) (hCj : 0 ≤ Cj)
    (hr : 0<a.r N) (hhp : 0<a.h N) (hc : 0<a.c N) (hB : 0<a.B N) (hL : 0<a.L N)
    (hL1 : a.L N ≤ 1) (he : 0<a.e N) (hν : 0<a.nu N)
    (hJ0 : 0 ≤ J) (hJ : J ≤ (Cj+1)*(N:ℝ)^ε)
    (hMB : a.B N^d₀ ≤ (N:ℝ)^ε*a.B N^a.d) (hcPow : a.c N^(-τ) ≤ (N:ℝ)^ε)
    (hBpow : a.B N^(2-α) ≤ a.B N^a.d) (hBpow2 : a.B N^(4-2*α) ≤ a.B N^(2*a.d))
    (hFpow : (N:ℝ)^(-(1+d₀)/3) ≤ (N:ℝ)^ε*(N:ℝ)^(-(1+a.d)/3)) :
    let M := 1+C+Cw+CF+CE+Cg+Cj
    let D := Cg*(N:ℝ)^ε*midD a N
    let W := Cg*(N:ℝ)^ε*a.r N^a.d
    let R := C*J*a.L N^2*a.B N^d₀
    let Rw := Cw*J*(a.c N^(-τ)*a.B N^(2-α)+(a.nu N)⁻¹*a.B N^(4-2*α)+a.L N^2*a.B N^d₀)
    let F := CF*(N:ℝ)^(-(1+d₀)/3)
    2*((N:ℝ≥0∞)*ENNReal.ofReal F*(ENNReal.ofReal D*ENNReal.ofReal R)+ENNReal.ofReal W*ENNReal.ofReal R+
      ENNReal.ofReal D*ENNReal.ofReal Rw+ENNReal.ofReal (3*CE)*(ENNReal.ofReal D*ENNReal.ofReal R)) ≤ ENNReal.ofReal (10*M^8*(N:ℝ)^η*|midRawResidualScale a N|) := by
  intro M D W R Rw F
  have hM : 1 ≤ M := by unfold M; linarith only [hC,hCw,hCF,hCE,hCg,hCj]
  have hn0 : 0<(N:ℝ) := by linarith
  let Q := M^2*(N:ℝ)^ε
  have hqN : 1 ≤ (N:ℝ)^ε := Real.one_le_rpow hn hε.le
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) hqN
  have hgQ : Cg*(N:ℝ)^ε ≤ Q := by
    unfold Q
    exact mul_le_mul_of_nonneg_right ((show Cg ≤ M by unfold M; linarith only [hC,hCw,hCF,hCE,hCg,hCj]).trans (le_self_pow₀ hM (by norm_num))) (by positivity)
  have hCQ : C*(Cj+1)*(N:ℝ)^ε ≤ Q := by
    unfold Q
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc _ ≤ M*M := mul_le_mul (by unfold M; linarith only [hC,hCw,hCF,hCE,hCg,hCj]) (by unfold M; linarith only [hC,hCw,hCF,hCE,hCg,hCj]) (by positivity) (by positivity)
      _ = _ := by ring
  have hCwQ : Cw*(Cj+1)*(N:ℝ)^ε ≤ Q := by
    unfold Q
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc _ ≤ M*M := mul_le_mul (by unfold M; linarith only [hC,hCw,hCF,hCE,hCg,hCj]) (by unfold M; linarith only [hC,hCw,hCF,hCE,hCg,hCj]) (by positivity) (by positivity)
      _ = _ := by ring
  have hpowQ : (N:ℝ)^ε ≤ Q := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM)
  have hFQ : F ≤ Q*(N:ℝ)^(-(1+a.d)/3) := by
    unfold F
    calc _  ≤  CF*((N:ℝ)^ε*(N:ℝ)^(-(1+a.d)/3)) := mul_le_mul_of_nonneg_left hFpow hCF
      _ = CF*(N:ℝ)^ε*(N:ℝ)^(-(1+a.d)/3) := by ring
      _  ≤  _ := by
        unfold Q
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((show CF ≤ M by unfold M; linarith only [hC,hCw,hCF,hCE,hCg,hCj]).trans (le_self_pow₀ hM (by norm_num))) (by positivity)) (by positivity)
  have hEQ : CE ≤ Q := by unfold Q; exact (show CE ≤ M by unfold M; linarith only [hC,hCw,hCF,hCE,hCg,hCj]).trans ((le_self_pow₀ hM (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hqN))
  have hCJ : C*J ≤ Q := (mul_le_mul_of_nonneg_left hJ hC).trans ((show C*((Cj+1)*(N:ℝ)^ε)=C*(Cj+1)*(N:ℝ)^ε by ring).le.trans hCQ)
  have hCwJ : Cw*J ≤ Q := (mul_le_mul_of_nonneg_left hJ hCw).trans ((show Cw*((Cj+1)*(N:ℝ)^ε)=Cw*(Cj+1)*(N:ℝ)^ε by ring).le.trans hCwQ)
  have hCFQ : CF ≤ Q := by unfold Q; exact (show CF ≤ M by unfold M; linarith only [hC,hCw,hCF,hCE,hCg,hCj]).trans ((le_self_pow₀ hM (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hqN))
  have hbudget : 2*((N:ℝ≥0∞)*ENNReal.ofReal F*(ENNReal.ofReal D*ENNReal.ofReal R)+ENNReal.ofReal W*ENNReal.ofReal R+
      ENNReal.ofReal D*ENNReal.ofReal Rw+ENNReal.ofReal (3*CE)*(ENNReal.ofReal D*ENNReal.ofReal R)) ≤ ENNReal.ofReal (10*Q^4*midRawResidualScale a N) :=
    mid_DA_envelope a N hN0 (α:=α) (d₀:=d₀) (τ:=τ) (Q:=Q) (C:=C) (Cw:=Cw) (CF:=CF) (CE:=CE) (Cg:=Cg*(N:ℝ)^ε) (J:=J) hQ hC hCw hCF hCE (show 0 ≤ Cg*(N:ℝ)^ε by positivity) hJ0
    hCJ hCwJ hCFQ hEQ hgQ hr hhp hc hB hL hL1 he hν
    (hMB.trans (mul_le_mul_of_nonneg_right hpowQ (by positivity))) (hcPow.trans hpowQ) hBpow hBpow2 hFQ
  have hQpow : Q^4 ≤ M^8*(N:ℝ)^η := by
    unfold Q
    rw [mul_pow,←pow_mul M 2 4,show (2*4:ℕ)=8 by decide,←Real.rpow_natCast ((N:ℝ)^ε) 4,←Real.rpow_mul hn0.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith only [hεη])) (by positivity)
  have hRscale := (mid_residual_scale_positive a N hr hhp hc hB hL he hν).1
  rw [abs_of_nonneg hRscale]
  refine hbudget.trans (ENNReal.ofReal_le_ofReal ?_)
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQpow (by norm_num : (0:ℝ) ≤ 10)) hRscale)
end RieszChaos.ProofsB

module
public import RieszChaos.ProofsB.Mid.MidResidualScalePositive
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
/-- Exact conversion of the outer mutual projection rates to the
residual scale. All losses are in the single arbitrary Q. -/
theorem mid_mutual_soft_scale (a : MidScales) (N : ℕ) (hN : 0<N)
    {d₀ Q M P CR Cw E J : ℝ}
    (hQ : 1 ≤ Q) (hM : 0 ≤ M) (hP : 0 ≤ P) (hCR : 0 ≤ CR) (hCw : 0 ≤ Cw) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (hMQ : M ≤ Q*midM2 a N) (hPQ : P ≤ Q*midM1 a N)
    (hCRQ : CR ≤ Q) (hCwQ : Cw ≤ Q) (hEQ : E ≤ Q) (hJQ : J ≤ Q)
    (hr : 0<a.r N) (hh : 0<a.h N) (hB : 0<a.B N) (hL : 0<a.L N) (hc : 0<a.c N) (he : 0<a.e N) (hν : 0<a.nu N)
    (hBd : a.B N^d₀ ≤ Q*a.B N^a.d) (hBd' : a.B N^(-2+d₀) ≤ Q*a.B N^(-2+a.d)) :
    let F := M*CR*Real.sqrt (a.L N)*J*a.B N^d₀*a.B N^(-2+d₀)/(N:ℝ)
    let S := Cw*J*a.B N^(2*d₀)*M/(N:ℝ)
    let D := E*Cw*J*a.B N^(2*d₀)*P/(N:ℝ)
    240*((N:ℝ)⁻¹*F^2+S^2+S^2+(N:ℝ)*D^2) ≤ (Real.sqrt 960*Q^6*midRawResidualScale a N)^2 := by
  intro F S D
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hsN : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos_of_pos hn
  have hQ0 : 0 ≤ Q := by linarith
  have hM1 : 0 ≤ midM1 a N := by unfold midM1 midD; positivity
  have hM2 : 0 ≤ midM2 a N := by unfold midM2 midG; positivity
  have hQ5 : Q^5 ≤ Q^6 := pow_le_pow_right₀ hQ (by norm_num)
  have hBd2 : a.B N^(2*d₀) ≤ Q^2*a.B N^(2*a.d) := by
    rw [show 2*d₀=d₀+d₀ by ring,show 2*a.d=a.d+a.d by ring,Real.rpow_add hB,Real.rpow_add hB]
    calc _ ≤ (Q*a.B N^a.d)*(Q*a.B N^a.d) := by gcongr
      _ = _ := by ring
  let A := (N:ℝ)^(-(3:ℝ)/2)*midM2 a N*midC2 a N*a.B N^(-2+a.d)
  let B := midM2 a N/(N:ℝ)*a.B N^(2*a.d)
  let C := midM1 a N/Real.sqrt (N:ℝ)*a.B N^(2*a.d)
  have hA : 0 ≤ A := by unfold A midM2 midG midC2; positivity
  have hB' : 0 ≤ B := by unfold B midM2 midG; positivity
  have hC : 0 ≤ C := by unfold C midM1 midD; positivity
  have hF : F/Real.sqrt (N:ℝ) ≤ Q^6*A := by
    unfold F A midC2
    calc _ ≤ (Q*midM2 a N)*Q*Real.sqrt (a.L N)*Q*(Q*a.B N^a.d)*(Q*a.B N^(-2+a.d))/(N:ℝ)/Real.sqrt (N:ℝ) := by gcongr
      _ = Q^5*((N:ℝ)^(-(3:ℝ)/2)*midM2 a N*(Real.sqrt (a.L N)*a.B N^a.d)*a.B N^(-2+a.d)) := by
        rw [show -(3:ℝ)/2= -(1:ℝ)-(1/2) by ring,sub_eq_add_neg,Real.rpow_add hn,Real.rpow_neg hn.le,Real.rpow_one,Real.rpow_neg hn.le,←Real.sqrt_eq_rpow]; ring
      _ ≤ _ := by gcongr
  have hS : S ≤ Q^6*B := by
    unfold S B
    calc _ ≤ Q*Q*(Q^2*a.B N^(2*a.d))*(Q*midM2 a N)/(N:ℝ) := by gcongr
      _ = Q^5*(midM2 a N/(N:ℝ)*a.B N^(2*a.d)) := by ring
      _ ≤ _ := by gcongr
  have hD : Real.sqrt (N:ℝ)*D ≤ Q^6*C := by
    unfold D C
    calc _ ≤ Real.sqrt (N:ℝ)*(Q*Q*Q*(Q^2*a.B N^(2*a.d))*(Q*midM1 a N)/(N:ℝ)) := by gcongr
      _ = _ := by field_simp; rw [Real.sq_sqrt hn.le]; ring
  have hrest : 0 ≤ a.h N^(-(1:ℝ)/2)*a.r N^a.d+a.r N^a.d+Real.sqrt (a.h N)*a.r N^a.d+
    mid1First a N+mid1Second a N+mid2Second a N+(a.L N/a.h N)*midG a N*a.B N^(1+a.d)+
    (N:ℝ)*a.e N^(1+a.d)*midM1 a N*(midC2 a N/Real.sqrt (N:ℝ)+midX a N)+
    midG a N*midC2 a N/(Real.sqrt (N:ℝ)*a.L N)+Real.sqrt (a.h N)*a.r N^a.d*a.L N*a.B N^a.d+
    midC1 a N*a.h N*a.r N^(-1+a.d)+(N:ℝ)^((2-a.d)/3)*midD a N*a.L N^2*a.B N^a.d+midD a N*(a.nu N)⁻¹*a.B N^(2*a.d)+
    midD a N*a.B N^a.d+a.r N^a.d*a.L N^2*a.B N^a.d+midC1 a N*midM1 a N := by
    simp only [mid1First,mid1Second,mid2Second,midG,midM1,midM2,midD,midC1,midC2,midX,midKappa]; positivity
  have hsum : A+B+C ≤ midRawResidualScale a N := by
    unfold A B C midRawResidualScale mid2First midU mid3
    nlinarith only [hrest]
  let X := Q^6*midRawResidualScale a N
  have hX : 0 ≤ X := by
    unfold X
    have h : 0 ≤ midRawResidualScale a N := by linarith
    positivity
  have hF' : (F/Real.sqrt (N:ℝ))^2 ≤ X^2 := pow_le_pow_left₀ (by unfold F; positivity) (hF.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) 2
  have hS' : S^2 ≤ X^2 := pow_le_pow_left₀ (by unfold S; positivity) (hS.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) 2
  have hD' : (Real.sqrt (N:ℝ)*D)^2 ≤ X^2 := pow_le_pow_left₀ (by unfold D; positivity) (hD.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) 2
  rw [div_pow,Real.sq_sqrt hn.le,div_eq_inv_mul] at hF'
  rw [mul_pow,Real.sq_sqrt hn.le] at hD'
  rw [show Real.sqrt 960*Q^6*midRawResidualScale a N=Real.sqrt 960*X by unfold X; ring]
  rw [show (Real.sqrt 960*X)^2=960*X^2 by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤960)]]
  nlinarith only [hF',hS',hD']
end RieszChaos.ProofsB

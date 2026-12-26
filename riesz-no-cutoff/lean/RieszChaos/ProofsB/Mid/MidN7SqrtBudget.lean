module
public import RieszChaos.ProofsB.Mid.MidN7ScaleAlgebra
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
set_option backward.isDefEq.respectTransparency false
/-- The N7 second norm at the residual budget, independently of the
physical kernel and its proof context. -/
theorem mid_N7_sqrt_budget (a : MidScales) (N : ℕ) {Q E η I : ℝ}
    (hQ : 1 ≤ Q) (hE : 0 ≤ E) (hQpow : Q^7 ≤ E^7*(N:ℝ)^η)
    (hr : 0<a.r N) (hh : 0<a.h N) (hc : 0<a.c N) (hB : 0<a.B N) (hL : 0<a.L N) (he : 0<a.e N) (hν : 0<a.nu N)
    (H : I ≤ (Real.sqrt 1536*(2*Q^7)*mid2Second a N)^2) :
    Real.sqrt I ≤ Real.sqrt 1536*(2*E^7)*(N:ℝ)^η*|midRawResidualScale a N| := by
  have h2 : 0 ≤ mid2Second a N := by
    simp only [mid2Second,midKappa,midC2,midM2,midG,midX,midD,midM1,midC1]
    positivity
  have hnorm := (Real.sqrt_le_sqrt H).trans_eq (Real.sqrt_sq (show 0 ≤ Real.sqrt 1536*(2*Q^7)*mid2Second a N by positivity))
  have hpart : mid2Second a N ≤ midRawResidualScale a N := by
    unfold midRawResidualScale
    have hsums : 0 ≤ a.h N^(-(1:ℝ)/2)*a.r N^a.d+a.r N^a.d+Real.sqrt (a.h N)*a.r N^a.d+mid1First a N+mid1Second a N+mid2First a N+mid3 a N+midD a N*a.B N^a.d+a.r N^a.d*a.L N^2*a.B N^a.d+midC1 a N*midM1 a N := by
      simp only [mid1First,mid1Second,mid2First,midU,mid3,midM1,midM2,midD,midG,midC1,midC2,midX,midKappa]; positivity
    linarith only [hsums]
  refine hnorm.trans ?_
  calc
    _ ≤ Real.sqrt 1536*(2*Q^7)*|midRawResidualScale a N| := mul_le_mul_of_nonneg_left (hpart.trans (le_abs_self _)) (by positivity)
    _ ≤ Real.sqrt 1536*(2*(E^7*(N:ℝ)^η))*|midRawResidualScale a N| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQpow (by norm_num)) (by positivity)) (abs_nonneg _)
    _ = _ := by ring
end RieszChaos.ProofsB

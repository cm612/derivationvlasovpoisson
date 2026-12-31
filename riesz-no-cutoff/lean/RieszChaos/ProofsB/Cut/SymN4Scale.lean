module

public import RieszChaos.ProofsB.Mid.MidZScaleAlgebra

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos

set_option maxHeartbeats 540000 in
theorem cut_sym_N4_scale (a : MidScales) {N : ℕ} (hN : 0<N)
    {d J Q G M₂ M₁ C E E₀ X P₀ : ℝ} (hQ : 1≤Q) (hC : 0≤C) (hE : 0≤E) (hE₀ : 0≤E₀)
    (hX : 0≤X) (hP₀ : 0≤P₀) (hXQ : X≤Q) (hPQ : P₀≤Q)
    (hJ : 0≤J) (hJQ : J+1≤Q)
    (hG : 0≤G) (hM₂ : 0≤M₂) (hM₁ : 0≤M₁)
    (hg : G≤Q*midG a N) (hm₂ : M₂≤Q*midM2 a N) (hm₁ : M₁≤Q*midM1 a N)
    (hB : 0<a.B N) (hL : 0<a.L N) (hr : 0<a.r N) (hh : 0<a.h N)
    (hBd : a.B N^d≤Q*a.B N^a.d) (hrd : a.r N^d≤Q*a.r N^a.d) :
    let R := C*a.L N*J^2*a.B N^(2*d)
    let I := E*X*(J+1)*(a.L N)^2*a.B N^d*(P₀*(Real.sqrt (a.h N)*a.r N^d))
    let F := Real.sqrt C+E+(1+E₀)*C
    G*Real.sqrt R/Real.sqrt N+I+R*M₂/N+Real.sqrt N*(E₀*R*M₁/N) ≤ F*Q^7*a.L N*midU a N := by
  intro R I F
  have hQ₀ : 0≤Q := zero_le_one.trans hQ
  have hF : 0≤F := by unfold F; positivity
  have hC1 : Real.sqrt C≤F := by unfold F; nlinarith [mul_nonneg hE₀ hC]
  have hC2 : E≤F := by unfold F; nlinarith [mul_nonneg hE₀ hC,Real.sqrt_nonneg C]
  have hC3 : C≤F := by unfold F; nlinarith [mul_nonneg hE₀ hC,Real.sqrt_nonneg C]
  have hC4 : E₀*C≤F := by unfold F; nlinarith [mul_nonneg hE₀ hC,Real.sqrt_nonneg C]
  have hQ2 : 1≤Q^2 := one_le_pow₀ hQ
  have hC1' : Real.sqrt C≤F*Q^2 := hC1.trans (le_mul_of_one_le_right hF hQ2)
  have hC3' : C≤F*Q^2 := hC3.trans (le_mul_of_one_le_right hF hQ2)
  have hC4' : E₀*C≤F*Q^2 := hC4.trans (le_mul_of_one_le_right hF hQ2)
  have hEC : E*X*P₀≤F*Q^2 := by
    calc
      _ = E*(X*P₀) := by ring
      _ ≤ F*(Q*Q) := mul_le_mul hC2 (mul_le_mul hXQ hPQ hP₀ hQ₀) (mul_nonneg hX hP₀) hF
      _ = _ := by ring
  have hroot : Real.sqrt R=Real.sqrt C*Real.sqrt (a.L N)*J*a.B N^d := by
    unfold R
    have he : a.B N^(2*d)=(a.B N^d)^2 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hB.le]
      congr 1
      norm_num
      ring
    rw [he,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
      Real.sqrt_sq hJ,Real.sqrt_sq (by positivity)]
  have he : G*Real.sqrt R/Real.sqrt N=Real.sqrt C*G*Real.sqrt (a.L N)*J*a.B N^d/Real.sqrt N := by rw [hroot]; ring
  have h1 : G*Real.sqrt R/Real.sqrt N≤(F*Q^2)*G*Real.sqrt (a.L N)*J*a.B N^d/Real.sqrt N := by
    rw [he]
    gcongr
  have h2 : I≤(F*Q^2)*(J+1)*(a.L N)^2*a.B N^d*Real.sqrt (a.h N)*a.r N^d := by
    unfold I
    calc
      _ = (E*X*P₀)*(J+1)*(a.L N)^2*a.B N^d*Real.sqrt (a.h N)*a.r N^d := by ring
      _ ≤ _ := by gcongr
  have h3 : R*M₂/N≤(F*Q^2)*a.L N*J^2*a.B N^(2*d)*M₂/N := by
    unfold R
    gcongr
  have h4 : Real.sqrt (N:ℝ)*(E₀*R*M₁/N)≤Real.sqrt (N:ℝ)*((F*Q^2)*a.L N*J^2*a.B N^(2*d)*M₁/N) := by
    have he : E₀*R=(E₀*C)*a.L N*J^2*a.B N^(2*d) := by unfold R; ring
    rw [he]
    gcongr
  refine (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans ?_
  refine (mid_Z_scale_algebra a N hN hQ (show 0≤F*Q^2 by positivity) hJ hJQ
    hG hM₂ hM₁ hg hm₂ hm₁ hB hL hr hh hBd hrd).trans_eq ?_
  ring

end RieszChaos.ProofsB

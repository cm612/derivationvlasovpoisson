module
public import ChaosF.Section5.Proofs.CoefScales

@[expose] public section
namespace ChaosF.Proofs

/-- Uniform polynomial-logarithmic budget arithmetic. -/
theorem coef_constants (C Cr Cs Cf a : ℝ) (hC : 0 < C) (hCr : 0 < Cr) (hCs : 0 < Cs)
    (hCf : 0 < Cf) (ha : 0 < a) (k : ℕ) :
    ∃ C' : ℝ,0 < C' ∧ ∃ m : ℕ,∀ (L p h n d b : ℝ),1 ≤ L → 0 < p → 0 < h →
      0 ≤ n → n ≤ (a+4)*p → 0 ≤ d → d ≤ Cr*L^k*p → 0 ≤ b → b ≤ Cs*p →
      (d+b)*(1+Cr*L^k)+2*Real.exp 1*(C*L^3*p)+2*n*2*(2*(Cr*L^k)) ≤ C'*L^m*p ∧
      Cr*L^k ≤ C'*L^m ∧ 4*(1+Cf)*L^2 ≤ C'*L^m ∧
      2*Real.exp 1*(C*L^3*h)+2*n*2*(2*(Cr*L^k)*(h/p)) ≤ C'*L^m*h := by
  let C' := (Cr+Cs)*(1+Cr)+2*Real.exp 1*C+8*(a+4)*Cr+Cr+4*(1+Cf)
  let m := max (2*k) 3
  refine ⟨C',by unfold C'; positivity,m,?_⟩
  intro L p h n d b hL hp hh hn hn' hd hd' hb hb'
  have hL0 : 0 ≤ L := by linarith
  have hLk : 1 ≤ L^k := one_le_pow₀ hL
  have hMk : L^k ≤ L^m := pow_le_pow_right₀ hL (by unfold m; omega)
  have hM2k : L^(2*k) ≤ L^m := pow_le_pow_right₀ hL (by unfold m; omega)
  have hM3 : L^3 ≤ L^m := pow_le_pow_right₀ hL (by unfold m; omega)
  have hM2 : L^2 ≤ L^m := pow_le_pow_right₀ hL (by unfold m; omega)
  have hdb : d+b ≤ (Cr+Cs)*L^k*p := by
    nlinarith only [hd',hb',mul_nonneg hCs.le (mul_nonneg (sub_nonneg.mpr hLk) hp.le)]
  have h1 : 1+Cr*L^k ≤ (1+Cr)*L^k := by nlinarith
  have hprod : (d+b)*(1+Cr*L^k) ≤ (Cr+Cs)*(1+Cr)*L^m*p := by
    calc
      _ ≤ ((Cr+Cs)*L^k*p)*((1+Cr)*L^k) := mul_le_mul hdb h1 (by positivity) (by positivity)
      _ = (Cr+Cs)*(1+Cr)*(L^k*L^k)*p := by ring
      _ ≤ _ := by
        rw [←pow_add,show k+k=2*k by omega]
        gcongr
  have hbP : 2*Real.exp 1*(C*L^3*p) ≤ 2*Real.exp 1*C*L^m*p := by
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM3 (show 0 ≤ 2*Real.exp 1*C by positivity)) hp.le
    nlinarith only [he]
  have hnP : 2*n*2*(2*(Cr*L^k)) ≤ 8*(a+4)*Cr*L^m*p := by
    have he := mul_le_mul hn' hMk (by positivity) (by positivity)
    have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 8*Cr by positivity)
    nlinarith only [he']
  have hbH : 2*Real.exp 1*(C*L^3*h) ≤ 2*Real.exp 1*C*L^m*h := by
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM3 (show 0 ≤ 2*Real.exp 1*C by positivity)) hh.le
    nlinarith only [he]
  have hnH : 2*n*2*(2*(Cr*L^k)*(h/p)) ≤ 8*(a+4)*Cr*L^m*h := by
    have he := mul_le_mul_of_nonneg_right hnP (div_nonneg hh.le hp.le)
    have he' : (8*(a+4)*Cr*L^m*p)*(h/p)=8*(a+4)*Cr*L^m*h := by field_simp
    rw [he'] at he
    nlinarith only [he]
  have hM0 : 0 ≤ L^m := by positivity
  have hC1 : (Cr+Cs)*(1+Cr)+2*Real.exp 1*C+8*(a+4)*Cr ≤ C' := by unfold C'; linarith
  have hC2 : Cr ≤ C' := by unfold C'; linarith [show 0 ≤ (Cr+Cs)*(1+Cr) by positivity,show 0 ≤ 2*Real.exp 1*C by positivity,show 0 ≤ 8*(a+4)*Cr by positivity]
  have hC3 : 4*(1+Cf) ≤ C' := by unfold C'; linarith [show 0 ≤ (Cr+Cs)*(1+Cr) by positivity,show 0 ≤ 2*Real.exp 1*C by positivity,show 0 ≤ 8*(a+4)*Cr by positivity]
  have hC4 : 2*Real.exp 1*C+8*(a+4)*Cr ≤ C' := by unfold C'; linarith [show 0 ≤ (Cr+Cs)*(1+Cr) by positivity]
  refine ⟨?_,mul_le_mul hC2 hMk (by positivity) (by unfold C'; positivity),mul_le_mul hC3 hM2 (by positivity) (by unfold C'; positivity),?_⟩
  · have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hM0) hp.le
    nlinarith only [hprod,hbP,hnP,he]
  · have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC4 hM0) hh.le
    nlinarith only [hbH,hnH,he]

end ChaosF.Proofs

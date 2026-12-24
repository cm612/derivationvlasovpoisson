module
public import ChaosF.Section5.Proofs.CoefClassScales

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S5

/-- Absorption of the capped-row first and second moments into
one common logarithmic power. -/
theorem coef_near_arith (N k : ℕ) (hN : 2 ≤ N) (D A B Cr a : ℝ)
    (hD : 0 < D) (hA : 0 ≤ A) (hB : 0 < B) (hCr : 0 < Cr) (ha : 0 < a) :
    let h := scH N
    let d := scd N
    let p := likelihoodScale N
    let L := logScale N
    let q := charge N
    let s := tStar N+B*(q*h/d^2)
    let m₁ := A*q*h*d
    let m₂ := D*L^3*q^2*h
    let C := 2*Cr+2*Real.exp 1*(D+A^2)+2*(a+4)*3*(3*(2*Cr)^2)*2*(1+B^2)
    let l := max (2*k) 3
    2*Cr*L^k ≤ C*L^l ∧
      2*Real.exp 1*((N:ℝ)^2*m₂+(N:ℝ)^3*m₁^2)+2*(a+4)*p*3*(3*(2*Cr*L^k*s)^2) ≤ C*L^l*h := by
  intro h d p L q s m₁ m₂ C l
  obtain ⟨hh,_,hd,hq,hp',_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  obtain ⟨hts,_,_⟩ := coef_large_scales N hN
  obtain ⟨hnhd,_,hb0,_⟩ := coef_class_scales N hN
  have hL : 1 ≤ L := mid_logScale_one_le N hN
  have hC : 0 < C := by unfold C; positivity
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnq : (N:ℝ)*q=1 := by unfold q charge; field_simp
  have hnq2 : (N:ℝ)^2*q^2=1 := by rw [←mul_pow,hnq,one_pow]
  have hqcap := coef_tStar_cap N hN
  have hLk : L^k ≤ L^l := pow_le_pow_right₀ hL (by unfold l; omega)
  have hL2k : L^(2*k) ≤ L^l := pow_le_pow_right₀ hL (by unfold l; omega)
  have hL3 : L^3 ≤ L^l := pow_le_pow_right₀ hL (by unfold l; omega)
  have hL1 : 1 ≤ L^l := one_le_pow₀ hL
  have hV : (N:ℝ)^2*m₂=D*L^3*h := by unfold m₂; calc
    _ = (N:ℝ)^2*q^2*(D*L^3*h) := by ring
    _ = _ := by rw [hnq2,one_mul]
  have hW : (N:ℝ)^3*m₁^2 ≤ A^2*h := by
    calc
      _ = ((N:ℝ)^2*q^2)*A^2*h*((N:ℝ)*h*d^2) := by unfold m₁; ring
      _ ≤ _ := by rw [hnq2,one_mul]; exact mul_le_of_le_one_right (by positivity) hnhd
  have hps : p*s^2 ≤ 2*(1+B^2)*h := by
    have hcap : p*(tStar N)^2 ≤ h := by
      have he := mul_le_mul_of_nonneg_left hqcap hp'.le
      calc
        _ ≤ p*(h/p) := he
        _ = _ := by field_simp [show p≠0 from hp'.ne']
    have hBcap : p*((B*(q*h/d^2)))^2 ≤ B^2*h := by
      have he := mul_le_mul_of_nonneg_left hb0 (sq_nonneg B)
      nlinarith only [he]
    have hsq : s^2 ≤ 2*(tStar N)^2+2*((B*(q*h/d^2)))^2 := by unfold s; nlinarith [sq_nonneg (tStar N-(B*(q*h/d^2)))]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hp'.le,hcap,hBcap]
  have hCrC : 2*Cr ≤ C := by unfold C; linarith [show 0 ≤ 2*Real.exp 1*(D+A^2) by positivity,show 0 ≤ 2*(a+4)*3*(3*(2*Cr)^2)*2*(1+B^2) by positivity]
  have hrow : 2*Cr*L^k ≤ C*L^l := mul_le_mul hCrC hLk (by positivity) hC.le
  have hmass : 2*Real.exp 1*((N:ℝ)^2*m₂+(N:ℝ)^3*m₁^2) ≤ 2*Real.exp 1*(D+A^2)*L^l*h := by
    rw [hV]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 hD.le) hh.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 (sq_nonneg A)) hh.le
    have he : D*L^3*h+(N:ℝ)^3*m₁^2 ≤ (D+A^2)*L^l*h := by nlinarith only [h1,h2,hW]
    have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*Real.exp 1 by positivity)
    nlinarith only [he']
  have hadd : 2*(a+4)*p*3*(3*(2*Cr*L^k*s)^2) ≤ 2*(a+4)*3*(3*(2*Cr)^2)*2*(1+B^2)*L^l*h := by
    have hmul := mul_le_mul hL2k hps (by positivity : 0 ≤ p*s^2) (by positivity : 0 ≤ L^l)
    have he := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2*(a+4)*3*(3*(2*Cr)^2) by positivity)
    rw [show 2*k=k*2 by omega,pow_mul] at he
    nlinarith only [he]
  refine ⟨hrow,?_⟩
  unfold C
  nlinarith only [hmass,hadd,show 0 ≤ 2*Cr*L^l*h by positivity]

end ChaosF.Proofs

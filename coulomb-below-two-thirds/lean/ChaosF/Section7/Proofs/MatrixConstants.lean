module
public import ChaosF.Section7.Proofs.MatrixPhysicalInputs

@[expose] public section
namespace ChaosF.Proofs
open S6 S7

noncomputable def matrixBigK (a : ℝ) : ℝ := 1+4*(1+2*Real.exp 1+100*(a+31))+28672

theorem matrix_bigk_pos (a : ℝ) (ha : 0<a) : 0<matrixBigK a := by unfold matrixBigK; positivity

theorem matrix_big_bounds {N : ℕ} (hN : 2≤N) (a K Λ₀ G : ℝ)
    (ha : 0<a) (hK : 1≤K) (hΛ₀ : 0≤Λ₀) (hΛK : Λ₀≤K) (hG : 0≤G) (hGK : G≤K) :
    let A := matrixBigK a*K^4*logScale N^7
    K≤A ∧ matrixGridK N a G Λ₀ K≤A ∧
      8*K*(3584*K^2*logScale N^7)≤A := by
  intro A
  have hlog := prc_logScale_ge_one hN
  have hK₀ : 0≤K := zero_le_one.trans hK
  have hK4 : K≤K^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hK (show 1≤(4:ℕ) by decide)
  have hK3 : K^3≤K^4 := pow_le_pow_right₀ hK (by decide)
  have hlog7 : 1≤logScale N^7 := one_le_pow₀ hlog
  have hlog2 : logScale N^2≤logScale N^7 := pow_le_pow_right₀ hlog (by decide)
  have hbase : K≤K^4*logScale N^7 := hK4.trans (le_mul_of_one_le_right (by positivity) hlog7)
  have hbig1 : 1≤matrixBigK a := by
    unfold matrixBigK
    linarith [show 0≤4*(1+2*Real.exp 1+100*(a+31)) by positivity]
  have hbig2 : 4*(1+2*Real.exp 1+100*(a+31))≤matrixBigK a := by unfold matrixBigK; linarith
  have hbig3 : 28672≤matrixBigK a := by
    unfold matrixBigK
    linarith [show 0≤4*(1+2*Real.exp 1+100*(a+31)) by positivity]
  refine ⟨?_,?_,?_⟩
  · unfold A
    exact hbase.trans ((le_mul_of_one_le_left (show 0≤K^4*logScale N^7 by positivity) hbig1).trans_eq (by ring))
  · have H1 : (1+2*Real.exp 1)*G≤(1+2*Real.exp 1)*(K^4*logScale N^7) :=
      mul_le_mul_of_nonneg_left (hGK.trans hbase) (by positivity)
    have H2 : 100*(a+31)*K^2*Λ₀^2*logScale N^2≤100*(a+31)*(K^4*logScale N^7) := by
      have H := mul_le_mul (pow_le_pow_left₀ hΛ₀ hΛK 2) hlog2 (by positivity) (by positivity)
      have H' := mul_le_mul_of_nonneg_left H (show 0≤100*(a+31)*K^2 by positivity)
      nlinarith only [H']
    unfold matrixGridK A
    calc
      _≤4*((1+2*Real.exp 1)*(K^4*logScale N^7)+100*(a+31)*(K^4*logScale N^7)) :=
        mul_le_mul_of_nonneg_left (add_le_add H1 H2) (by norm_num)
      _=4*(1+2*Real.exp 1+100*(a+31))*(K^4*logScale N^7) := by ring
      _≤_ := (mul_le_mul_of_nonneg_right hbig2 (by positivity)).trans_eq (by ring)
  · unfold A
    have H := mul_le_mul hbig3 hK3 (by positivity) (le_trans (by norm_num) hbig3)
    nlinarith only [mul_le_mul_of_nonneg_right H (by positivity : 0≤logScale N^7)]

theorem matrix_small_weight_coeff (N : ℕ) (hN : 2≤N) (K C D : ℝ)
    (hK : 1≤K) (hC : 0≤C) (hCK : C≤K) (hDK : D≤K) :
    896*C*(2*(⌈D⌉₊:ℝ))*logScale N^7≤3584*K^2*logScale N^7 := by
  have hceil : (⌈D⌉₊:ℝ)≤2*K := by
    by_cases hD : 0≤D
    · have H := (Nat.ceil_lt_add_one hD).le
      linarith
    · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hD),Nat.cast_zero]
      linarith
  have H := mul_le_mul hCK hceil (Nat.cast_nonneg _) (zero_le_one.trans hK)
  have hlog : 0≤logScale N := zero_le_one.trans (prc_logScale_ge_one hN)
  have H' := mul_le_mul_of_nonneg_right H (show 0≤1792*logScale N^7 by positivity)
  nlinarith only [H']

theorem matrix_absorb_tiny {N : ℕ} (hN : 2≤N) (L : Restart N) (hh : 0≤L.I.h)
    (K : ℝ) (hK : K≤(N:ℝ)^(1/10000:ℝ)) :
    K*(tiny L (1/5000)/scTau N)≤tiny L (1/10000)/scTau N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hp : 0≤likelihoodScale N := Real.rpow_nonneg hn.le _
  have hsmall : 0≤tiny L (1/5000)/scTau N := by unfold tiny; positivity
  refine (mul_le_mul_of_nonneg_right hK hsmall).trans_eq ?_
  unfold tiny
  rw [←mul_div_assoc,←mul_assoc,←Real.rpow_add hn]
  congr 3 <;> norm_num

end ChaosF.Proofs

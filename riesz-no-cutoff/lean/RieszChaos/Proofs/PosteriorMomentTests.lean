module
public import RieszChaos.Proofs.PosteriorShiftedAffinity
public import RieszChaos.Proofs.PosteriorLocalGaussian

@[expose] public section

namespace RieszChaos.Proofs
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

theorem translated_precision_tests {ell : ℕ}
    (oneSided : Bool) (B₀ B₁ : Mat ell) (c C : ℝ) (hc : 0<c) (hC : 0<C)
    (h₀ : B₀.PosDef) (h₁ : B₁.PosDef)
    (hb₀ : matrixSpectralBounds c C B₀) (hb₁ : matrixSpectralBounds c C B₁)
    (z₀ z₁ : Space ell) :
    ∃ (φ : Space ell → ℝ) (A₀ A₁ : ℝ≥0∞),
      Measurable φ ∧ A₀ ≠ ⊤ ∧ A₁ ≠ ⊤ ∧
      (∀ z : Space ell, (oneSided = true ∨ z = z₀) →
        (∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂((gaussianWithPrecision B₀).map (fun x => x+z))) ≤ A₀) ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (-φ x)) ∂((gaussianWithPrecision B₁).map (fun x => x+z₁))) ≤ A₁ ∧
      A₀^((1:ℝ)/2)*A₁^((1:ℝ)/2) ≤ ENNReal.ofReal (Real.exp
      (-(1/(4*(1+C/c)^2*(C^2*(C/c)^2)))*matrixHSSq
        (if oneSided then matrixPositivePart (B₁-B₀) else B₁-B₀))) := by
  classical
  obtain ⟨R,v,hR,hv,hvup,hvlo,hR2,hR0,hR1,hB1,hRnorm⟩ := precision_coordinates B₀ B₁ h₀ h₁ c C hc hC hb₀ hb₁
  let t := fun i => diagonalTest oneSided (v i)
  let P₀ := gaussianWithPrecision B₀
  let Q := (gaussianWithPrecision B₁).map (fun x => x+z₁)
  haveI : IsProbabilityMeasure P₀ := by dsimp [P₀,gaussianWithPrecision]; infer_instance
  haveI : IsProbabilityMeasure Q := by dsimp [Q,gaussianWithPrecision]; infer_instance
  have hR0' : R*B₀⁻¹*Rᴴ=Matrix.diagonal (fun _ : Fin ell => ((1:ℝ≥0):ℝ)) := by simpa using hR0
  have ht₀ (i : Fin ell) : 0<1-2*t i*((1:ℝ≥0):ℝ) := by
    simpa only [NNReal.coe_one,mul_one] using (diagonalTest_pos oneSided (v i) (by exact_mod_cast hv i)).1
  have ht₁ (i : Fin ell) : 0<1-2*(-t i)*(v i:ℝ) := by
    have h := (diagonalTest_pos oneSided (v i) (by exact_mod_cast hv i)).2
    dsimp [t]; linarith
  let A₀ : ℝ≥0∞ := ∏ i, ENNReal.ofReal ((Real.sqrt (1-2*t i))⁻¹)
  let A₁ : ℝ≥0∞ := ∏ i, ENNReal.ofReal ((Real.sqrt (1+2*t i*(v i:ℝ)))⁻¹)
  let s := fun i => if oneSided || decide (t i < 0) then clm R z₁ i else clm R z₀ i
  let U := fun x : Space ell => fun i => clm R x i-s i
  let φ := fun x : Space ell => ∑ i, t i*(U x i)^2
  have hU : Measurable U := by dsimp [U]; fun_prop
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  refine ⟨φ,A₀,A₁,hφ,?_,?_,?_,?_,?_⟩
  · exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  · exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  · intro z hz
    change (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i,t i*(U x i)^2)) ∂P₀.map (fun x => x+z))≤_
    rw [←lintegral_map (f := fun x : Fin ell → ℝ => ENNReal.ofReal (Real.exp (∑ i,t i*(x i)^2))) (by fun_prop) hU,
      gaussian_coordinate_shift B₀ R h₀ (fun _ => 1) hR0' z s]
    have hsign (i : Fin ell) : t i*(clm R z i-s i)^2≤0 := by
      rcases hz with hz|rfl
      · have hn : t i≤0 := by simp only [t,hz]; exact diagonal_test_nonpos (v i) (by exact_mod_cast hv i)
        exact mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)
      · by_cases hi : t i≤0
        · exact mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
        · have hp : 0<t i := lt_of_not_ge hi
          have ho : oneSided=false := by cases oneSided <;> simp_all [t, diagonal_test_nonpos (v i) (by exact_mod_cast hv i)]
          simp [s,ho,not_lt.mpr hp.le]
    simpa only [NNReal.coe_one,mul_one,A₀] using
      gaussian_pi_moment_sign (fun i => clm R z i-s i) (fun _ => 1) t (fun _ => by norm_num) ht₀ hsign
  · change (∫⁻ x, ENNReal.ofReal (Real.exp (-(∑ i,t i*(U x i)^2))) ∂Q)≤_
    simp_rw [←Finset.sum_neg_distrib,←neg_mul]
    rw [←lintegral_map (f := fun x : Fin ell → ℝ => ENNReal.ofReal (Real.exp (∑ i,(-t i)*(x i)^2))) (by fun_prop) hU,
      gaussian_coordinate_shift B₁ R h₁ v hR1 z₁ s]
    have hsign (i : Fin ell) : (-t i)*(clm R z₁ i-s i)^2≤0 := by
      by_cases hi : 0≤t i
      · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hi) (sq_nonneg _)
      · simp [s,lt_of_not_ge hi]
    simpa [neg_mul,A₁] using
      gaussian_pi_moment_sign (fun i => clm R z₁ i-s i) v (fun i => -t i) hv ht₁ hsign
  · have hdiag : A₀^((1:ℝ)/2)*A₁^((1:ℝ)/2) ≤ ENNReal.ofReal (Real.exp (-(∑ i, (selectedGap oneSided (v i))^2)/(4*(1+C/c)^2))) := by
      dsimp [A₀,A₁]
      rw [←ENNReal.prod_rpow_of_nonneg (by norm_num : (0:ℝ)≤1/2),
        ←ENNReal.prod_rpow_of_nonneg (by norm_num : (0:ℝ)≤1/2),←Finset.prod_mul_distrib]
      calc
        _ ≤ ∏ i, ENNReal.ofReal (Real.exp (-(selectedGap oneSided (v i))^2/(4*(1+C/c)^2))) := by
          apply Finset.prod_le_prod'
          intro i _
          exact diagonal_scalar_bound oneSided (v i) (C/c) (by exact_mod_cast hv i) (hvup i)
        _ = _ := by
          rw [←ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),←Real.exp_sum]
          congr 2
          rw [←Finset.sum_div,←Finset.sum_neg_distrib]
    apply hdiag.trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hh := hsSq_precision_gap B₀ B₁ R v oneSided C c hC hc hvlo hR2 hB1 hRnorm
    have hpos : 0 < C^2*(C/c)^2 := by positivity
    have h' : matrixHSSq (if oneSided then matrixPositivePart (B₁-B₀) else B₁-B₀)/(C^2*(C/c)^2) ≤
        ∑ i, (selectedGap oneSided (v i))^2 := by
      apply (div_le_iff₀ hpos).2
      rw [mul_comm]
      exact hh
    have hden : 0 < 4*(1+C/c)^2 := by positivity
    have h'' := div_le_div_of_nonneg_right h' hden.le
    have he : (matrixHSSq (if oneSided then matrixPositivePart (B₁-B₀) else B₁-B₀)/(C^2*(C/c)^2))/(4*(1+C/c)^2) =
        (1/(4*(1+C/c)^2*(C^2*(C/c)^2)))*matrixHSSq (if oneSided then matrixPositivePart (B₁-B₀) else B₁-B₀) := by field_simp
    rw [he] at h''
    simpa only [neg_div,neg_mul] using neg_le_neg h''

theorem matrixHSSq_real_smul {ell : ℕ} (a : ℝ) (B : Mat ell) :
    matrixHSSq (a • B) = a^2 * matrixHSSq B := by
  simp only [matrixHSSq,Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem scaled_precision_tests {ell : ℕ}
    (oneSided : Bool) (B₀ B₁ : Mat ell) (c C N : ℝ) (hc : 0<c) (hC : 0<C) (hN : 0<N)
    (h₀ : B₀.transpose=B₀) (h₁ : B₁.transpose=B₁)
    (hb₀ : matrixSpectralBounds c C B₀) (hb₁ : matrixSpectralBounds c C B₁)
    (z₀ z₁ : Space ell) :
    ∃ (φ : Space ell → ℝ) (A₀ A₁ : ℝ≥0∞),
      Measurable φ ∧ A₀ ≠ ⊤ ∧ A₁ ≠ ⊤ ∧
      (∀ z : Space ell, (oneSided = true ∨ z = z₀) →
        (∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂((gaussianWithPrecision (N • B₀)).map (fun x => x+z))) ≤ A₀) ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (-φ x)) ∂((gaussianWithPrecision (N • B₁)).map (fun x => x+z₁))) ≤ A₁ ∧
      A₀^((1:ℝ)/2)*A₁^((1:ℝ)/2) ≤ ENNReal.ofReal (Real.exp
      (-(1/(4*(1+C/c)^2*(C^2*(C/c)^2)))*matrixHSSq
        (if oneSided then matrixPositivePart (B₁-B₀) else B₁-B₀))) := by
  have hB₀ := spectralBounds_smul_pos N c C hN B₀ hb₀
  have hB₁ := spectralBounds_smul_pos N c C hN B₁ hb₁
  have hP₀ : (N • B₀).PosDef := spectral_posDef _ (by rw [Matrix.transpose_smul,h₀]) _ _ (by positivity) hB₀
  have hP₁ : (N • B₁).PosDef := spectral_posDef _ (by rw [Matrix.transpose_smul,h₁]) _ _ (by positivity) hB₁
  obtain ⟨φ,A₀,A₁,hφ,hA₀,hA₁,hP,hQ,h⟩ := translated_precision_tests oneSided
    (N • B₀) (N • B₁) (N*c) (N*C) (by positivity) (by positivity) hP₀ hP₁ hB₀ hB₁ z₀ z₁
  refine ⟨φ,A₀,A₁,hφ,hA₀,hA₁,hP,hQ,?_⟩
  have he : N*C/(N*c)=C/c := by field_simp
  have hh : matrixHSSq (if oneSided then matrixPositivePart (N • B₁-N • B₀) else N • B₁-N • B₀) =
      N^2*matrixHSSq (if oneSided then matrixPositivePart (B₁-B₀) else B₁-B₀) := by
    rw [←smul_sub]
    cases oneSided <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact matrixHSSq_real_smul _ _
    · unfold matrixPositivePart
      rw [CFC.posPart_smul_of_nonneg hN.le,matrixHSSq_real_smul]
  rw [he,hh] at h
  have hpos : 0 < 1+C/c := by positivity
  have hr : -(1/(4*(1+C/c)^2*((N*C)^2*(C/c)^2)))*N^2 =
      -(1/(4*(1+C/c)^2*(C^2*(C/c)^2))) := by
    field_simp [hc.ne',hC.ne',hN.ne',hpos.ne']
    <;> ring
  rw [←mul_assoc,hr] at h
  exact h

end RieszChaos.Proofs

module

public import RieszChaos.Proofs.GaussianPrecisionAffinity
public import Mathlib.Tactic

@[expose] public section

namespace RieszChaos.Proofs
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

theorem gaussian_pi_moment_sign {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (v : ι → ℝ≥0) (t : ι → ℝ)
    (hv : ∀ i, 0<v i) (ht : ∀ i, 0<1-2*t i*(v i:ℝ))
    (hmt : ∀ i, t i*(m i)^2≤0) :
    (∫⁻ x : ι → ℝ, ENNReal.ofReal (Real.exp (∑ i, t i*(x i)^2))
        ∂(Measure.pi (fun i => gaussianReal (m i) (v i)))) ≤
      ∏ i, ENNReal.ofReal ((Real.sqrt (1-2*t i*v i))⁻¹) := by
  rw [gaussian_pi_moment m v t hv ht]
  apply Finset.prod_le_prod'
  intro i _
  apply ENNReal.ofReal_le_ofReal
  rw [←one_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (hmt i) (ht i).le

theorem affinity_from_diagonal_moment_bounds {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (oneSided : Bool) (v : ι → ℝ≥0) (M : ℝ)
    (hv : ∀ i, 0<v i) (hM : ∀ i, (v i:ℝ)≤M)
    (φ : Ω→ℝ) (hφ : Measurable φ)
    (hP : (∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂P) ≤
      ∏ i, ENNReal.ofReal ((Real.sqrt (1-2*diagonalTest oneSided (v i)))⁻¹))
    (hQ : (∫⁻ x, ENNReal.ofReal (Real.exp (-φ x)) ∂Q) ≤
      ∏ i, ENNReal.ofReal ((Real.sqrt (1+2*diagonalTest oneSided (v i)*(v i:ℝ)))⁻¹)) :
    measureAffinity P Q ≤ ENNReal.ofReal (Real.exp
      (-(∑ i, (selectedGap oneSided (v i))^2)/(4*(1+M)^2))) := by
  classical
  apply (affinity_exponential_test P Q φ hφ).trans
  apply le_trans (b := (∏ i, ENNReal.ofReal ((Real.sqrt (1-2*diagonalTest oneSided (v i)))⁻¹))^((1:ℝ)/2)*
    (∏ i, ENNReal.ofReal ((Real.sqrt (1+2*diagonalTest oneSided (v i)*(v i:ℝ)))⁻¹))^((1:ℝ)/2))
  · gcongr
  rw [←ENNReal.prod_rpow_of_nonneg (by norm_num : (0:ℝ)≤1/2),
    ←ENNReal.prod_rpow_of_nonneg (by norm_num : (0:ℝ)≤1/2),←Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ i, ENNReal.ofReal (Real.exp (-(selectedGap oneSided (v i))^2/(4*(1+M)^2))) := by
      apply Finset.prod_le_prod'
      intro i _
      exact diagonal_scalar_bound oneSided (v i) M (by exact_mod_cast hv i) (hM i)
    _ = _ := by
      rw [←ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),←Real.exp_sum]
      congr 2
      rw [←Finset.sum_div,←Finset.sum_neg_distrib]

/-- Translate each coordinate before the test: the mean of the law with a positive
quadratic coefficient is used, while an arbitrary negative-coefficient shift
can only decrease its exponential moment. -/
theorem gaussian_coordinate_shift {ell : ℕ} (B R : Mat ell) (hB : B.PosDef)
    (v : Fin ell → ℝ≥0) (hR : R*B⁻¹*Rᴴ=Matrix.diagonal (fun i => (v i:ℝ)))
    (z : Space ell) (s : Fin ell → ℝ) :
    ((gaussianWithPrecision B).map (fun x => x+z)).map
      (fun x => fun i => clm R x i-s i) =
        Measure.pi (fun i => gaussianReal (clm R z i-s i) (v i)) := by
  have h := translate_coordinate_map R B⁻¹ hB.inv.posSemidef v hR z
  change ((multivariateGaussian 0 B⁻¹).map (fun x => x+z)).map
    ((fun y : Fin ell → ℝ => fun i => y i-s i) ∘ (fun x => (clm R x).ofLp)) = _
  rw [←Measure.map_map (by fun_prop) (by fun_prop),h,
      Measure.pi_map_pi (f := fun i y => y-s i) (fun _ => by fun_prop)]
  simp [gaussianReal_map_sub_const]

theorem translated_precision_affinity {ell : ℕ}
    (oneSided : Bool) (B₀ B₁ : Mat ell) (c C : ℝ) (hc : 0<c) (hC : 0<C)
    (h₀ : B₀.PosDef) (h₁ : B₁.PosDef)
    (hb₀ : matrixSpectralBounds c C B₀) (hb₁ : matrixSpectralBounds c C B₁)
    (P : Measure (Space ell)) [IsProbabilityMeasure P] (z₁ : Space ell)
    (hP : if oneSided then IsTranslateMixture B₀ P else
      ∃ z₀ : Space ell, P=(gaussianWithPrecision B₀).map (fun x => x+z₀)) :
    measureAffinity P ((gaussianWithPrecision B₁).map (fun x => x+z₁)) ≤ ENNReal.ofReal (Real.exp
      (-(1/(4*(1+C/c)^2*(C^2*(C/c)^2)))*
        matrixHSSq (if oneSided then matrixPositivePart (B₁-B₀) else B₁-B₀))) := by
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
  have hdiag : measureAffinity P Q ≤ ENNReal.ofReal (Real.exp (-(∑ i, (selectedGap oneSided (v i))^2)/(4*(1+C/c)^2))) := by
    cases oneSided
    · obtain ⟨z₀,hz₀⟩ := hP
      let s := fun i => if 0≤t i then clm R z₀ i else clm R z₁ i
      let U := fun x : Space ell => fun i => clm R x i-s i
      let φ := fun x : Space ell => ∑ i, t i*(U x i)^2
      have hU : Measurable U := by dsimp [U]; fun_prop
      have hφ : Measurable φ := by dsimp [φ]; fun_prop
      apply affinity_from_diagonal_moment_bounds P Q false v (C/c) hv hvup φ hφ
      · rw [hz₀]
        change (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i,t i*(U x i)^2)) ∂P₀.map (fun x => x+z₀))≤_
        rw [←lintegral_map (f := fun x : Fin ell → ℝ => ENNReal.ofReal (Real.exp (∑ i,t i*(x i)^2))) (by fun_prop) hU,
          gaussian_coordinate_shift B₀ R h₀ (fun _ => 1) hR0' z₀ s]
        have hsign (i : Fin ell) : t i*(clm R z₀ i-s i)^2≤0 := by
          by_cases hi : 0≤t i
          · simp [s,hi]
          · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hi) (sq_nonneg _)
        simpa only [NNReal.coe_one,mul_one,t] using
          gaussian_pi_moment_sign (fun i => clm R z₀ i-s i) (fun _ => 1) t (fun _ => by norm_num) ht₀ hsign
      · change (∫⁻ x, ENNReal.ofReal (Real.exp (-(∑ i,t i*(U x i)^2))) ∂Q)≤_
        simp_rw [←Finset.sum_neg_distrib,←neg_mul]
        rw [←lintegral_map (f := fun x : Fin ell → ℝ => ENNReal.ofReal (Real.exp (∑ i,(-t i)*(x i)^2))) (by fun_prop) hU,
          gaussian_coordinate_shift B₁ R h₁ v hR1 z₁ s]
        have hsign (i : Fin ell) : (-t i)*(clm R z₁ i-s i)^2≤0 := by
          by_cases hi : 0≤t i
          · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hi) (sq_nonneg _)
          · simp [s,hi]
        simpa [neg_mul,t] using
          gaussian_pi_moment_sign (fun i => clm R z₁ i-s i) v (fun i => -t i) hv ht₁ hsign
    · obtain ⟨_,ν,hν,hbind⟩ := hP
      letI := hν
      let s := fun i => clm R z₁ i
      let U := fun x : Space ell => fun i => clm R x i-s i
      let φ := fun x : Space ell => ∑ i, t i*(U x i)^2
      have hU : Measurable U := by dsimp [U]; fun_prop
      have hφ : Measurable φ := by dsimp [φ]; fun_prop
      apply affinity_from_diagonal_moment_bounds P Q true v (C/c) hv hvup φ hφ
      · rw [hbind]
        have hb := Measure.lintegral_bind (m := ν) (μ := fun z => P₀.map (fun x => x+z))
          (f := fun x => ENNReal.ofReal (Real.exp (φ x))) (measurable_translate_kernel P₀).aemeasurable
          (ENNReal.measurable_ofReal.comp hφ.exp).aemeasurable
        rw [hb]
        have hns (z : Space ell) : (∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂P₀.map (fun x => x+z)) ≤
            ∏ i, ENNReal.ofReal ((Real.sqrt (1-2*t i))⁻¹) := by
          change (∫⁻ x,ENNReal.ofReal (Real.exp (∑ i,t i*(U x i)^2)) ∂P₀.map (fun x => x+z)) ≤ _
          rw [←lintegral_map (f := fun x : Fin ell → ℝ => ENNReal.ofReal (Real.exp (∑ i,t i*(x i)^2))) (by fun_prop) hU,
            gaussian_coordinate_shift B₀ R h₀ (fun _ => 1) hR0' z s]
          simpa only [NNReal.coe_one,mul_one] using gaussian_pi_moment_nonpos_shift
            (fun i => clm R z i-s i) (fun _ => 1) t (fun _ => by norm_num)
            (fun i => diagonal_test_nonpos (v i) (by exact_mod_cast hv i))
        calc
          _ ≤ ∫⁻ _z, ∏ i, ENNReal.ofReal ((Real.sqrt (1-2*t i))⁻¹) ∂ν := lintegral_mono hns
          _ = _ := by simp [t]
      · change (∫⁻ x, ENNReal.ofReal (Real.exp (-(∑ i,t i*(U x i)^2))) ∂Q)≤_
        simp_rw [←Finset.sum_neg_distrib,←neg_mul]
        rw [←lintegral_map (f := fun x : Fin ell → ℝ => ENNReal.ofReal (Real.exp (∑ i,(-t i)*(x i)^2))) (by fun_prop) hU,
          gaussian_coordinate_shift B₁ R h₁ v hR1 z₁ s]
        simp only [s,sub_self]
        rw [gaussian_pi_moment (fun _=>0) v (fun i=> -t i) hv ht₁]
        simp [neg_mul,one_div,t]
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

end RieszChaos.Proofs

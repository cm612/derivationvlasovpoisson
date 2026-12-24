module

public import RieszChaos.Proofs.GaussianHS

@[expose] public section

namespace RieszChaos.Proofs
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

theorem measurable_translate_kernel {ell : ℕ} (P : Measure (Space ell)) [IsProbabilityMeasure P] :
    Measurable (fun z : Space ell => P.map (fun x => x+z)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hM : Measurable (fun z : Space ell =>
      ∫⁻ x, s.indicator (fun _ => (1:ℝ≥0∞)) (x+z) ∂P) := by
    exact Measurable.lintegral_prod_right' (ν := P)
      (f := fun p : Space ell × Space ell => s.indicator (fun _ => (1:ℝ≥0∞)) (p.2+p.1))
      ((measurable_const.indicator hs).comp (by fun_prop))
  convert hM using 1
  ext z
  rw [Measure.map_apply (by fun_prop) hs]
  have he : (fun x : Space ell => s.indicator (fun _ => (1:ℝ≥0∞)) (x+z)) =
      ((fun x : Space ell => x+z) ⁻¹' s).indicator (fun _ => 1) := by
    funext x; rfl
  rw [he,lintegral_indicator_const (hs.preimage (by fun_prop)),one_mul]

theorem diagonal_test_nonpos (v : ℝ) (hv : 0<v) : diagonalTest true v≤0 := by
  unfold diagonalTest selectedGap
  simp
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) (by positivity)

theorem precision_affinity_common {ell : ℕ}
    (oneSided : Bool) (B₀ B₁ : Mat ell) (c C : ℝ) (hc : 0<c) (hC : 0<C)
    (h₀ : B₀.PosDef) (h₁ : B₁.PosDef)
    (hb₀ : matrixSpectralBounds c C B₀) (hb₁ : matrixSpectralBounds c C B₁)
    (P : Measure (Space ell)) [IsProbabilityMeasure P]
    (hP : if oneSided then IsTranslateMixture B₀ P else P=gaussianWithPrecision B₀) :
    measureAffinity P (gaussianWithPrecision B₁) ≤ ENNReal.ofReal (Real.exp
      (-(1/(4*(1+C/c)^2*(C^2*(C/c)^2)))*
        matrixHSSq (if oneSided then matrixPositivePart (B₁-B₀) else B₁-B₀))) := by
  classical
  obtain ⟨R,v,hR,hv,hvup,hvlo,hR2,hR0,hR1,hB1,hRnorm⟩ := precision_coordinates B₀ B₁ h₀ h₁ c C hc hC hb₀ hb₁
  let U := fun x : Space ell => (clm R x).ofLp
  have hU : Measurable U := by dsimp [U]; fun_prop
  let Q := gaussianWithPrecision B₁
  let P₀ := gaussianWithPrecision B₀
  haveI : IsProbabilityMeasure Q := by dsimp [Q,gaussianWithPrecision]; infer_instance
  haveI : IsProbabilityMeasure P₀ := by dsimp [P₀,gaussianWithPrecision]; infer_instance
  have hQ : Q.map U=Measure.pi (fun i => gaussianReal 0 (v i)) := by
    change (multivariateGaussian (0:Space ell) B₁⁻¹).map (WithLp.ofLp ∘ clm R) = _
    rw [←Measure.map_map (by fun_prop) (by fun_prop),gaussian_matrix_map B₁⁻¹ R h₁.inv.posSemidef,hR1,gaussian_diagonal_map]
  have hR0' : R*B₀⁻¹*Rᴴ=Matrix.diagonal (fun _ : Fin ell => ((1:ℝ≥0):ℝ)) := by simpa [Matrix.diagonal_one] using hR0
  have hP₀ : P₀.map U=Measure.pi (fun _ : Fin ell => gaussianReal 0 1) := by
    change (multivariateGaussian (0:Space ell) B₀⁻¹).map (WithLp.ofLp ∘ clm R) = _
    rw [←Measure.map_map (by fun_prop) (by fun_prop),gaussian_matrix_map B₀⁻¹ R h₀.inv.posSemidef,hR0',gaussian_diagonal_map]
  let t := fun i => diagonalTest oneSided (v i)
  let F := fun x : Space ell => ENNReal.ofReal (Real.exp (∑ i, t i*(U x i)^2))
  let G := fun x : Fin ell → ℝ => ENNReal.ofReal (Real.exp (∑ i, t i*(x i)^2))
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hF : Measurable F := hG.comp hU
  have htarget : (∫⁻ x,F x ∂P) ≤ ∏ i, ENNReal.ofReal ((Real.sqrt (1-2*t i))⁻¹) := by
    cases oneSided
    · simp only [Bool.false_eq_true,if_false] at hP
      rw [hP]
      change (∫⁻ x,G (U x) ∂P₀)≤_
      rw [←lintegral_map hG hU,hP₀,gaussian_pi_moment (fun _ => 0) (fun _ => 1) t
        (fun _ => by norm_num) (fun i => by
          simpa only [NNReal.coe_one,mul_one] using (diagonalTest_pos false (v i) (by exact_mod_cast hv i)).1)]
      simp [one_div]
    · simp only [if_true] at hP
      obtain ⟨_,ν,hν,hbind⟩ := hP
      letI := hν
      rw [hbind,Measure.lintegral_bind (measurable_translate_kernel P₀).aemeasurable hF.aemeasurable]
      have hns (z : Space ell) : (∫⁻ x, F x ∂P₀.map (fun x => x+z)) ≤
          ∏ i, ENNReal.ofReal ((Real.sqrt (1-2*t i))⁻¹) := by
        change (∫⁻ x, G (U x) ∂P₀.map (fun x => x+z)) ≤ _
        rw [←lintegral_map hG hU,show P₀=multivariateGaussian (0:Space ell) B₀⁻¹ from rfl,
          translate_coordinate_map R B₀⁻¹ h₀.inv.posSemidef (fun _ => 1) hR0' z]
        simpa only [NNReal.coe_one,mul_one] using gaussian_pi_moment_nonpos_shift
          (fun i => clm R z i) (fun _ => 1) t (fun _ => by norm_num)
          (fun i => diagonal_test_nonpos (v i) (by exact_mod_cast hv i))
      calc
        _ ≤ ∫⁻ _z, ∏ i, ENNReal.ofReal ((Real.sqrt (1-2*t i))⁻¹) ∂ν := lintegral_mono hns
        _ = _ := by simp
  have haff := diagonal_affinity_bound P Q oneSided v (C/c) hv hvup U hU hQ htarget
  apply haff.trans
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

theorem single_gaussian_affinity_bound_proof :
    ∀ (c C : ℝ), 0 < c → 0 < C →
      ∃ c' : ℝ, 0 < c' ∧ SingleGaussianAffinityBound c C c' := by
  intro c C hc hC
  refine ⟨1/(4*(1+C/c)^2*(C^2*(C/c)^2)),by positivity,?_⟩
  intro ell B₀ B₁ h₀ h₁ hb₀ hb₁
  have h₀' := spectral_posDef B₀ h₀ c C hc hb₀
  have h₁' := spectral_posDef B₁ h₁ c C hc hb₁
  haveI : IsProbabilityMeasure (gaussianWithPrecision B₀) := by unfold gaussianWithPrecision; infer_instance
  simpa using precision_affinity_common false B₀ B₁ c C hc hC h₀' h₁' hb₀ hb₁
    (gaussianWithPrecision B₀) rfl

theorem gaussian_mixture_affinity_bound_proof :
    ∀ (c C : ℝ), 0 < c → 0 < C →
      ∃ c' : ℝ, 0 < c' ∧ GaussianMixtureAffinityBound c C c' := by
  intro c C hc hC
  refine ⟨1/(4*(1+C/c)^2*(C^2*(C/c)^2)),by positivity,?_⟩
  intro ell B₀ B₁ h₀ h₁ hb₀ hb₁ μ hm
  have h₀' := spectral_posDef B₀ h₀ c C hc hb₀
  have h₁' := spectral_posDef B₁ h₁ c C hc hb₁
  haveI := hm.1
  simpa using precision_affinity_common true B₀ B₁ c C hc hC h₀' h₁' hb₀ hb₁ μ hm

end RieszChaos.Proofs

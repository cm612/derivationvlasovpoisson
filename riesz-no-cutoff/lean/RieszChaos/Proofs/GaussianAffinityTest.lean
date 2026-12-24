module

public import RieszChaos.Information.PosteriorDefs
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic

@[expose] public section

namespace RieszChaos.Proofs
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

/-- Hellinger affinity bounded by a pair of opposite exponential moments. -/
theorem affinity_exponential_test {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : Ω → ℝ) (hφ : Measurable φ) :
    measureAffinity P Q ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂P)^((1:ℝ)/2) *
      (∫⁻ x, ENNReal.ofReal (Real.exp (-φ x)) ∂Q)^((1:ℝ)/2) := by
  let lam := P+Q
  let f := fun x => P.rnDeriv lam x * ENNReal.ofReal (Real.exp (φ x))
  let g := fun x => Q.rnDeriv lam x * ENNReal.ofReal (Real.exp (-φ x))
  have hf : Measurable f := (Measure.measurable_rnDeriv P lam).mul (ENNReal.measurable_ofReal.comp (hφ.exp))
  have hg : Measurable g := (Measure.measurable_rnDeriv Q lam).mul (ENNReal.measurable_ofReal.comp (hφ.neg.exp))
  have hfp : (∫⁻ x, f x ∂lam) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂P :=
    lintegral_rnDeriv_mul (Measure.AbsolutelyContinuous.rfl.add_right Q) (ENNReal.measurable_ofReal.comp hφ.exp).aemeasurable
  have hgq : (∫⁻ x, g x ∂lam) = ∫⁻ x, ENNReal.ofReal (Real.exp (-φ x)) ∂Q :=
    lintegral_rnDeriv_mul (Measure.AbsolutelyContinuous.rfl.add_right' P) (ENNReal.measurable_ofReal.comp hφ.neg.exp).aemeasurable
  rw [←hfp,←hgq,measureAffinity_eq_rpow_lintegral]
  have he (x : Ω) : f x^((1:ℝ)/2)*g x^((1:ℝ)/2) =
      (P.rnDeriv lam x)^((1:ℝ)/2)*(Q.rnDeriv lam x)^((1:ℝ)/2) := by
    dsimp [f,g]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2)]
    have h : ENNReal.ofReal (Real.exp (φ x))^((1:ℝ)/2) *
        ENNReal.ofReal (Real.exp (-φ x))^((1:ℝ)/2) = 1 := by
      rw [←ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
      simp
    calc
      _ = (P.rnDeriv lam x)^((1:ℝ)/2)*(Q.rnDeriv lam x)^((1:ℝ)/2)*
          (ENNReal.ofReal (Real.exp (φ x))^((1:ℝ)/2)*ENNReal.ofReal (Real.exp (-φ x))^((1:ℝ)/2)) := by ac_rfl
      _ = _ := by rw [h,mul_one]
  change (∫⁻ x, (P.rnDeriv lam x)^((1:ℝ)/2)*(Q.rnDeriv lam x)^((1:ℝ)/2) ∂lam) ≤ _
  simp_rw [←he]
  exact ENNReal.lintegral_mul_norm_pow_le hf.aemeasurable hg.aemeasurable
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2+1/2=1)

theorem gaussian_quadratic_moment (m : ℝ) (v : ℝ≥0) (t : ℝ)
    (hv : 0<v) (ht : 0<1-2*t*(v:ℝ)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t*x^2)) ∂gaussianReal m v) =
      ENNReal.ofReal (Real.exp (t*m^2/(1-2*t*v))/Real.sqrt (1-2*t*v)) := by
  let a := 1-2*t*(v:ℝ)
  let w : ℝ≥0 := (v:ℝ).toNNReal / a.toNNReal
  have ha : 0<a := ht
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  have hw : (w:ℝ) = (v:ℝ)/a := by simp [w,Real.coe_toNNReal _ ha.le]
  have hw0 : w≠0 := by
    have hwp : 0<(w:ℝ) := by rw [hw]; positivity
    exact ne_of_gt (by exact_mod_cast hwp)
  have hcs : 0 ≤ Real.exp (t*m^2/a)/Real.sqrt a := by positivity
  have hpdf (x : ℝ) :
      gaussianPDFReal m v x * Real.exp (t*x^2) =
      (Real.exp (t*m^2/a)/Real.sqrt a)*gaussianPDFReal (m/a) w x := by
    simp only [gaussianPDFReal,hw]
    have hroot : Real.sqrt (2*Real.pi*(v:ℝ)/a) =
      Real.sqrt (2*Real.pi*v) / Real.sqrt a := Real.sqrt_div (by positivity) _
    rw [show 2*Real.pi*((v:ℝ)/a) = 2*Real.pi*v/a by ring, hroot]
    have he : -(x-m)^2/(2*(v:ℝ))+t*x^2 =
        t*m^2/a + -(x-m/a)^2/(2*((v:ℝ)/a)) := by
      have ha0 : a ≠ 0 := ha.ne'
      have heq : a = 1-2*t*(v:ℝ) := rfl
      field_simp [ha0,hv'.ne',div_ne_zero hv'.ne' ha0]
      dsimp [a]
      ring
    rw [mul_assoc,←Real.exp_add,he,Real.exp_add]
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0<2*Real.pi*(v:ℝ)), Real.sqrt_ne_zero'.mpr ha]
  rw [gaussianReal_of_var_ne_zero _ hv.ne',lintegral_withDensity_eq_lintegral_mul volume
    (measurable_gaussianPDF _ _) (by fun_prop)]
  have hfun : (fun x => gaussianPDF m v x * ENNReal.ofReal (Real.exp (t*x^2))) =
      fun x => ENNReal.ofReal (Real.exp (t*m^2/a)/Real.sqrt a)*gaussianPDF (m/a) w x := by
    funext x
    rw [gaussianPDF,gaussianPDF,←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ←ENNReal.ofReal_mul hcs,hpdf]
  change (∫⁻ x, gaussianPDF m v x * ENNReal.ofReal (Real.exp (t*x^2))) = _
  rw [hfun,lintegral_const_mul _ (measurable_gaussianPDF _ _),lintegral_gaussianPDF_eq_one _ hw0,mul_one]


theorem gaussian_quadratic_integrable (m : ℝ) (v : ℝ≥0) (t : ℝ)
    (hv : 0<v) (ht : 0<1-2*t*(v:ℝ)) :
    Integrable (fun x => Real.exp (t*x^2)) (gaussianReal m v) := by
  refine ⟨(by fun_prop),?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp_rw [Real.eNorm_eq_ofReal_abs,abs_of_pos (Real.exp_pos _)]
  rw [gaussian_quadratic_moment m v t hv ht]
  exact ENNReal.ofReal_lt_top

theorem gaussian_pi_moment {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (v : ι → ℝ≥0) (t : ι → ℝ)
    (hv : ∀ i, 0<v i) (ht : ∀ i, 0<1-2*t i*(v i:ℝ)) :
    (∫⁻ x : ι → ℝ, ENNReal.ofReal (Real.exp (∑ i, t i*(x i)^2))
        ∂(Measure.pi (fun i => gaussianReal (m i) (v i)))) =
      ∏ i, ENNReal.ofReal (Real.exp (t i*(m i)^2/(1-2*t i*v i))/Real.sqrt (1-2*t i*v i)) := by
  classical
  simp_rw [Real.exp_sum]
  rw [←ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod
    (fun i => gaussian_quadratic_integrable (m i) (v i) (t i) (hv i) (ht i)))
    (ae_of_all _ (fun x => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)))]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => Real.exp (t i*x^2)),ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)]
  apply Finset.prod_congr rfl
  intro i _
  rw [ofReal_integral_eq_lintegral_ofReal (gaussian_quadratic_integrable (m i) (v i) (t i) (hv i) (ht i))
    (ae_of_all _ fun _ => (Real.exp_pos _).le),gaussian_quadratic_moment _ _ _ (hv i) (ht i)]

theorem gaussian_pi_moment_nonpos_shift {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (v : ι → ℝ≥0) (t : ι → ℝ)
    (hv : ∀ i, 0<v i) (ht : ∀ i, t i≤0) :
    (∫⁻ x : ι → ℝ, ENNReal.ofReal (Real.exp (∑ i, t i*(x i)^2))
        ∂(Measure.pi (fun i => gaussianReal (m i) (v i)))) ≤
      ∏ i, ENNReal.ofReal ((Real.sqrt (1-2*t i*v i))⁻¹) := by
  have hp (i : ι) : 0<1-2*t i*(v i:ℝ) := by
    have h := mul_nonpos_of_nonpos_of_nonneg (ht i) (show 0≤(v i:ℝ) by positivity)
    linarith
  rw [gaussian_pi_moment m v t hv hp]
  apply Finset.prod_le_prod'
  intro i _
  apply ENNReal.ofReal_le_ofReal
  rw [←one_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (ht i) (sq_nonneg _)) (hp i).le


def selectedGap (oneSided : Bool) (v : ℝ) : ℝ :=
  if oneSided then max (1-v) 0 else 1-v

noncomputable def diagonalTest (oneSided : Bool) (v : ℝ) : ℝ :=
  -selectedGap oneSided v/(4*v)

theorem diagonalTest_pos (oneSided : Bool) (v : ℝ) (hv : 0<v) :
    0<1-2*diagonalTest oneSided v ∧ 0<1+2*diagonalTest oneSided v*v := by
  by_cases h : oneSided=true
  · by_cases h' : v≤1
    · simp [diagonalTest,selectedGap,h,max_eq_left (by linarith : 0≤1-v)]
      constructor <;> field_simp <;> nlinarith
    · simp [diagonalTest,selectedGap,h,max_eq_right (by linarith : 1-v≤0)]
  · have hfalse : oneSided=false := by cases oneSided <;> simp_all
    simp [diagonalTest,selectedGap,hfalse]
    constructor <;> field_simp <;> nlinarith

theorem diagonal_scalar_bound (oneSided : Bool) (v M : ℝ) (hv : 0<v) (hM : v≤M) :
    ENNReal.ofReal ((Real.sqrt (1-2*diagonalTest oneSided v))⁻¹)^((1:ℝ)/2) *
      ENNReal.ofReal ((Real.sqrt (1+2*diagonalTest oneSided v*v))⁻¹)^((1:ℝ)/2) ≤
      ENNReal.ofReal (Real.exp (-(selectedGap oneSided v)^2/(4*(1+M)^2))) := by
  have hp := diagonalTest_pos oneSided v hv
  have h1 : 0< (Real.sqrt (1-2*diagonalTest oneSided v))⁻¹ := inv_pos.mpr (Real.sqrt_pos_of_pos hp.1)
  have h2 : 0< (Real.sqrt (1+2*diagonalTest oneSided v*v))⁻¹ := inv_pos.mpr (Real.sqrt_pos_of_pos hp.2)
  rw [ENNReal.ofReal_rpow_of_nonneg h1.le (by norm_num : (0:ℝ)≤1/2),
      ENNReal.ofReal_rpow_of_nonneg h2.le (by norm_num : (0:ℝ)≤1/2),
      ←ENNReal.ofReal_mul (Real.rpow_nonneg h1.le _)]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_exp,Real.log_mul (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h2 _).ne',
    Real.log_rpow h1,Real.log_rpow h2,Real.log_inv,Real.log_inv,
    Real.log_sqrt hp.1.le,Real.log_sqrt hp.2.le]
  have he : (1-2*diagonalTest oneSided v)*(1+2*diagonalTest oneSided v*v) =
      1+(selectedGap oneSided v)^2/(4*v) := by
    by_cases h : oneSided=true
    · by_cases h' : v≤1
      · simp [diagonalTest,selectedGap,h,max_eq_left (by linarith : 0≤1-v)]
        field_simp; ring
      · simp [diagonalTest,selectedGap,h,max_eq_right (by linarith : 1-v≤0)]
    · have hfalse : oneSided=false := by cases oneSided <;> simp_all
      simp [diagonalTest,selectedGap,hfalse]
      field_simp; ring
  have hlog : Real.log (1-2*diagonalTest oneSided v)+Real.log (1+2*diagonalTest oneSided v*v) ≥
      (selectedGap oneSided v)^2/(1+M)^2 := by
    rw [←Real.log_mul hp.1.ne' hp.2.ne',he]
    let X := (selectedGap oneSided v)^2/(4*v)
    have hX : 0≤X := by positivity
    have hX1 : 0<1+X := by positivity
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hX1)
    rw [Real.log_inv] at hl
    have hh : X/(1+X)≤Real.log (1+X) := by
      have H : X/(1+X)=1-(1+X)⁻¹ := by field_simp; ring
      rw [H]; linarith
    apply le_trans _ hh
    have hfrac : X/(1+X) = (selectedGap oneSided v)^2/(4*v+(selectedGap oneSided v)^2) := by
      dsimp [X]; field_simp
    rw [hfrac]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    have hgap : (selectedGap oneSided v)^2 ≤ (1-v)^2 := by
      cases oneSided
      · simp [selectedGap]
      · by_cases h : v≤1
        · simp [selectedGap,max_eq_left (by linarith : 0≤1-v)]
        · simp [selectedGap,max_eq_right (by linarith : 1-v≤0),sq_nonneg]
    have hM' : (1+v)^2≤(1+M)^2 := by gcongr
    nlinarith only [hgap,hM']
  have hlog' := mul_le_mul_of_nonneg_left hlog (by norm_num : 0≤(1:ℝ)/4)
  have hM0 : 1+M≠0 := by linarith
  rw [show -(selectedGap oneSided v)^2/(4*(1+M)^2) = -(1/4*((selectedGap oneSided v)^2/(1+M)^2)) by field_simp <;> ring]
  linarith only [hlog']

/-- Abstract diagonal comparison; the first moment is supplied by the centred or
translate-mixture law, the second by the centred variance-v product. -/
theorem diagonal_affinity_bound {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (oneSided : Bool) (v : ι → ℝ≥0) (M : ℝ)
    (hv : ∀ i, 0<v i) (hM : ∀ i, (v i:ℝ)≤M)
    (U : Ω → ι → ℝ) (hU : Measurable U)
    (hQ : Q.map U = Measure.pi (fun i => gaussianReal 0 (v i)))
    (hP : (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, diagonalTest oneSided (v i)*(U x i)^2)) ∂P) ≤
      ∏ i, ENNReal.ofReal ((Real.sqrt (1-2*diagonalTest oneSided (v i)))⁻¹)) :
    measureAffinity P Q ≤ ENNReal.ofReal (Real.exp
      (-(∑ i, (selectedGap oneSided (v i))^2)/(4*(1+M)^2))) := by
  classical
  let t := fun i => diagonalTest oneSided (v i)
  let φ := fun x => ∑ i, t i*(U x i)^2
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  have hp (i : ι) : 0<1-2*(-t i)*(v i:ℝ) := by
    have h := (diagonalTest_pos oneSided (v i) (by exact_mod_cast hv i)).2
    dsimp [t]; linarith
  have htQ : (∫⁻ x, ENNReal.ofReal (Real.exp (-φ x)) ∂Q) =
        ∏ i, ENNReal.ofReal ((Real.sqrt (1+2*t i*(v i:ℝ)))⁻¹) := by
    have he : (fun x => ENNReal.ofReal (Real.exp (-φ x))) =
        fun x => ENNReal.ofReal (Real.exp (∑ i, (-t i)*(U x i)^2)) := by
      funext x
      dsimp [φ]
      rw [←Finset.sum_neg_distrib]
      simp [neg_mul]
    rw [he,←lintegral_map (f := fun x : ι → ℝ => ENNReal.ofReal (Real.exp (∑ i, (-t i)*(x i)^2))) (by fun_prop) hU,hQ,
      gaussian_pi_moment (fun _ => 0) v (fun i => -t i) hv hp]
    simp [neg_mul,one_div]
  apply (affinity_exponential_test P Q φ hφ).trans
  rw [htQ]
  apply le_trans (b := (∏ i, ENNReal.ofReal ((Real.sqrt (1-2*t i))⁻¹))^((1:ℝ)/2)*
    (∏ i, ENNReal.ofReal ((Real.sqrt (1+2*t i*(v i:ℝ)))⁻¹))^((1:ℝ)/2))
  · gcongr
  have hA (i : ι) : ENNReal.ofReal ((Real.sqrt (1-2*t i))⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hB (i : ι) : ENNReal.ofReal ((Real.sqrt (1+2*t i*(v i:ℝ)))⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top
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

end RieszChaos.Proofs

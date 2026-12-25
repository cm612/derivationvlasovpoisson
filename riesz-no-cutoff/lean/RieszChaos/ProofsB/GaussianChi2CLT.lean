module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import RieszChaos.ProofsB.GaussianQuadraticTail
public import RieszChaos.ProofsB.GaussianMatrixTail

@[expose] public section

open MeasureTheory ProbabilityTheory Complex Filter Real
open scoped RealInnerProductSpace NNReal Topology

namespace RieszChaos.ProofsB

noncomputable section

lemma integral_cexp_mul_sq_gaussianReal (w : ℝ) :
    (∫ x : ℝ, cexp ((w : ℂ) * (x : ℂ) ^ 2 * I) ∂(gaussianReal 0 1)) =
      (π / ((1 / 2 : ℂ) - (w : ℂ) * I)) ^ (1 / 2 : ℂ) *
        (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hfun : ∀ x : ℝ, gaussianPDFReal 0 1 x • cexp ((w : ℂ) * (x : ℂ) ^ 2 * I) =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        cexp ((-(((1 / 2 : ℂ) - (w : ℂ) * I))) * (x : ℂ) ^ 2) := by
    intro x
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero, Complex.real_smul]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hfun]
  rw [integral_const_mul]
  have hb : (-(((1 / 2 : ℂ) - (w : ℂ) * I))).re < 0 := by
    simp
  have h := integral_cexp_quadratic (b := -(((1 / 2 : ℂ) - (w : ℂ) * I))) (c := 0) (d := 0) hb
  have h' : (∫ a : ℝ, cexp ((-(((1 / 2 : ℂ) - (w : ℂ) * I))) * (a : ℂ) ^ 2)) =
      (π / ((1 / 2 : ℂ) - (w : ℂ) * I)) ^ (1 / 2 : ℂ) := by
    simpa [neg_neg] using h
  rw [h']
  ring

noncomputable def psiOne (z : ℝ) : ℂ :=
  cexp (-(z : ℂ) * I) * (π / ((1 / 2 : ℂ) - (z : ℂ) * I)) ^ (1 / 2 : ℂ) *
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹

lemma u_mem_slitPlane (z : ℝ) : (1 - 2 * (z : ℂ) * I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  simp

lemma u_ne_zero (z : ℝ) : (1 - 2 * (z : ℂ) * I) ≠ 0 := by
  intro h
  have hmem := u_mem_slitPlane z
  rw [h] at hmem
  exact Complex.slitPlane_ne_zero hmem rfl

lemma psiOne_eq_exp (z : ℝ) :
    psiOne z = cexp (-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I)) := by
  let u : ℂ := 1 - 2 * (z : ℂ) * I
  have hu_mem : u ∈ Complex.slitPlane := u_mem_slitPlane z
  have hu_ne : u ≠ 0 := u_ne_zero z
  have hden : ((1 / 2 : ℂ) - (z : ℂ) * I) ≠ 0 := by
    intro h
    apply hu_ne
    have : (2 : ℂ) * ((1 / 2 : ℂ) - (z : ℂ) * I) = 0 := by rw [h, mul_zero]
    have h2 : (2 : ℂ) * ((1 / 2 : ℂ) - (z : ℂ) * I) = u := by
      simp [u]; ring
    rw [h2] at this
    exact this
  have hdiv : π / ((1 / 2 : ℂ) - (z : ℂ) * I) = ((2 * Real.pi : ℝ) : ℂ) * u⁻¹ := by
    have h2 : (2 : ℂ) * ((1 / 2 : ℂ) - (z : ℂ) * I) = u := by
      simp [u]; ring
    have h1 : ((1 / 2 : ℂ) - (z : ℂ) * I) = u * (2 : ℂ)⁻¹ := by
      rw [← h2]; ring
    rw [h1]
    rw [show (π : ℂ) = ((Real.pi : ℝ) : ℂ) by rfl]
    have hpit : (((2 * Real.pi : ℝ) : ℂ)) = 2 * (Real.pi : ℂ) := by push_cast; ring
    rw [hpit]
    field_simp [hu_ne]
  have hsqrt2pi : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      (((2 * Real.pi : ℝ) : ℂ)) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow]
    simpa using (Complex.ofReal_cpow (x := 2 * Real.pi) (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (1 / 2 : ℝ))
  rw [psiOne, hdiv, Complex.ofReal_mul_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) u⁻¹ (1 / 2 : ℂ)]
  rw [← hsqrt2pi]
  have hsqrt_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 2 * Real.pi))
  rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hu_ne), Complex.log_inv u (Complex.slitPlane_arg_ne_pi hu_mem)]
  calc cexp (-(z : ℂ) * I) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          cexp (-Complex.log u * (1 / 2))) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ))⁻¹
      = cexp (-(z : ℂ) * I) * cexp (-Complex.log u * (1 / 2)) *
          ((((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ))⁻¹) := by
          ring
    _ = cexp (-(z : ℂ) * I) * cexp (-Complex.log u * (1 / 2)) := by
          rw [mul_inv_cancel₀ hsqrt_ne, mul_one]
    _ = cexp (-(z : ℂ) * I + (-Complex.log u * (1 / 2))) := by
          rw [← Complex.exp_add]
    _ = cexp (-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I)) := by
          congr 1
          simp only [u]
          ring

end
end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

noncomputable section

lemma psiOne_norm_le_one (z : ℝ) : ‖psiOne z‖ ≤ 1 := by
  rw [psiOne_eq_exp, Complex.norm_exp]
  let u : ℂ := 1 - 2 * (z : ℂ) * I
  have hre_eq : (-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log u).re =
      -(1 / 2 : ℝ) * Real.log ‖u‖ := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.log_re]
    norm_num
  have hu : u ∈ Complex.slitPlane := u_mem_slitPlane z
  have hnormsq : ‖u‖ ^ 2 = 1 + 4 * z ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [u, Complex.normSq_apply]
    ring
  have hnorm_ge : 1 ≤ ‖u‖ := by
    have hsq : 1 ≤ ‖u‖ ^ 2 := by
      rw [hnormsq]; nlinarith [sq_nonneg z]
    nlinarith [norm_nonneg u]
  have hlog : 0 ≤ Real.log ‖u‖ := Real.log_nonneg hnorm_ge
  have hre : (-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I)).re ≤ 0 := by
    rw [show (1 - 2 * (z : ℂ) * I) = u from rfl, hre_eq]
    linarith
  calc Real.exp (-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I)).re
      ≤ Real.exp 0 := Real.exp_le_exp.mpr hre
    _ = 1 := Real.exp_zero

lemma norm_exp_neg_sq_real_le_one (z : ℝ) : ‖cexp (-(z : ℂ) ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have h : (-(z : ℂ) ^ 2).re = -(z ^ 2) := by
    simp [Complex.mul_re, pow_two]
  rw [h, Real.exp_le_one_iff]
  nlinarith [sq_nonneg z]

lemma logTaylor_three (y : ℂ) : Complex.logTaylor 3 y = y - y ^ 2 / 2 := by
  simp [Complex.logTaylor, Finset.sum_range_succ]
  ring

lemma psiOne_sub_exp_bound (z : ℝ) (hz : |z| ≤ 1 / 4) :
    ‖psiOne z - cexp (-(z : ℂ) ^ 2)‖ ≤ 16 * |z| ^ 3 := by
  let y : ℂ := -2 * (z : ℂ) * I
  have hy_eq : (1 : ℂ) + y = 1 - 2 * (z : ℂ) * I := by simp [y]; ring
  have hy_norm : ‖y‖ = 2 * |z| := by
    unfold y
    rw [norm_mul, norm_mul, Complex.norm_I]
    simp [Real.norm_eq_abs]
  have hy_lt1 : ‖y‖ < 1 := by
    rw [hy_norm]; linarith
  have hlog0 := Complex.norm_log_sub_logTaylor_le 2 (z := y) hy_lt1
  have hlog : ‖Complex.log (1 + y) - Complex.logTaylor 3 y‖ ≤
      ‖y‖ ^ 3 * (1 - ‖y‖)⁻¹ / 3 := by
    have h := hlog0
    norm_num at h
    exact h
  rw [logTaylor_three] at hlog
  have hkey : -(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I) + (z : ℂ) ^ 2 =
      -(1 / 2 : ℂ) * (Complex.log (1 + y) - (y - y ^ 2 / 2)) := by
    rw [← hy_eq]
    simp only [y, pow_two]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hrem_norm : ‖(-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I) + (z : ℂ) ^ 2)‖ ≤
      (8 / 3 : ℝ) * |z| ^ 3 := by
    rw [hkey, norm_mul]
    have hhalf : ‖(-(1 / 2 : ℂ))‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    calc (1 / 2 : ℝ) * ‖Complex.log (1 + y) - (y - y ^ 2 / 2)‖
        ≤ (1 / 2 : ℝ) * (‖y‖ ^ 3 * (1 - ‖y‖)⁻¹ / 3) := by
          gcongr
      _ = (1 / 2 : ℝ) * ((2 * |z|) ^ 3 * (1 - 2 * |z|)⁻¹ / 3) := by rw [hy_norm]
      _ ≤ (1 / 2 : ℝ) * ((2 * |z|) ^ 3 * (1 / 2 : ℝ)⁻¹ / 3) := by
          have hden : (0 : ℝ) < 1 - 2 * |z| := by linarith
          have hinv : (1 - 2 * |z|)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ hden (by norm_num)]
            linarith
          have hnonneg : (0 : ℝ) ≤ (2 * |z|) ^ 3 / 3 := by positivity
          have hstep := mul_le_mul_of_nonneg_left hinv hnonneg
          calc (1 / 2 : ℝ) * ((2 * |z|) ^ 3 * (1 - 2 * |z|)⁻¹ / 3)
              = (1 / 2 : ℝ) * ((2 * |z|) ^ 3 / 3 * (1 - 2 * |z|)⁻¹) := by ring
            _ ≤ (1 / 2 : ℝ) * ((2 * |z|) ^ 3 / 3 * 2) := by
                exact mul_le_mul_of_nonneg_left hstep (by norm_num)
            _ = (1 / 2 : ℝ) * ((2 * |z|) ^ 3 * (1 / 2 : ℝ)⁻¹ / 3) := by
                norm_num
                ring
      _ = (8 / 3 : ℝ) * |z| ^ 3 := by
          have hz3 : 0 ≤ |z| ^ 3 := pow_nonneg (abs_nonneg z) 3
          field_simp
          ring
  have hrem_le1 : ‖-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I) + (z : ℂ) ^ 2‖ ≤ 1 := by
    refine hrem_norm.trans ?_
    have hz3 : |z| ^ 3 ≤ 1 / 64 := by
      have h1 : |z| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg z) hz 2
        simpa using this
      have h2 : |z| ^ 3 = |z| ^ 2 * |z| := by ring
      rw [h2]
      nlinarith [abs_nonneg z]
    nlinarith
  rw [psiOne_eq_exp]
  have hdiff : cexp (-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I)) -
      cexp (-(z : ℂ) ^ 2) =
      cexp (-(z : ℂ) ^ 2) *
        (cexp (-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I) + (z : ℂ) ^ 2) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    ring
  rw [hdiff, norm_mul]
  have h1 : ‖cexp (-(z : ℂ) ^ 2)‖ ≤ 1 := norm_exp_neg_sq_real_le_one z
  have h2 : ‖cexp (-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I) + (z : ℂ) ^ 2) - 1‖ ≤
      2 * ‖-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I) + (z : ℂ) ^ 2‖ :=
    Complex.norm_exp_sub_one_le hrem_le1
  calc ‖cexp (-(z : ℂ) ^ 2)‖ *
        ‖cexp (-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I) + (z : ℂ) ^ 2) - 1‖
      ≤ 1 * (2 * ‖-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I) + (z : ℂ) ^ 2‖) := by
        exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = 2 * ‖-(z : ℂ) * I - (1 / 2 : ℂ) * Complex.log (1 - 2 * (z : ℂ) * I) + (z : ℂ) ^ 2‖ := by ring
    _ ≤ 2 * ((8 / 3 : ℝ) * |z| ^ 3) := by linarith [hrem_norm]
    _ ≤ 16 * |z| ^ 3 := by linarith [pow_nonneg (abs_nonneg z) 3]

end
end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

noncomputable section

lemma charFun_map_real {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → ℝ}
    (hY : AEMeasurable Y μ) (t : ℝ) :
    charFun (μ.map Y) t = ∫ x : α, cexp (((t * Y x : ℝ) : ℂ) * I) ∂μ := by
  rw [charFun_apply_real, integral_map hY (by fun_prop)]
  congr 1
  ext x
  simp [mul_comm]

lemma charFun_chi2_shift (a t : ℝ) :
    charFun ((gaussianReal 0 1).map (fun x : ℝ => a * (x ^ 2 - 1))) t =
      psiOne (t * a) := by
  rw [charFun_map_real (by fun_prop) t]
  have hsplit : ∀ x : ℝ, cexp (((t * (a * (x ^ 2 - 1)) : ℝ) : ℂ) * I) =
      cexp ((-(t * a : ℝ) : ℂ) * I) * cexp (((t * a : ℝ) : ℂ) * (x : ℂ) ^ 2 * I) := by
    intro x
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hsplit]
  rw [integral_const_mul]
  rw [integral_cexp_mul_sq_gaussianReal (t * a)]
  simp only [psiOne]
  ring

def chi2Quad {l : ℕ} (a : Fin l → ℝ) (x : Fin l → ℝ) : ℝ :=
  ∑ i : Fin l, a i * (x i ^ 2 - 1)

lemma measurable_chi2Quad {l : ℕ} (a : Fin l → ℝ) : Measurable (chi2Quad a) := by
  unfold chi2Quad
  refine Finset.measurable_sum _ fun i _ => ?_
  exact measurable_const.mul ((measurable_pi_apply i).pow_const 2 |>.sub measurable_const)

lemma charFun_chi2Quad {l : ℕ} (a : Fin l → ℝ) (t : ℝ) :
    charFun ((stdNormalPi l).map (chi2Quad a)) t =
      ∏ i : Fin l, psiOne (t * a i) := by
  have hmeas : AEMeasurable (chi2Quad a) (stdNormalPi l) := by
    have hm : Measurable (chi2Quad a) := by
      unfold chi2Quad
      refine Finset.measurable_sum _ fun i _ => ?_
      exact measurable_const.mul ((measurable_pi_apply i).pow_const 2 |>.sub measurable_const)
    exact hm.aemeasurable
  rw [charFun_map_real hmeas t]
  have hfun : (fun x : Fin l → ℝ => cexp (((t * chi2Quad a x : ℝ) : ℂ) * I)) =
      fun x : Fin l → ℝ => ∏ i : Fin l,
        cexp (((t * (a i * (x i ^ 2 - 1)) : ℝ) : ℂ) * I) := by
    funext x
    unfold chi2Quad
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hfun]
  unfold stdNormalPi
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin l => gaussianReal 0 1)
    (f := fun i y => cexp (((t * (a i * (y ^ 2 - 1)) : ℝ) : ℂ) * I))]
  apply Finset.prod_congr rfl
  intro i _
  have h := charFun_chi2_shift (a i) t
  rw [charFun_map_real (by fun_prop) t] at h
  exact h

end
end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

noncomputable section

lemma norm_prod_sub_prod_le_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  revert a b
  refine Finset.induction_on s ?_ ?_
  · intro a b ha hb
    simp
  · intro x t hx ih a b ha hb
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have haS : ∀ i ∈ t, ‖a i‖ ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hbS : ∀ i ∈ t, ‖b i‖ ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hax := ha x (Finset.mem_insert_self x t)
    have hbx := hb x (Finset.mem_insert_self x t)
    have hAS : ‖∏ i ∈ t, a i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i hi => haS i hi)
    have hih := ih a b haS hbS
    calc ‖a x * ∏ i ∈ t, a i - b x * ∏ i ∈ t, b i‖
        = ‖(a x - b x) * ∏ i ∈ t, a i + b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i)‖ := by
            congr 1; ring
      _ ≤ ‖(a x - b x) * ∏ i ∈ t, a i‖ + ‖b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i)‖ := norm_add_le _ _
      _ = ‖a x - b x‖ * ‖∏ i ∈ t, a i‖ + ‖b x‖ * ‖∏ i ∈ t, a i - ∏ i ∈ t, b i‖ := by
            rw [norm_mul, norm_mul]
      _ ≤ ‖a x - b x‖ * 1 + 1 * (∑ i ∈ t, ‖a i - b i‖) := by
            have h1 : ‖a x - b x‖ * ‖∏ i ∈ t, a i‖ ≤ ‖a x - b x‖ * 1 :=
              mul_le_mul_of_nonneg_left hAS (norm_nonneg _)
            have h2 : ‖b x‖ * ‖∏ i ∈ t, a i - ∏ i ∈ t, b i‖ ≤
                1 * (∑ i ∈ t, ‖a i - b i‖) :=
              (mul_le_mul_of_nonneg_right hbx (norm_nonneg _)).trans
                (mul_le_mul_of_nonneg_left hih (by norm_num))
            exact add_le_add h1 h2
      _ = ‖a x - b x‖ + ∑ i ∈ t, ‖a i - b i‖ := by ring

lemma norm_prod_psiOne_sub_exp {l : ℕ} (t δ s2 : ℝ) (z : Fin l → ℝ)
    (hsum : ∑ i : Fin l, z i ^ 2 = s2) (hδ : ∀ i : Fin l, |z i| ≤ δ)
    (htδ : |t| * δ ≤ 1 / 4) :
    ‖(∏ i : Fin l, psiOne (t * z i)) - cexp (-((t : ℂ) ^ 2) * (s2 : ℂ))‖ ≤
      16 * |t| ^ 3 * δ * s2 := by
  have hb : (∏ i : Fin l, cexp (-((t * z i : ℂ) ^ 2))) = cexp (-((t : ℂ) ^ 2) * (s2 : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    have h1 : ∀ i : Fin l, -((t * z i : ℂ) ^ 2) = -((t : ℂ) ^ 2) * (z i : ℂ) ^ 2 := by
      intro i; ring
    simp_rw [h1]
    rw [← Finset.mul_sum]
    have hsumC : (∑ i : Fin l, (z i : ℂ) ^ 2) = (s2 : ℂ) := by
      have h := congrArg (fun r : ℝ => (r : ℂ)) hsum
      simp only [Complex.ofReal_sum, Complex.ofReal_pow] at h
      exact h
    rw [hsumC]
  rw [← hb]
  have hprod_le := norm_prod_sub_prod_le_finset Finset.univ
    (fun i : Fin l => psiOne (t * z i)) (fun i : Fin l => cexp (-((t * z i : ℂ) ^ 2)))
    (fun i _ => psiOne_norm_le_one _)
    (fun i _ => by
      simpa [Complex.ofReal_mul] using norm_exp_neg_sq_real_le_one (t * z i))
  refine hprod_le.trans ?_
  have hterm : ∀ i : Fin l, ‖psiOne (t * z i) - cexp (-((t * z i : ℂ) ^ 2))‖ ≤
      16 * |t * z i| ^ 3 := by
    intro i
    have hle : |t * z i| ≤ 1 / 4 := by
      calc |t * z i| = |t| * |z i| := abs_mul t (z i)
        _ ≤ |t| * δ := mul_le_mul_of_nonneg_left (hδ i) (abs_nonneg t)
        _ ≤ 1 / 4 := htδ
    have h := psiOne_sub_exp_bound (t * z i) hle
    simpa using h
  calc ∑ i : Fin l, ‖psiOne (t * z i) - cexp (-((t * z i : ℂ) ^ 2))‖
      ≤ ∑ i : Fin l, 16 * |t * z i| ^ 3 := Finset.sum_le_sum fun i _ => hterm i
    _ = 16 * |t| ^ 3 * ∑ i : Fin l, |z i| ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, mul_pow]; ring
    _ ≤ 16 * |t| ^ 3 * (δ * ∑ i : Fin l, z i ^ 2) := by
        have hsum_le : (∑ i : Fin l, |z i| ^ 3) ≤ δ * ∑ i : Fin l, (z i) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i _
          calc |z i| ^ 3 = |z i| * |z i| ^ 2 := by ring
            _ = |z i| * (z i) ^ 2 := by rw [sq_abs]
            _ ≤ δ * (z i) ^ 2 := mul_le_mul_of_nonneg_right (hδ i) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 16 * |t| ^ 3 * δ * s2 := by rw [hsum]; ring

lemma chi2_charFun_tendsto
    (l : ℕ → ℕ) (z : ∀ N : ℕ, Fin (l N) → ℝ)
    (hs2 : Tendsto (fun N : ℕ => ∑ i : Fin (l N), (z N i) ^ 2) atTop (𝓝 (1 / 2)))
    (hmax : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ i : Fin (l N), |z N i| ≤ δ)
    (t : ℝ) :
    Tendsto (fun N : ℕ => ∏ i : Fin (l N), psiOne (t * z N i)) atTop
      (𝓝 (cexp (-((t : ℂ) ^ 2) * ((1 / 2 : ℝ) : ℂ)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- eventual upper bound s2 ≤ 1 and closeness of the exponential term
  have hs2_le : ∀ᶠ N : ℕ in atTop, (∑ i : Fin (l N), (z N i) ^ 2) ≤ 1 := by
    have := (tendsto_order.mp hs2).2 1 (by norm_num)
    exact this.mono fun N hN => hN.le
  have hexp_tend : Tendsto (fun N : ℕ =>
      cexp (-((t : ℂ) ^ 2) * (((∑ i : Fin (l N), (z N i) ^ 2 : ℝ) : ℂ)))) atTop
      (𝓝 (cexp (-((t : ℂ) ^ 2) * ((1 / 2 : ℝ) : ℂ)))) := by
    have harg : Tendsto (fun N : ℕ => -((t : ℂ) ^ 2) * (((∑ i : Fin (l N), (z N i) ^ 2 : ℝ) : ℂ)))
        atTop (𝓝 (-((t : ℂ) ^ 2) * ((1 / 2 : ℝ) : ℂ))) := by
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hs2)
    exact Complex.continuous_exp.continuousAt.tendsto.comp harg
  have hexp_close : ∀ᶠ N : ℕ in atTop,
      ‖cexp (-((t : ℂ) ^ 2) * (((∑ i : Fin (l N), (z N i) ^ 2 : ℝ) : ℂ))) -
        cexp (-((t : ℂ) ^ 2) * ((1 / 2 : ℝ) : ℂ))‖ < ε / 2 := by
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hexp_tend (ε / 2) (by positivity)
    exact Filter.eventually_atTop.mpr ⟨N0, fun N hN => by simpa [dist_eq_norm] using hN0 N hN⟩
  let δ : ℝ := min (1 / (4 * (|t| + 1))) (ε / (32 * (|t| ^ 3 + 1)))
  have hδpos : 0 < δ := by
    apply lt_min
    · positivity
    · positivity
  have hδ1 : |t| * δ ≤ 1 / 4 := by
    have hle : δ ≤ 1 / (4 * (|t| + 1)) := min_le_left _ _
    have ht : 0 ≤ |t| := abs_nonneg t
    calc |t| * δ ≤ |t| * (1 / (4 * (|t| + 1))) := mul_le_mul_of_nonneg_left hle ht
      _ ≤ 1 / 4 := by
        rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (|t| + 1))]
        nlinarith [abs_nonneg t]
  have hδ2 : 16 * |t| ^ 3 * δ * 1 ≤ ε / 2 := by
    have hle : δ ≤ ε / (32 * (|t| ^ 3 + 1)) := min_le_right _ _
    have ht3 : 0 ≤ |t| ^ 3 := pow_nonneg (abs_nonneg t) 3
    have hden : 0 < 32 * (|t| ^ 3 + 1) := by positivity
    have hstep : 16 * |t| ^ 3 * δ ≤ 16 * |t| ^ 3 * (ε / (32 * (|t| ^ 3 + 1))) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    calc 16 * |t| ^ 3 * δ * 1 = 16 * |t| ^ 3 * δ := by ring
      _ ≤ 16 * |t| ^ 3 * (ε / (32 * (|t| ^ 3 + 1))) := hstep
      _ = (ε / 2) * (|t| ^ 3 / (|t| ^ 3 + 1)) := by
          field_simp
          ring
      _ ≤ (ε / 2) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one (by positivity)]
          linarith
      _ = ε / 2 := by ring
  have hev : ∀ᶠ N : ℕ in atTop,
      dist (∏ i : Fin (l N), psiOne (t * z N i))
        (cexp (-((t : ℂ) ^ 2) * ((1 / 2 : ℝ) : ℂ))) < ε := by
    filter_upwards [hmax δ hδpos, hs2_le, hexp_close] with N hN hle hclose
    rw [dist_eq_norm]
    set s2 : ℝ := ∑ i : Fin (l N), (z N i) ^ 2 with hs2def
    have hprod := norm_prod_psiOne_sub_exp t δ s2 (z N) hs2def hN hδ1
    have hprod' : ‖(∏ i : Fin (l N), psiOne (t * z N i)) -
        cexp (-((t : ℂ) ^ 2) * (s2 : ℂ))‖ ≤ 16 * |t| ^ 3 * δ * 1 := by
      refine hprod.trans ?_
      have hnonneg : 0 ≤ 16 * |t| ^ 3 * δ := by positivity
      nlinarith
    calc ‖(∏ i : Fin (l N), psiOne (t * z N i)) -
          cexp (-((t : ℂ) ^ 2) * ((1 / 2 : ℝ) : ℂ))‖
        ≤ ‖(∏ i : Fin (l N), psiOne (t * z N i)) - cexp (-((t : ℂ) ^ 2) * (s2 : ℂ))‖ +
            ‖cexp (-((t : ℂ) ^ 2) * (s2 : ℂ)) -
              cexp (-((t : ℂ) ^ 2) * ((1 / 2 : ℝ) : ℂ))‖ := by
            calc ‖(∏ i : Fin (l N), psiOne (t * z N i)) -
                  cexp (-((t : ℂ) ^ 2) * ((1 / 2 : ℝ) : ℂ))‖
                = ‖((∏ i : Fin (l N), psiOne (t * z N i)) - cexp (-((t : ℂ) ^ 2) * (s2 : ℂ))) +
                    (cexp (-((t : ℂ) ^ 2) * (s2 : ℂ)) -
                      cexp (-((t : ℂ) ^ 2) * ((1 / 2 : ℝ) : ℂ)))‖ := by
                    congr 1; abel
              _ ≤ _ := norm_add_le _ _
      _ < ε := by
          have := hprod'
          have := hclose
          have hs2cast : ((s2 : ℝ) : ℂ) = ((∑ i : Fin (l N), (z N i) ^ 2 : ℝ) : ℂ) := by rw [hs2def]
          rw [hs2cast] at *
          linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N0, fun N hN => hN0 N hN⟩

lemma tendsto_real_Iic_of_tendsto_charFun
    {μ : ℕ → Measure ℝ} [∀ N, IsProbabilityMeasure (μ N)]
    {μ0 : Measure ℝ} [IsProbabilityMeasure μ0] [NullSingletonClass μ0]
    (hchar : ∀ t : ℝ, Tendsto (fun N => charFun (μ N) t) atTop (𝓝 (charFun μ0 t)))
    (x : ℝ) :
    Tendsto (fun N => (μ N).real (Set.Iic x)) atTop (𝓝 (μ0.real (Set.Iic x))) := by
  let ν : ℕ → ProbabilityMeasure ℝ := fun N => ⟨μ N, inferInstance⟩
  let ν0 : ProbabilityMeasure ℝ := ⟨μ0, inferInstance⟩
  have hweak : Tendsto ν atTop (𝓝 ν0) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    simpa [ν, ν0] using hchar t
  have hfront_enn : (ν0 : Measure ℝ) (frontier (Set.Iic x)) = 0 := by
    have hmono : μ0 (frontier (Set.Iic x)) ≤ μ0 {x} := measure_mono (frontier_Iic_subset x)
    have hsingle : μ0 {x} = 0 := measure_singleton x
    have hzero : μ0 (frontier (Set.Iic x)) = 0 :=
      le_antisymm (hmono.trans_eq hsingle) (by positivity)
    simp [ν0]
  have hfront : ν0 (frontier (Set.Iic x)) = 0 := by
    change ((ν0 : Measure ℝ) (frontier (Set.Iic x))).toNNReal = 0
    rw [hfront_enn]
    simp
  have hmeasure : Tendsto (fun N => ν N (Set.Iic x)) atTop
      (𝓝 (ν0 (Set.Iic x))) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
      (μ := ν0) (μs := ν) (E := Set.Iic x) hweak hfront
  have hreal : Tendsto (fun N => ((ν N : Measure ℝ).real (Set.Iic x))) atTop
      (𝓝 ((ν0 : Measure ℝ).real (Set.Iic x))) := by
    have hcoe := NNReal.tendsto_coe.mpr hmeasure
    simpa [ProbabilityMeasure.measureReal_eq_coe_coeFn] using hcoe
  simpa [ν, ν0] using hreal

/-- Triangular CLT for a weighted chi-square chaos with an arbitrary positive
normalisation `d N` and coefficient vector `a N`, under
`∑ (a N i)² / (d N)² → 1/2` and `max_i |a N i| / d N → 0`. -/
theorem chi2_charFun_triangular_CLT_gen
    (l : ℕ → ℕ) (a : ∀ N : ℕ, Fin (l N) → ℝ) (d : ℕ → ℝ)
    (hd : ∀ᶠ N : ℕ in atTop, 0 < d N)
    (hsum : Tendsto (fun N : ℕ =>
      (∑ i : Fin (l N), (a N i) ^ 2) / (d N) ^ 2) atTop (𝓝 (1 / 2)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ i : Fin (l N), |a N i| ≤ ε * d N) (t : ℝ) :
    Tendsto (fun N : ℕ =>
      charFun ((stdNormalPi (l N)).map (fun w : Fin (l N) → ℝ =>
        chi2Quad (a N) w / d N)) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
  classical
  let z : ∀ N : ℕ, Fin (l N) → ℝ := fun N i => a N i / d N
  have hzsum : Tendsto (fun N : ℕ => ∑ i : Fin (l N), (z N i) ^ 2) atTop (𝓝 (1 / 2)) := by
    refine hsum.congr' ?_
    filter_upwards [hd] with N hNd
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold z
    rw [div_pow]
  have hzmax : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      ∀ i : Fin (l N), |z N i| ≤ δ := by
    intro δ hδ
    filter_upwards [hmax δ hδ, hd] with N hN hNd
    intro i
    unfold z
    rw [abs_div, abs_of_pos hNd, div_le_iff₀ hNd]
    exact hN i
  have hμchar : Tendsto (fun N : ℕ =>
      charFun ((stdNormalPi (l N)).map (chi2Quad (z N))) t) atTop
      (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
    have htend := chi2_charFun_tendsto l z hzsum hzmax t
    have heq : ∀ N : ℕ,
        charFun ((stdNormalPi (l N)).map (chi2Quad (z N))) t =
          ∏ i : Fin (l N), psiOne (t * z N i) := fun N => charFun_chi2Quad (z N) t
    simp_rw [heq]
    simpa using htend
  have hmap : ∀ N : ℕ, (stdNormalPi (l N)).map (fun w : Fin (l N) → ℝ =>
      chi2Quad (a N) w / d N) =
      (stdNormalPi (l N)).map (chi2Quad (z N)) := by
    intro N
    congr 1
    funext w
    unfold chi2Quad z
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa [hmap] using hμchar

theorem chi2_triangular_CLT_gen
    (l : ℕ → ℕ) (a : ∀ N : ℕ, Fin (l N) → ℝ) (d : ℕ → ℝ)
    (hd : ∀ᶠ N : ℕ in atTop, 0 < d N)
    (hsum : Tendsto (fun N : ℕ =>
      (∑ i : Fin (l N), (a N i) ^ 2) / (d N) ^ 2) atTop (𝓝 (1 / 2)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ i : Fin (l N), |a N i| ≤ ε * d N) :
    ∀ x : ℝ, Tendsto (fun N : ℕ =>
      ((stdNormalPi (l N)).map (fun w : Fin (l N) → ℝ =>
        chi2Quad (a N) w / d N)).real (Set.Iic x))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  intro x
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hchar : ∀ t : ℝ, Tendsto (fun N : ℕ =>
      charFun ((stdNormalPi (l N)).map (fun w : Fin (l N) → ℝ =>
        chi2Quad (a N) w / d N)) t)
      atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
    intro t
    have h := chi2_charFun_triangular_CLT_gen l a d hd hsum hmax t
    have hval : cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)) = charFun (gaussianReal 0 1) t := by
      rw [charFun_gaussianReal]
      congr 1
      push_cast
      ring
    rwa [hval] at h
  exact tendsto_real_Iic_of_tendsto_charFun hchar x

end
end RieszChaos.ProofsB


namespace RieszChaos.ProofsB

noncomputable section

lemma euclidQuad_eigenbasis_eq_chi2Quad {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian) (x : Fin l → ℝ) :
    euclidQuad B (∑ i : Fin l, x i • hB.eigenvectorBasis i) =
      chi2Quad (fun i : Fin l => hB.eigenvalues i) x := by
  rw [euclidQuad_eigenbasis_sum B hB x]
  unfold chi2Quad
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma stdGaussian_map_eigen {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian) :
    stdGaussian (EuclideanSpace ℝ (Fin l)) =
      (stdNormalPi l).map (fun x : Fin l → ℝ =>
        ∑ i : Fin l, x i • hB.eigenvectorBasis i) := by
  simpa [stdNormalPi] using (stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis)

lemma eigenGaussianLaw_map_eq {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian) :
    eigenGaussianLaw B hB =
      (stdNormalPi l).map (fun x : Fin l → ℝ =>
        ∑ i : Fin l, (Real.sqrt (1 + hB.eigenvalues i) * x i) • hB.eigenvectorBasis i) := by
  rfl

theorem stdGaussian_quadratic_CLT_gen
    (l : ℕ → ℕ) (B : ∀ N : ℕ, Matrix (Fin (l N)) (Fin (l N)) ℝ)
    (hB : ∀ N : ℕ, (B N).IsHermitian)
    (d : ℕ → ℝ) (hd : ∀ᶠ N : ℕ in atTop, 0 < d N)
    (hsum : Tendsto (fun N : ℕ =>
      (∑ i : Fin (l N), ((hB N).eigenvalues i) ^ 2) / (d N) ^ 2) atTop (𝓝 (1 / 2)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ i : Fin (l N), |(hB N).eigenvalues i| ≤ ε * d N) :
    ∀ x : ℝ, Tendsto (fun N : ℕ =>
      (stdGaussian (EuclideanSpace ℝ (Fin (l N)))).real
        {y : EuclideanSpace ℝ (Fin (l N)) | euclidQuad (B N) y / d N ≤ x})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  classical
  intro x
  have hdiag := chi2_triangular_CLT_gen l (fun N i => (hB N).eigenvalues i) d hd hsum hmax x
  have hdist : ∀ N : ℕ,
      (stdGaussian (EuclideanSpace ℝ (Fin (l N)))).real
          {y : EuclideanSpace ℝ (Fin (l N)) | euclidQuad (B N) y / d N ≤ x} =
        ((stdNormalPi (l N)).map (fun w : Fin (l N) → ℝ =>
          chi2Quad (fun i : Fin (l N) => (hB N).eigenvalues i) w / d N)).real (Set.Iic x) := by
    intro N
    let T : (Fin (l N) → ℝ) → EuclideanSpace ℝ (Fin (l N)) :=
      fun z => ∑ i : Fin (l N), z i • (hB N).eigenvectorBasis i
    have hTmeas : Measurable T := by
      refine Finset.measurable_sum _ fun i _ => ?_
      exact (measurable_pi_apply i).smul_const _
    have hset : MeasurableSet {y : EuclideanSpace ℝ (Fin (l N)) |
        euclidQuad (B N) y / d N ≤ x} := by
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin (l N)) =>
          euclidQuad (B N) y / d N) := by
        unfold euclidQuad; fun_prop
      exact measurableSet_le hcont.measurable measurable_const
    have hmap := stdGaussian_map_eigen (B N) (hB N)
    have hsets : (stdGaussian (EuclideanSpace ℝ (Fin (l N)))) {y : EuclideanSpace ℝ (Fin (l N)) |
        euclidQuad (B N) y / d N ≤ x} =
        ((stdNormalPi (l N)).map (fun w : Fin (l N) → ℝ =>
          chi2Quad (fun i : Fin (l N) => (hB N).eigenvalues i) w / d N)) (Set.Iic x) := by
      have hpre : T ⁻¹' {y : EuclideanSpace ℝ (Fin (l N)) |
          euclidQuad (B N) y / d N ≤ x} =
          {w : Fin (l N) → ℝ |
            chi2Quad (fun i : Fin (l N) => (hB N).eigenvalues i) w / d N ≤ x} := by
        ext w
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, T]
        rw [euclidQuad_eigenbasis_eq_chi2Quad]
      rw [hmap, Measure.map_apply hTmeas hset, hpre]
      have hgmeas : Measurable (fun w : Fin (l N) → ℝ =>
          chi2Quad (fun i : Fin (l N) => (hB N).eigenvalues i) w / d N) :=
        (measurable_chi2Quad _).div_const _
      rw [Measure.map_apply hgmeas measurableSet_Iic]
      rw [show (fun w : Fin (l N) → ℝ =>
          chi2Quad (fun i : Fin (l N) => (hB N).eigenvalues i) w / d N) ⁻¹' Set.Iic x =
          {w : Fin (l N) → ℝ |
            chi2Quad (fun i : Fin (l N) => (hB N).eigenvalues i) w / d N ≤ x} from by
        ext w; simp]
    rw [Measure.real, Measure.real, hsets]
  simp_rw [hdist]
  exact hdiag

theorem eigenGaussian_quadratic_CLT_gen
    (l : ℕ → ℕ) (B : ∀ N : ℕ, Matrix (Fin (l N)) (Fin (l N)) ℝ)
    (hB : ∀ N : ℕ, (B N).IsHermitian)
    (hpos : ∀ N : ℕ, ∀ i : Fin (l N), 0 ≤ 1 + (hB N).eigenvalues i)
    (d : ℕ → ℝ) (hd : ∀ᶠ N : ℕ in atTop, 0 < d N)
    (hsum : Tendsto (fun N : ℕ =>
      (∑ i : Fin (l N),
        ((hB N).eigenvalues i * (1 + (hB N).eigenvalues i)) ^ 2) / (d N) ^ 2)
        atTop (𝓝 (1 / 2)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ i : Fin (l N),
        |(hB N).eigenvalues i * (1 + (hB N).eigenvalues i)| ≤ ε * d N) :
    ∀ x : ℝ, Tendsto (fun N : ℕ =>
      (eigenGaussianLaw (B N) (hB N)).real
        {y : EuclideanSpace ℝ (Fin (l N)) |
          (euclidQuad (B N) y - ∑ i : Fin (l N), ((hB N).eigenvalues i) ^ 2) / d N ≤ x})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  classical
  intro x
  have hdiag := chi2_triangular_CLT_gen l
    (fun N i => (hB N).eigenvalues i * (1 + (hB N).eigenvalues i)) d hd hsum hmax x
  have hdist : ∀ N : ℕ,
      (eigenGaussianLaw (B N) (hB N)).real
          {y : EuclideanSpace ℝ (Fin (l N)) |
            (euclidQuad (B N) y - ∑ i : Fin (l N), ((hB N).eigenvalues i) ^ 2) / d N ≤ x} =
        ((stdNormalPi (l N)).map (fun w : Fin (l N) → ℝ =>
          chi2Quad (fun i : Fin (l N) =>
            (hB N).eigenvalues i * (1 + (hB N).eigenvalues i)) w / d N)).real (Set.Iic x) := by
    intro N
    let T : (Fin (l N) → ℝ) → EuclideanSpace ℝ (Fin (l N)) :=
      fun z => ∑ i : Fin (l N),
        (Real.sqrt (1 + (hB N).eigenvalues i) * z i) • (hB N).eigenvectorBasis i
    have hTmeas : Measurable T := by
      refine Finset.measurable_sum _ fun i _ => ?_
      exact ((measurable_const.mul (measurable_pi_apply i)).smul_const _)
    have hset : MeasurableSet {y : EuclideanSpace ℝ (Fin (l N)) |
        (euclidQuad (B N) y - ∑ i : Fin (l N), ((hB N).eigenvalues i) ^ 2) / d N ≤ x} := by
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin (l N)) =>
          (euclidQuad (B N) y - ∑ i : Fin (l N), ((hB N).eigenvalues i) ^ 2) / d N) := by
        unfold euclidQuad; fun_prop
      exact measurableSet_le hcont.measurable measurable_const
    have hmap := eigenGaussianLaw_map_eq (B N) (hB N)
    have hsets : (eigenGaussianLaw (B N) (hB N)) {y : EuclideanSpace ℝ (Fin (l N)) |
        (euclidQuad (B N) y - ∑ i : Fin (l N), ((hB N).eigenvalues i) ^ 2) / d N ≤ x} =
        ((stdNormalPi (l N)).map (fun w : Fin (l N) → ℝ =>
          chi2Quad (fun i : Fin (l N) =>
            (hB N).eigenvalues i * (1 + (hB N).eigenvalues i)) w / d N)) (Set.Iic x) := by
      have hpre : T ⁻¹' {y : EuclideanSpace ℝ (Fin (l N)) |
          (euclidQuad (B N) y - ∑ i : Fin (l N), ((hB N).eigenvalues i) ^ 2) / d N ≤ x} =
          {w : Fin (l N) → ℝ |
            chi2Quad (fun i : Fin (l N) =>
              (hB N).eigenvalues i * (1 + (hB N).eigenvalues i)) w / d N ≤ x} := by
        ext w
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, T]
        rw [eigenGaussianLaw_euclidQuad_sub_energy (B N) (hB N) (hpos N) w]
        simp [chi2Quad]
      rw [hmap, Measure.map_apply hTmeas hset, hpre]
      have hgmeas : Measurable (fun w : Fin (l N) → ℝ =>
          chi2Quad (fun i : Fin (l N) =>
            (hB N).eigenvalues i * (1 + (hB N).eigenvalues i)) w / d N) :=
        (measurable_chi2Quad _).div_const _
      rw [Measure.map_apply hgmeas measurableSet_Iic]
      rw [show (fun w : Fin (l N) → ℝ =>
          chi2Quad (fun i : Fin (l N) =>
            (hB N).eigenvalues i * (1 + (hB N).eigenvalues i)) w / d N) ⁻¹' Set.Iic x =
          {w : Fin (l N) → ℝ |
            chi2Quad (fun i : Fin (l N) =>
              (hB N).eigenvalues i * (1 + (hB N).eigenvalues i)) w / d N ≤ x} from by
        ext w; simp]
    rw [Measure.real, Measure.real, hsets]
  simp_rw [hdist]
  exact hdiag

end
end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

noncomputable section

theorem stdGaussian_quadratic_charFun_gen
    (l : ℕ → ℕ) (B : ∀ N : ℕ, Matrix (Fin (l N)) (Fin (l N)) ℝ)
    (hB : ∀ N : ℕ, (B N).IsHermitian)
    (d : ℕ → ℝ) (hd : ∀ᶠ N : ℕ in atTop, 0 < d N)
    (hsum : Tendsto (fun N : ℕ =>
      (∑ i : Fin (l N), ((hB N).eigenvalues i) ^ 2) / (d N) ^ 2) atTop (𝓝 (1 / 2)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ i : Fin (l N), |(hB N).eigenvalues i| ≤ ε * d N) (t : ℝ) :
    Tendsto (fun N : ℕ =>
      charFun ((stdGaussian (EuclideanSpace ℝ (Fin (l N)))).map
        (fun y : EuclideanSpace ℝ (Fin (l N)) => euclidQuad (B N) y / d N)) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
  classical
  have hdiag := chi2_charFun_triangular_CLT_gen l
    (fun N i => (hB N).eigenvalues i) d hd hsum hmax t
  have hmap : ∀ N : ℕ,
      (stdGaussian (EuclideanSpace ℝ (Fin (l N)))).map
          (fun y : EuclideanSpace ℝ (Fin (l N)) => euclidQuad (B N) y / d N) =
        (stdNormalPi (l N)).map (fun w : Fin (l N) → ℝ =>
          chi2Quad (fun i : Fin (l N) => (hB N).eigenvalues i) w / d N) := by
    intro N
    let T : (Fin (l N) → ℝ) → EuclideanSpace ℝ (Fin (l N)) :=
      fun z => ∑ i : Fin (l N), z i • (hB N).eigenvectorBasis i
    have hTmeas : Measurable T := by
      refine Finset.measurable_sum _ fun i _ => ?_
      exact (measurable_pi_apply i).smul_const _
    have hgmeas : Measurable (fun y : EuclideanSpace ℝ (Fin (l N)) =>
        euclidQuad (B N) y / d N) := by
      have hc : Continuous (fun y : EuclideanSpace ℝ (Fin (l N)) =>
          euclidQuad (B N) y / d N) := by
        unfold euclidQuad; fun_prop
      exact hc.measurable
    rw [stdGaussian_map_eigen (B N) (hB N), Measure.map_map hgmeas hTmeas]
    congr 1
    funext w
    simp only [Function.comp_apply, T]
    rw [euclidQuad_eigenbasis_eq_chi2Quad]
  simpa [hmap] using hdiag

theorem eigenGaussian_quadratic_charFun_gen
    (l : ℕ → ℕ) (B : ∀ N : ℕ, Matrix (Fin (l N)) (Fin (l N)) ℝ)
    (hB : ∀ N : ℕ, (B N).IsHermitian)
    (hpos : ∀ N : ℕ, ∀ i : Fin (l N), 0 ≤ 1 + (hB N).eigenvalues i)
    (d : ℕ → ℝ) (hd : ∀ᶠ N : ℕ in atTop, 0 < d N)
    (hsum : Tendsto (fun N : ℕ =>
      (∑ i : Fin (l N),
        ((hB N).eigenvalues i * (1 + (hB N).eigenvalues i)) ^ 2) / (d N) ^ 2)
        atTop (𝓝 (1 / 2)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ i : Fin (l N),
        |(hB N).eigenvalues i * (1 + (hB N).eigenvalues i)| ≤ ε * d N) (t : ℝ) :
    Tendsto (fun N : ℕ =>
      charFun ((eigenGaussianLaw (B N) (hB N)).map
        (fun y : EuclideanSpace ℝ (Fin (l N)) =>
          (euclidQuad (B N) y - ∑ i : Fin (l N), ((hB N).eigenvalues i) ^ 2) / d N)) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
  classical
  have hdiag := chi2_charFun_triangular_CLT_gen l
    (fun N i => (hB N).eigenvalues i * (1 + (hB N).eigenvalues i)) d hd hsum hmax t
  have hmap : ∀ N : ℕ,
      (eigenGaussianLaw (B N) (hB N)).map
          (fun y : EuclideanSpace ℝ (Fin (l N)) =>
            (euclidQuad (B N) y - ∑ i : Fin (l N), ((hB N).eigenvalues i) ^ 2) / d N) =
        (stdNormalPi (l N)).map (fun w : Fin (l N) → ℝ =>
          chi2Quad (fun i : Fin (l N) =>
            (hB N).eigenvalues i * (1 + (hB N).eigenvalues i)) w / d N) := by
    intro N
    let T : (Fin (l N) → ℝ) → EuclideanSpace ℝ (Fin (l N)) :=
      fun z => ∑ i : Fin (l N),
        (Real.sqrt (1 + (hB N).eigenvalues i) * z i) • (hB N).eigenvectorBasis i
    have hTmeas : Measurable T := by
      refine Finset.measurable_sum _ fun i _ => ?_
      exact ((measurable_const.mul (measurable_pi_apply i)).smul_const _)
    have hgmeas : Measurable (fun y : EuclideanSpace ℝ (Fin (l N)) =>
        (euclidQuad (B N) y - ∑ i : Fin (l N), ((hB N).eigenvalues i) ^ 2) / d N) := by
      have hc : Continuous (fun y : EuclideanSpace ℝ (Fin (l N)) =>
          (euclidQuad (B N) y - ∑ i : Fin (l N), ((hB N).eigenvalues i) ^ 2) / d N) := by
        unfold euclidQuad; fun_prop
      exact hc.measurable
    rw [eigenGaussianLaw_map_eq (B N) (hB N), Measure.map_map hgmeas hTmeas]
    congr 1
    funext w
    simp only [Function.comp_apply, T]
    rw [eigenGaussianLaw_euclidQuad_sub_energy (B N) (hB N) (hpos N) w]
    simp [chi2Quad]
  simpa [hmap] using hdiag

end
end RieszChaos.ProofsB

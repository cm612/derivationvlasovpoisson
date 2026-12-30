module

public import RieszChaos.ProofsB.SoftReverse.RvsDefs
public import RieszChaos.ProofsB.SoftReverse.RvsLindMoment
public import RieszChaos.ProofsB.BrownianExistence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset Complex
open scoped NNReal ENNReal

namespace RieszChaos.ProofsB

variable {m : ℕ}

/-- Law of `y ↦ ⟪c,y⟫` under the standard Gaussian: `gaussianReal 0 ‖c‖²`. -/
lemma rvsG_law (c : RvsV m) :
    Measure.map (fun y : RvsV m => inner ℝ c y) (rvsGamma m)
      = gaussianReal 0 (‖c‖₊ ^ 2) := by
  have hm : Measurable (fun y : RvsV m => inner ℝ c y) := by fun_prop
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    charFun_gaussianReal]
  have h1 : (∫ y, exp (inner ℝ (inner ℝ c y : ℝ) t * I) ∂(rvsGamma m))
      = charFun (rvsGamma m) (t • c) := by
    rw [charFun_apply]
    congr 1
    funext y
    have e : inner ℝ (inner ℝ c y : ℝ) t = inner ℝ y (t • c) := by
      rw [real_inner_smul_right, real_inner_comm c y]
      simp only [RCLike.inner_apply, conj_trivial]
    rw [e]
  rw [h1, charFun_stdGaussian]
  have hab : ((|t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  congr 1
  simp only [norm_smul, Real.norm_eq_abs, Complex.ofReal_mul, mul_pow, hab,
    NNReal.coe_pow, coe_nnNorm, Complex.ofReal_pow, Complex.ofReal_zero, mul_zero, zero_mul,
    ]
  ring

/-- The Gaussian law of `⟪c,·⟫` has mean zero. -/
lemma rvsG_mean (c : RvsV m) : ∫ y, inner ℝ c y ∂(rvsGamma m) = 0 := by
  have h : ∫ x, x ∂(Measure.map (fun y : RvsV m => inner ℝ c y) (rvsGamma m))
      = ∫ x, x ∂(gaussianReal 0 (‖c‖₊ ^ 2)) := by rw [rvsG_law c]
  rw [integral_map (by fun_prop) (by fun_prop), integral_id_gaussianReal] at h
  exact h

lemma rvsG_int4 (c : RvsV m) : Integrable (fun y : RvsV m => inner ℝ c y ^ 4) (rvsGamma m) := by
  have h := Wiener.integrable_pow_four_gaussianReal (‖c‖₊ ^ 2)
  rw [← rvsG_law c] at h
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).1 h

lemma rvsG_int_pow (c : RvsV m) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun y : RvsV m => inner ℝ c y ^ k) (rvsGamma m) :=
  rvs_integrable_pow (u := fun y : RvsV m => inner ℝ c y) (by fun_prop) (rvsG_int4 c) hk

lemma rvsG_sq (c : RvsV m) : ∫ y, inner ℝ c y ^ 2 ∂(rvsGamma m) = ‖c‖ ^ 2 := by
  have h : ∫ x, x ^ 2 ∂(Measure.map (fun y : RvsV m => inner ℝ c y) (rvsGamma m))
      = ∫ x, x ^ 2 ∂(gaussianReal 0 (‖c‖₊ ^ 2)) := by rw [rvsG_law c]
  rw [integral_map (by fun_prop) (by fun_prop)] at h
  have hv : ∫ x, x ^ 2 ∂(gaussianReal 0 (‖c‖₊ ^ 2)) = ((‖c‖₊ ^ 2 : ℝ≥0) : ℝ) := by
    have hvar : Var[id; gaussianReal 0 (‖c‖₊ ^ 2)] = ((‖c‖₊ ^ 2 : ℝ≥0) : ℝ) :=
      variance_id_gaussianReal
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
    have hmean : ∫ x, id x ∂(gaussianReal 0 (‖c‖₊ ^ 2)) = 0 := integral_id_gaussianReal
    rw [hmean] at hvar
    simpa using hvar
  rw [h, hv]
  simp

lemma rvsG_four (c : RvsV m) : ∫ y, inner ℝ c y ^ 4 ∂(rvsGamma m) = Wiener.gaussFourth * ‖c‖ ^ 4 := by
  have h : ∫ x, x ^ 4 ∂(Measure.map (fun y : RvsV m => inner ℝ c y) (rvsGamma m))
      = ∫ x, x ^ 4 ∂(gaussianReal 0 (‖c‖₊ ^ 2)) := by rw [rvsG_law c]
  rw [integral_map (by fun_prop) (by fun_prop)] at h
  rw [h, Wiener.integral_pow_four_gaussianReal]
  simp only [NNReal.coe_pow, coe_nnnorm]
  ring

/-- Polarisation: second moments determine the cross moments. -/
lemma rvs_cross_of_sq (ν : Measure (RvsV m))
    (hint : ∀ c : RvsV m, Integrable (fun y => inner ℝ c y ^ 2) ν)
    (hsq : ∀ c : RvsV m, ∫ y, inner ℝ c y ^ 2 ∂ν = ‖c‖ ^ 2) (c d : RvsV m) :
    ∫ y, inner ℝ c y * inner ℝ d y ∂ν = inner ℝ c d := by
  have key : ∀ y : RvsV m, inner ℝ c y * inner ℝ d y
      = (1 / 4 : ℝ) * (inner ℝ (c + d) y ^ 2 - inner ℝ (c - d) y ^ 2) := by
    intro y
    simp only [inner_add_left, inner_sub_left]
    ring
  have hi : ∫ y, inner ℝ c y * inner ℝ d y ∂ν
      = ∫ y, (1 / 4 : ℝ) * (inner ℝ (c + d) y ^ 2 - inner ℝ (c - d) y ^ 2) ∂ν :=
    integral_congr_ae (ae_of_all _ key)
  rw [hi, integral_const_mul, integral_sub (hint _) (hint _), hsq, hsq]
  have h1 := norm_add_sq_real c d
  have h2 := norm_sub_sq_real c d
  nlinarith [h1, h2]

lemma rvsG_cross (c d : RvsV m) :
    ∫ y, inner ℝ c y * inner ℝ d y ∂(rvsGamma m) = inner ℝ c d :=
  rvs_cross_of_sq _ (fun c => rvsG_int_pow c (k := 2) (by norm_num)) rvsG_sq c d

/-- Gaussian AM-GM bound: `E⟪c,y⟫²⟪d,y⟫² ≤ Wiener.gaussFourth ‖c‖² ‖d‖²`. -/
lemma rvsG_sq_mul_sq_le (c d : RvsV m) :
    ∫ y, inner ℝ c y ^ 2 * inner ℝ d y ^ 2 ∂(rvsGamma m) ≤ Wiener.gaussFourth * (‖c‖ ^ 2 * ‖d‖ ^ 2) := by
  have hint : ∀ e : RvsV m, Integrable (fun y => inner ℝ e y ^ 2) (rvsGamma m) :=
    fun e => rvsG_int_pow e (k := 2) (by norm_num)
  rcases eq_or_ne c 0 with hc | hc
  · subst hc
    simp only [inner_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, integral_zero, norm_zero]
    simp
  rcases eq_or_ne d 0 with hd | hd
  · subst hd
    simp
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
  set α : ℝ := ‖d‖ / ‖c‖ with hα
  have hα0 : 0 < α := div_pos hd' hc'
  have hαinv : α * α⁻¹ = 1 := mul_inv_cancel₀ hα0.ne'
  have pt : ∀ y : RvsV m, inner ℝ c y ^ 2 * inner ℝ d y ^ 2
      ≤ (1 / 2 : ℝ) * (α ^ 2 * inner ℝ c y ^ 4 + α⁻¹ ^ 2 * inner ℝ d y ^ 4) := by
    intro y
    have hsq := sq_nonneg (α * inner ℝ c y ^ 2 - α⁻¹ * inner ℝ d y ^ 2)
    have hid : (α * inner ℝ c y ^ 2 - α⁻¹ * inner ℝ d y ^ 2) ^ 2
        = α ^ 2 * inner ℝ c y ^ 4 + α⁻¹ ^ 2 * inner ℝ d y ^ 4
          - 2 * (α * α⁻¹) * (inner ℝ c y ^ 2 * inner ℝ d y ^ 2) := by ring
    rw [hαinv, mul_one] at hid
    nlinarith [hsq, hid]
  have hI : ∫ y, inner ℝ c y ^ 2 * inner ℝ d y ^ 2 ∂(rvsGamma m)
      ≤ ∫ y, (1 / 2 : ℝ) * (α ^ 2 * inner ℝ c y ^ 4 + α⁻¹ ^ 2 * inner ℝ d y ^ 4)
        ∂(rvsGamma m) :=
    integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
      ((((rvsG_int4 c).const_mul (α ^ 2)).add ((rvsG_int4 d).const_mul (α⁻¹ ^ 2))).const_mul _)
      (ae_of_all _ pt)
  have hrhs : ∫ y, (1 / 2 : ℝ) * (α ^ 2 * inner ℝ c y ^ 4 + α⁻¹ ^ 2 * inner ℝ d y ^ 4)
      ∂(rvsGamma m) = (1 / 2 : ℝ) * (α ^ 2 * (Wiener.gaussFourth * ‖c‖ ^ 4)
        + α⁻¹ ^ 2 * (Wiener.gaussFourth * ‖d‖ ^ 4)) := by
    rw [integral_const_mul, integral_add (((rvsG_int4 c).const_mul _))
      ((rvsG_int4 d).const_mul _), integral_const_mul, integral_const_mul,
      rvsG_four, rvsG_four]
  rw [hrhs] at hI
  refine hI.trans (le_of_eq ?_)
  have hαc : α * ‖c‖ = ‖d‖ := by rw [hα]; field_simp
  have hαc' : α⁻¹ * ‖d‖ = ‖c‖ := by rw [hα]; field_simp
  have e1 : α ^ 2 * ‖c‖ ^ 4 = ‖c‖ ^ 2 * ‖d‖ ^ 2 := by
    calc α ^ 2 * ‖c‖ ^ 4 = (α * ‖c‖) ^ 2 * ‖c‖ ^ 2 := by ring
      _ = ‖d‖ ^ 2 * ‖c‖ ^ 2 := by rw [hαc]
      _ = ‖c‖ ^ 2 * ‖d‖ ^ 2 := by ring
  have e2 : α⁻¹ ^ 2 * ‖d‖ ^ 4 = ‖c‖ ^ 2 * ‖d‖ ^ 2 := by
    calc α⁻¹ ^ 2 * ‖d‖ ^ 4 = (α⁻¹ * ‖d‖) ^ 2 * ‖d‖ ^ 2 := by ring
      _ = ‖c‖ ^ 2 * ‖d‖ ^ 2 := by rw [hαc']
  linear_combination (1 / 2 : ℝ) * Wiener.gaussFourth * e1 + (1 / 2 : ℝ) * Wiener.gaussFourth * e2

/-- Pointwise: `‖h y‖² = Σ_a ⟪h e_a, y⟫²` for symmetric `h`. -/
lemma rvs_norm_sq_eq_sum {h : RvsV m →L[ℝ] RvsV m} (hs : h.IsSymmetric) (y : RvsV m) :
    ‖h y‖ ^ 2 = ∑ a : Fin m, inner ℝ (h (EuclideanSpace.single a 1)) y ^ 2 := by
  have := (EuclideanSpace.basisFun (Fin m) ℝ).sum_sq_norm_inner_right (h y)
  simp only [EuclideanSpace.basisFun_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : inner ℝ (h (EuclideanSpace.single a 1)) y = inner ℝ (EuclideanSpace.single a 1) (h y) :=
    hs _ _
  rw [Real.norm_eq_abs, sq_abs, e]

/-- `∫ ‖h y‖² dν = Σ_a ‖h e_a‖²` under a measure with the second-moment identity. -/
lemma rvs_norm_sq_integral (ν : Measure (RvsV m)) [IsFiniteMeasure ν] {h : RvsV m →L[ℝ] RvsV m}
    (hs : h.IsSymmetric)
    (hint : ∀ c : RvsV m, Integrable (fun y => inner ℝ c y ^ 2) ν)
    (hm2 : ∀ c d : RvsV m, ∫ y, inner ℝ c y * inner ℝ d y ∂ν = inner ℝ c d) :
    ∫ y, ‖h y‖ ^ 2 ∂ν = ∑ a : Fin m, ‖h (EuclideanSpace.single a 1)‖ ^ 2 := by
  have hpt : ∫ y, ‖h y‖ ^ 2 ∂ν = ∫ y, ∑ a : Fin m, inner ℝ (h (EuclideanSpace.single a 1)) y ^ 2 ∂ν :=
    integral_congr_ae (ae_of_all _ fun y => rvs_norm_sq_eq_sum hs y)
  rw [hpt, integral_finsetSum _ fun a _ => hint _]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hm2 (h (EuclideanSpace.single a 1)) (h (EuclideanSpace.single a 1))
  rw [real_inner_self_eq_norm_sq] at this
  rw [← this]
  exact integral_congr_ae (ae_of_all _ fun y => sq _)

/-- `‖y‖² = Σ_a ⟪e_a, y⟫²` in the standard basis. -/
lemma rvs_norm_sq_coord (y : RvsV m) :
    ‖y‖ ^ 2 = ∑ a : Fin m, inner ℝ (EuclideanSpace.single a 1) y ^ 2 := by
  have := (EuclideanSpace.basisFun (Fin m) ℝ).sum_sq_norm_inner_right y
  simp only [EuclideanSpace.basisFun_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Integrability of `‖y‖⁴` from integrability of the fourth powers of linear functionals. -/
lemma rvs_norm4_integrable (ν : Measure (RvsV m)) [IsFiniteMeasure ν]
    (h4 : ∀ c : RvsV m, Integrable (fun y => inner ℝ c y ^ 4) ν) :
    Integrable (fun y : RvsV m => ‖y‖ ^ 4) ν := by
  have hsum : Integrable (fun y : RvsV m => ∑ a : Fin m, inner ℝ (EuclideanSpace.single a 1) y ^ 4) ν :=
    integrable_finsetSum _ fun a _ => h4 _
  refine (hsum.const_mul (m : ℝ)).mono' ?_ (ae_of_all _ fun y => ?_)
  · exact (by fun_prop : Continuous fun y : RvsV m => ‖y‖ ^ 4).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hq : ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 := by ring
    rw [hq, rvs_norm_sq_coord y]
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
      (f := fun a => inner ℝ (EuclideanSpace.single a 1) y ^ 2)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    refine this.trans (le_of_eq ?_)
    simp only [← pow_mul]

/-- Integrability of `‖h y‖⁴` for a bounded linear map `h`. -/
lemma rvs_norm4_integrable_lin (ν : Measure (RvsV m)) [IsFiniteMeasure ν]
    (h4 : ∀ c : RvsV m, Integrable (fun y => inner ℝ c y ^ 4) ν) (h : RvsV m →L[ℝ] RvsV m) :
    Integrable (fun y : RvsV m => ‖h y‖ ^ 4) ν := by
  refine ((rvs_norm4_integrable ν h4).const_mul (‖h‖ ^ 4)).mono' ?_ (ae_of_all _ fun y => ?_)
  · exact (by fun_prop : Continuous fun y : RvsV m => ‖h y‖ ^ 4).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖h y‖ ≤ ‖h‖ * ‖y‖ := h.le_opNorm y
    calc ‖h y‖ ^ 4 ≤ (‖h‖ * ‖y‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 4
      _ = ‖h‖ ^ 4 * ‖y‖ ^ 4 := by ring

/-- Gaussian bound: `∫ ‖h y‖⁴ dγ ≤ gaussFourth R⁴` under the Hilbert–Schmidt bound. -/
lemma rvsG_norm4_le (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric) {R : ℝ}
    (hHS : ∑ a : Fin m, ‖h (EuclideanSpace.single a 1)‖ ^ 2 ≤ R ^ 2) :
    ∫ y, ‖h y‖ ^ 4 ∂(rvsGamma m) ≤ Wiener.gaussFourth * R ^ 4 := by
  set T : ℝ := ∑ a : Fin m, ‖h (EuclideanSpace.single a 1)‖ ^ 2 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hpt : ∀ y : RvsV m, ‖h y‖ ^ 4 = ∑ a : Fin m, ∑ b : Fin m,
      inner ℝ (h (EuclideanSpace.single a 1)) y ^ 2 * inner ℝ (h (EuclideanSpace.single b 1)) y ^ 2 := by
    intro y
    rw [show ‖h y‖ ^ 4 = (‖h y‖ ^ 2) ^ 2 by ring, rvs_norm_sq_eq_sum hs, sq, Finset.sum_mul_sum]
  have hint : ∀ a b : Fin m, Integrable (fun y : RvsV m =>
      inner ℝ (h (EuclideanSpace.single a 1)) y ^ 2 * inner ℝ (h (EuclideanSpace.single b 1)) y ^ 2)
      (rvsGamma m) := fun a b =>
    rvs_integrable_mul (by fun_prop) (by fun_prop) (rvsG_int4 _) (rvsG_int4 _) (by norm_num)
  have hI : ∫ y, ‖h y‖ ^ 4 ∂(rvsGamma m) = ∑ a : Fin m, ∑ b : Fin m,
      ∫ y, inner ℝ (h (EuclideanSpace.single a 1)) y ^ 2 * inner ℝ (h (EuclideanSpace.single b 1)) y ^ 2
        ∂(rvsGamma m) := by
    rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => hint a b]
    exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hint a b
  rw [hI]
  have hb : ∀ a b : Fin m, ∫ y, inner ℝ (h (EuclideanSpace.single a 1)) y ^ 2
      * inner ℝ (h (EuclideanSpace.single b 1)) y ^ 2 ∂(rvsGamma m)
      ≤ Wiener.gaussFourth * (‖h (EuclideanSpace.single a 1)‖ ^ 2 * ‖h (EuclideanSpace.single b 1)‖ ^ 2) :=
    fun a b => rvsG_sq_mul_sq_le _ _
  have hsum : ∑ a : Fin m, ∑ b : Fin m, Wiener.gaussFourth
      * (‖h (EuclideanSpace.single a 1)‖ ^ 2 * ‖h (EuclideanSpace.single b 1)‖ ^ 2)
      = Wiener.gaussFourth * T ^ 2 := by
    rw [hT, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  have hT2 : T ^ 2 ≤ R ^ 4 := by
    have := pow_le_pow_left₀ hT0 hHS 2
    calc T ^ 2 ≤ (R ^ 2) ^ 2 := this
      _ = R ^ 4 := by ring
  have hK : 0 ≤ Wiener.gaussFourth := Wiener.gaussFourth_nonneg
  calc ∑ a : Fin m, ∑ b : Fin m, ∫ y, inner ℝ (h (EuclideanSpace.single a 1)) y ^ 2
        * inner ℝ (h (EuclideanSpace.single b 1)) y ^ 2 ∂(rvsGamma m)
      ≤ ∑ a : Fin m, ∑ b : Fin m, Wiener.gaussFourth
        * (‖h (EuclideanSpace.single a 1)‖ ^ 2 * ‖h (EuclideanSpace.single b 1)‖ ^ 2) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hb a b
    _ = Wiener.gaussFourth * T ^ 2 := hsum
    _ ≤ Wiener.gaussFourth * R ^ 4 := mul_le_mul_of_nonneg_left hT2 hK

end RieszChaos.ProofsB

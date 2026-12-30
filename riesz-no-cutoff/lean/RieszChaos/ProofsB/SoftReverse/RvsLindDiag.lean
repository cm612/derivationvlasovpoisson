module

public import RieszChaos.ProofsB.SoftReverse.RvsLindG1
public import RieszChaos.ProofsB.SoftReverse.RvsLindGauss
public import RieszChaos.ProofsB.SoftReverse.RvsLindFour
public import RieszChaos.ProofsB.SoftReverse.RvsGauLaw
public import RieszChaos.ProofsB.SoftReverse.RvsGauFour
public import RieszChaos.ProofsB.SoftReverse.RvsGauDiag
public import Mathlib.Analysis.InnerProductSpace.Trace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Second moment of a sum of independent centred square-integrable variables. -/
lemma diag_sum_sq {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] {X : ι → Ω → ℝ} (hind : iIndepFun X μ) (hint : ∀ i, Integrable (X i) μ)
    (hsq : ∀ i, Integrable (fun ω => X i ω ^ 2) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, (∑ i, X i ω) ^ 2 ∂μ = ∑ i, ∫ ω, X i ω ^ 2 ∂μ := by
  have hmul : ∀ i j, Integrable (fun ω => X i ω * X j ω) μ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact (hsq i).congr (ae_of_all _ fun ω => by
        show X i ω ^ 2 = X i ω * X i ω
        ring)
    · exact (hind.indepFun hij).integrable_mul (hint i) (hint j)
  calc ∫ ω, (∑ i, X i ω) ^ 2 ∂μ = ∫ ω, ∑ i, ∑ j, X i ω * X j ω ∂μ :=
        integral_congr_ae (ae_of_all _ fun ω => by
          show (∑ i, X i ω) ^ 2 = ∑ i, ∑ j, X i ω * X j ω
          rw [sq, Finset.sum_mul_sum])
    _ = ∑ i, ∑ j, ∫ ω, X i ω * X j ω ∂μ := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hmul i j]
        exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hmul i j
    _ = ∑ i, ∫ ω, X i ω * X i ω ∂μ := Finset.sum_congr rfl fun i _ => by
        refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h)
        have e : ∫ ω, X i ω * X j ω ∂μ = (∫ ω, X i ω ∂μ) * ∫ ω, X j ω ∂μ :=
          IndepFun.integral_mul_eq_mul_integral (hind.indepFun (Ne.symm hji))
            (hint i).aestronglyMeasurable (hint j).aestronglyMeasurable
        rw [e, hmean i, zero_mul]
    _ = ∑ i, ∫ ω, X i ω ^ 2 ∂μ := Finset.sum_congr rfl fun i _ =>
        integral_congr_ae (ae_of_all _ fun ω => by
          show X i ω * X i ω = X i ω ^ 2
          ring)

/-! ### One-dimensional Gaussian facts -/

lemma one_int4 : Integrable (fun t : ℝ => t ^ 4) (gaussianReal 0 1) :=
  Wiener.integrable_pow_four_gaussianReal 1

lemma one_int_poly (c : ℝ) : Integrable (fun t : ℝ => c * (t ^ 2 - 1)) (gaussianReal 0 1) := by
  have hg : Integrable (fun t : ℝ => |c| * (2 + t ^ 4)) (gaussianReal 0 1) :=
    ((integrable_const (2 : ℝ)).add one_int4).const_mul |c|
  refine hg.mono' (by fun_prop : Continuous fun t : ℝ => c * (t ^ 2 - 1)).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |t ^ 2 - 1| ≤ 2 + t ^ 4 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg t, sq_nonneg (t ^ 2 + 1)]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

lemma one_sq_poly (c : ℝ) :
    Integrable (fun t : ℝ => (c * (t ^ 2 - 1)) ^ 2) (gaussianReal 0 1) := by
  have hg : Integrable (fun t : ℝ => 2 * c ^ 2 * (1 + t ^ 4)) (gaussianReal 0 1) :=
    ((integrable_const (1 : ℝ)).add one_int4).const_mul (2 * c ^ 2)
  refine hg.mono' (by fun_prop : Continuous fun t : ℝ => (c * (t ^ 2 - 1)) ^ 2).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (t ^ 2 + 1))]

lemma one_poly_mean (c : ℝ) : ∫ t, c * (t ^ 2 - 1) ∂(gaussianReal 0 1) = 0 := by
  have e : ∀ t : ℝ, gaussianPDFReal 0 1 t • (c * (t ^ 2 - 1))
      = c * (t ^ 2 * gaussianPDFReal 0 1 t) - c * gaussianPDFReal 0 1 t := fun t => by
    simp only [smul_eq_mul]
    ring
  calc ∫ t, c * (t ^ 2 - 1) ∂(gaussianReal 0 1)
      = ∫ t, (c * (t ^ 2 * gaussianPDFReal 0 1 t) - c * gaussianPDFReal 0 1 t) := by
        rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
        exact integral_congr_ae (ae_of_all _ e)
    _ = 0 := by
        rw [integral_sub ((g1_integrable (k := 2) (by norm_num)).const_mul c)
          ((integrable_gaussianPDFReal 0 1).const_mul c), integral_const_mul, integral_const_mul,
          g1_sq, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
        ring

lemma one_sq_mean (c : ℝ) : ∫ t, (c * (t ^ 2 - 1)) ^ 2 ∂(gaussianReal 0 1) = 2 * c ^ 2 := by
  have e : ∀ t : ℝ, gaussianPDFReal 0 1 t • (c * (t ^ 2 - 1)) ^ 2
      = c ^ 2 * (t ^ 4 * gaussianPDFReal 0 1 t) - 2 * c ^ 2 * (t ^ 2 * gaussianPDFReal 0 1 t)
        + c ^ 2 * gaussianPDFReal 0 1 t := fun t => by
    simp only [smul_eq_mul]
    ring
  have i4 : Integrable (fun t : ℝ => c ^ 2 * (t ^ 4 * gaussianPDFReal 0 1 t)) :=
    (g1_integrable (k := 4) (by norm_num)).const_mul (c ^ 2)
  have i2 : Integrable (fun t : ℝ => 2 * c ^ 2 * (t ^ 2 * gaussianPDFReal 0 1 t)) :=
    (g1_integrable (k := 2) (by norm_num)).const_mul (2 * c ^ 2)
  have i0 : Integrable (fun t : ℝ => c ^ 2 * gaussianPDFReal 0 1 t) :=
    (integrable_gaussianPDFReal 0 1).const_mul (c ^ 2)
  have hA : Integrable (fun t : ℝ => c ^ 2 * (t ^ 4 * gaussianPDFReal 0 1 t)
      - 2 * c ^ 2 * (t ^ 2 * gaussianPDFReal 0 1 t)) := i4.sub i2
  calc ∫ t, (c * (t ^ 2 - 1)) ^ 2 ∂(gaussianReal 0 1)
      = ∫ t, (c ^ 2 * (t ^ 4 * gaussianPDFReal 0 1 t) - 2 * c ^ 2 * (t ^ 2 * gaussianPDFReal 0 1 t)
          + c ^ 2 * gaussianPDFReal 0 1 t) := by
        rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
        exact integral_congr_ae (ae_of_all _ e)
    _ = 2 * c ^ 2 := by
        rw [integral_add hA i0, integral_sub i4 i2, integral_const_mul, integral_const_mul,
          integral_const_mul, g1_four, g1_sq, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
        ring

/-! ### Gaussian expansion of the quadratic form -/

lemma gauss_pushforward {m : ℕ} (f : RvsV m → ℝ) (hf : Continuous f)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) :
    ∫ y, f y ∂(rvsGamma m)
      = ∫ x : Fin m → ℝ, f (∑ i, x i • b i) ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
  unfold rvsGamma
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,
    integral_map (Continuous.measurable (by fun_prop)).aemeasurable hf.aestronglyMeasurable]

lemma quad_trace {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (b : OrthonormalBasis (Fin m) ℝ (RvsV m))
    (lam : Fin m → ℝ) (hb : ∀ i, h (b i) = lam i • b i) :
    LinearMap.trace ℝ (RvsV m) h.toLinearMap = ∑ i, lam i := by
  rw [LinearMap.trace_eq_sum_inner h.toLinearMap b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : h.toLinearMap (b i) = lam i • b i := hb i
  rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]

lemma quad_eq {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (b : OrthonormalBasis (Fin m) ℝ (RvsV m))
    (lam : Fin m → ℝ) (hb : ∀ i, h (b i) = lam i • b i) (x : Fin m → ℝ) :
    rvsQuad h (∑ i, x i • b i) = ∑ i, lam i / 2 * (x i ^ 2 - 1) := by
  have hT : ∀ i, h.toLinearMap (b i) = lam i • b i := hb
  have e1 := rvs_eig_quad b h.toLinearMap lam hT x
  have e1' : inner ℝ (∑ i, x i • b i) (h (∑ i, x i • b i)) = ∑ i, lam i * x i ^ 2 := e1
  unfold rvsQuad
  rw [e1', quad_trace h b lam hb, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The Gaussian quadratic form has mean zero and second moment `rvsHS h / 2`. -/
lemma quad_moments {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (hsym : ∀ x y : RvsV m, inner ℝ x (h y) = inner ℝ (h x) y) :
    ∫ y, rvsQuad h y ∂(rvsGamma m) = 0 ∧ ∫ y, rvsQuad h y ^ 2 ∂(rvsGamma m) = rvsHS h / 2 := by
  obtain ⟨b, lam, hb, -⟩ := rvs_spec h (fun x y => (hsym x y).symm)
  have hcont : Continuous (fun y : RvsV m => rvsQuad h y) := by
    unfold rvsQuad; fun_prop
  have hind : iIndepFun (fun (i : Fin m) (x : Fin m → ℝ) => lam i / 2 * (x i ^ 2 - 1))
      (Measure.pi fun _ : Fin m => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun (i : Fin m) (t : ℝ) => lam i / 2 * (t ^ 2 - 1))
      (fun i => (Continuous.measurable (by fun_prop)).aemeasurable)
  have hint : ∀ i, Integrable (fun x : Fin m → ℝ => lam i / 2 * (x i ^ 2 - 1))
      (Measure.pi fun _ : Fin m => gaussianReal 0 1) := fun i =>
    integrable_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) (i := i)
      (f := fun t : ℝ => lam i / 2 * (t ^ 2 - 1)) (one_int_poly (lam i / 2))
  have hsq : ∀ i, Integrable (fun x : Fin m → ℝ => (lam i / 2 * (x i ^ 2 - 1)) ^ 2)
      (Measure.pi fun _ : Fin m => gaussianReal 0 1) := fun i =>
    integrable_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) (i := i)
      (f := fun t : ℝ => (lam i / 2 * (t ^ 2 - 1)) ^ 2) (one_sq_poly (lam i / 2))
  have hmean : ∀ i, ∫ x : Fin m → ℝ, lam i / 2 * (x i ^ 2 - 1)
      ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) = 0 := fun i =>
    (integral_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) (i := i)
      (f := fun t : ℝ => lam i / 2 * (t ^ 2 - 1))
      (Continuous.aestronglyMeasurable (by fun_prop))).trans (one_poly_mean (lam i / 2))
  constructor
  · rw [gauss_pushforward _ hcont b]
    simp only [quad_eq h b lam hb]
    rw [integral_finsetSum _ fun i _ => hint i]
    exact Finset.sum_eq_zero fun i _ => hmean i
  · rw [gauss_pushforward (fun y => rvsQuad h y ^ 2) (hcont.pow 2) b]
    simp only [quad_eq h b lam hb]
    rw [diag_sum_sq hind hint hsq hmean]
    have hval : ∀ i, ∫ x : Fin m → ℝ, (lam i / 2 * (x i ^ 2 - 1)) ^ 2
        ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) = lam i ^ 2 / 2 := fun i =>
      (integral_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) (i := i)
        (f := fun t : ℝ => (lam i / 2 * (t ^ 2 - 1)) ^ 2)
        (Continuous.aestronglyMeasurable (by fun_prop))).trans
        ((one_sq_mean (lam i / 2)).trans (by ring))
    rw [Finset.sum_congr rfl fun i _ => hval i, rvs_HS_eq h b lam hb, Finset.sum_div]

/-! ### Integrability of the quadratic form under `γ` -/

noncomputable def quadC0 {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) : ℝ :=
  (‖h‖ * |LinearMap.trace ℝ (RvsV m) h.toLinearMap| + |LinearMap.trace ℝ (RvsV m) h.toLinearMap| ^ 2) / 4

noncomputable def quadC1 {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) : ℝ :=
  (‖h‖ ^ 2 + ‖h‖ * |LinearMap.trace ℝ (RvsV m) h.toLinearMap|) / 4

lemma quad_sq_le {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (y : RvsV m) :
    rvsQuad h y ^ 2 ≤ quadC0 h + quadC1 h * ‖y‖ ^ 4 := by
  have hA0 : 0 ≤ ‖h‖ := norm_nonneg _
  have hT0 : 0 ≤ |LinearMap.trace ℝ (RvsV m) h.toLinearMap| := abs_nonneg _
  have h1 : |inner ℝ y (h y)| ≤ ‖h‖ * ‖y‖ ^ 2 := by
    calc |inner ℝ y (h y)| ≤ ‖y‖ * ‖h y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖h‖ * ‖y‖) := mul_le_mul_of_nonneg_left (h.le_opNorm y) (norm_nonneg _)
      _ = ‖h‖ * ‖y‖ ^ 2 := by ring
  have hX : |inner ℝ y (h y) - LinearMap.trace ℝ (RvsV m) h.toLinearMap|
      ≤ ‖h‖ * ‖y‖ ^ 2 + |LinearMap.trace ℝ (RvsV m) h.toLinearMap| := by
    have := abs_sub (inner ℝ y (h y)) (LinearMap.trace ℝ (RvsV m) h.toLinearMap)
    linarith
  have h2 : |rvsQuad h y| ≤ (‖h‖ * ‖y‖ ^ 2 + |LinearMap.trace ℝ (RvsV m) h.toLinearMap|) / 2 := by
    unfold rvsQuad
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have h3 : rvsQuad h y ^ 2 ≤ ((‖h‖ * ‖y‖ ^ 2 + |LinearMap.trace ℝ (RvsV m) h.toLinearMap|) / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hu : 2 * ‖y‖ ^ 2 ≤ 1 + (‖y‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg (‖y‖ ^ 2 - 1)]
  have h4 : 0 ≤ ‖h‖ * |LinearMap.trace ℝ (RvsV m) h.toLinearMap| := mul_nonneg hA0 hT0
  have h5 := mul_le_mul_of_nonneg_left hu h4
  unfold quadC0 quadC1
  nlinarith [h3, h5]

lemma quad_integrable {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) :
    Integrable (fun y : RvsV m => rvsQuad h y ^ 2) (rvsGamma m) ∧
      Integrable (fun y : RvsV m => rvsQuad h y) (rvsGamma m) := by
  have hn4 : Integrable (fun y : RvsV m => ‖y‖ ^ 4) (rvsGamma m) :=
    rvs_norm4_integrable (rvsGamma m) (fun c => rvsG_int4 c)
  have hqc : Continuous (fun y : RvsV m => rvsQuad h y) := by
    unfold rvsQuad; fun_prop
  have hg : Integrable (fun y : RvsV m => quadC0 h + quadC1 h * ‖y‖ ^ 4) (rvsGamma m) :=
    (integrable_const _).add (hn4.const_mul _)
  have hsq : Integrable (fun y : RvsV m => rvsQuad h y ^ 2) (rvsGamma m) := by
    refine hg.mono' (hqc.pow 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact quad_sq_le h y
  refine ⟨hsq, ?_⟩
  have hg1 : Integrable (fun y : RvsV m => 1 + rvsQuad h y ^ 2) (rvsGamma m) :=
    (integrable_const _).add hsq
  refine hg1.mono' hqc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|rvsQuad h y| - 1 / 2), sq_abs (rvsQuad h y)]

/-! ### The pointwise identity -/

lemma diag_identity {m N : ℕ} (h : RvsV m →L[ℝ] RvsV m) (hN : 0 < N) (x : Fin N → RvsV m) :
    rvsForm h Finset.univ x - rvsQuad h ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i)
      = -((N : ℝ)⁻¹ * ∑ i, rvsQuad h (x i)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNN : (N : ℝ)⁻¹ * N = 1 := inv_mul_cancel₀ hN0
  have hc2 : ((Real.sqrt (N : ℝ))⁻¹) ^ 2 = (N : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hS : inner ℝ (∑ i, x i) (h (∑ i, x i)) = ∑ i, ∑ j, inner ℝ (x i) (h (x j)) := by
    simp only [map_sum, sum_inner, inner_sum]
    rw [Finset.sum_comm]
  have hsmul : inner ℝ ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i) (h ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i))
      = ((Real.sqrt (N : ℝ))⁻¹) ^ 2 * ∑ i, ∑ j, inner ℝ (x i) (h (x j)) := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, hS]
    ring
  have key : ∀ i, ∑ j ∈ Finset.univ.erase i, inner ℝ (x i) (h (x j))
      = ∑ j, inner ℝ (x i) (h (x j)) - inner ℝ (x i) (h (x i)) := fun i => by
    have := Finset.sum_erase_add Finset.univ (fun j => inner ℝ (x i) (h (x j))) (Finset.mem_univ i)
    linarith
  have hF : rvsForm h Finset.univ x = (1 / 2 : ℝ) * ((N : ℝ)⁻¹
      * (∑ i, ∑ j, inner ℝ (x i) (h (x j)) - ∑ i, inner ℝ (x i) (h (x i)))) := by
    unfold rvsForm
    rw [Finset.card_univ, Fintype.card_fin]
    simp only [key, Finset.sum_sub_distrib]
  have hQ : rvsQuad h ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i) = (1 / 2 : ℝ) * (((Real.sqrt (N : ℝ))⁻¹) ^ 2
      * ∑ i, ∑ j, inner ℝ (x i) (h (x j)) - LinearMap.trace ℝ (RvsV m) h.toLinearMap) := by
    unfold rvsQuad
    rw [hsmul]
  have hSig : ∑ i, rvsQuad h (x i) = (1 / 2 : ℝ) * (∑ i, inner ℝ (x i) (h (x i))
      - N * LinearMap.trace ℝ (RvsV m) h.toLinearMap) := by
    unfold rvsQuad
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hF, hQ, hSig, hc2]
  linear_combination (-(1 / 2 : ℝ) * LinearMap.trace ℝ (RvsV m) h.toLinearMap) * hNN

/-! ### The diagonal estimate -/

/-- `rvs_diag`: `∫ (rvsForm h univ x − rvsQuad h (N^{-1/2} Σ x_i))² dγ^N ≤ rvsHS h / N`. -/
theorem rvs_diag_gauss {m N : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (hsym : ∀ x y : RvsV m, inner ℝ x (h y) = inner ℝ (h x) y) (hN : 0 < N) :
    ∫ x : Fin N → RvsV m,
        (rvsForm h Finset.univ x - rvsQuad h ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i)) ^ 2
          ∂(Measure.pi fun _ : Fin N => rvsGamma m)
      ≤ rvsHS h / N := by
  have hid : ∀ x : Fin N → RvsV m,
      (rvsForm h Finset.univ x - rvsQuad h ((Real.sqrt (N : ℝ))⁻¹ • ∑ i, x i)) ^ 2
        = ((N : ℝ)⁻¹) ^ 2 * (∑ i, rvsQuad h (x i)) ^ 2 := fun x => by
    rw [diag_identity h hN x]
    ring
  simp only [hid]
  have hq := quad_integrable h
  have hqc : Continuous (fun y : RvsV m => rvsQuad h y) := by
    unfold rvsQuad; fun_prop
  have hind : iIndepFun (fun (i : Fin N) (x : Fin N → RvsV m) => rvsQuad h (x i))
      (Measure.pi fun _ : Fin N => rvsGamma m) :=
    iIndepFun_pi (X := fun (_ : Fin N) (y : RvsV m) => rvsQuad h y)
      (fun _ => (Continuous.measurable hqc).aemeasurable)
  have hint : ∀ i, Integrable (fun x : Fin N → RvsV m => rvsQuad h (x i))
      (Measure.pi fun _ : Fin N => rvsGamma m) := fun i =>
    integrable_comp_eval (μ := fun _ : Fin N => rvsGamma m) (i := i)
      (f := fun y : RvsV m => rvsQuad h y) hq.2
  have hsq : ∀ i, Integrable (fun x : Fin N → RvsV m => rvsQuad h (x i) ^ 2)
      (Measure.pi fun _ : Fin N => rvsGamma m) := fun i =>
    integrable_comp_eval (μ := fun _ : Fin N => rvsGamma m) (i := i)
      (f := fun y : RvsV m => rvsQuad h y ^ 2) hq.1
  have hmean : ∀ i, ∫ x : Fin N → RvsV m, rvsQuad h (x i)
      ∂(Measure.pi fun _ : Fin N => rvsGamma m) = 0 := fun i =>
    (integral_comp_eval (μ := fun _ : Fin N => rvsGamma m) (i := i)
      (f := fun y : RvsV m => rvsQuad h y) hqc.aestronglyMeasurable).trans
      (quad_moments h hsym).1
  have hD : ∫ x : Fin N → RvsV m, (∑ i, rvsQuad h (x i)) ^ 2
      ∂(Measure.pi fun _ : Fin N => rvsGamma m)
      = ∑ i, ∫ x : Fin N → RvsV m, rvsQuad h (x i) ^ 2
          ∂(Measure.pi fun _ : Fin N => rvsGamma m) :=
    diag_sum_sq hind hint hsq hmean
  have hval : ∀ i, ∫ x : Fin N → RvsV m, rvsQuad h (x i) ^ 2
      ∂(Measure.pi fun _ : Fin N => rvsGamma m) = rvsHS h / 2 := fun i =>
    (integral_comp_eval (μ := fun _ : Fin N => rvsGamma m) (i := i)
      (f := fun y : RvsV m => rvsQuad h y ^ 2)
      (Continuous.aestronglyMeasurable (hqc.pow 2))).trans (quad_moments h hsym).2
  rw [integral_const_mul, hD, Finset.sum_congr rfl fun i _ => hval i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hHS : 0 ≤ rvsHS h := by unfold rvsHS; positivity
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have e : ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * (rvsHS h / 2)) = rvsHS h / N / 2 := by
    field_simp
  rw [e]
  have : 0 ≤ rvsHS h / N := div_nonneg hHS (Nat.cast_nonneg N)
  linarith

end RieszChaos.ProofsB

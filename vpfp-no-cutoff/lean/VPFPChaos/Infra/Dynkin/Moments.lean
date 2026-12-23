module

public import VPFPChaos.Infra.Dynkin.Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The law and the moments of the noise increments

Blueprint `harness/blueprint/DYNKIN.md`, section D3. The Gaussian law `gaussPos h` of covariance
`h · I` on `ℝ³`, the law of the increment `incr t h` of the noise of `N` particles under the
probability `Pr ν W` (`law_incr`), and the moments of the increments (`integral_mul_incr_inner`,
`integral_mul_incr_inner_mul`, `integral_norm_incr_rpow`, `integrable_norm_incr_rpow`).

Main declarations: `gaussPos`, `law_incr`, `integral_mul_incr_inner`,
`integral_mul_incr_inner_mul`, `integral_norm_incr_rpow`, `integrable_norm_incr_rpow`.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The centred Gaussian of covariance `h·I` on `ℝ³`. -/
noncomputable def gaussPos (h : ℝ≥0) : Measure Pos :=
  (stdGaussian Pos).map (fun x => Real.sqrt h • x)

section gauss

theorem measurable_smul_sqrt (h : ℝ≥0) : Measurable (fun x : Pos => Real.sqrt h • x) :=
  (continuous_const_smul _).measurable

instance isProbabilityMeasure_gaussPos (h : ℝ≥0) : IsProbabilityMeasure (gaussPos h) := by
  unfold gaussPos
  infer_instance

theorem integral_gaussPos (h : ℝ≥0) {F : Pos → ℝ} (hF : Measurable F) :
    ∫ y, F y ∂(gaussPos h) = ∫ z, F (Real.sqrt h • z) ∂(stdGaussian Pos) :=
  integral_map (measurable_smul_sqrt h).aemeasurable hF.aestronglyMeasurable

theorem gaussPos_eq (h : ℝ≥0) :
    gaussPos h = (Measure.pi fun _ : Fin 3 => gaussianReal 0 h).map (WithLp.toLp 2) := by
  have hg : Measurable (fun x : Fin 3 → ℝ => fun j => Real.sqrt h * x j) :=
    measurable_pi_iff.2 fun j => measurable_const.mul (measurable_pi_apply j)
  have hcomp : ((fun x : Pos => Real.sqrt h • x) ∘ (WithLp.toLp 2 : (Fin 3 → ℝ) → Pos)) =
      (WithLp.toLp 2 : (Fin 3 → ℝ) → Pos) ∘ (fun x : Fin 3 → ℝ => fun j => Real.sqrt h * x j) := by
    funext x
    exact (WithLp.toLp_smul 2 (Real.sqrt h) x).symm
  unfold gaussPos
  rw [← map_pi_eq_stdGaussian, Measure.map_map (measurable_smul_sqrt h)
    (WithLp.measurable_toLp 2 _), hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 _) hg]
  congr 1
  rw [show (fun x : Fin 3 → ℝ => fun j => Real.sqrt h * x j) =
      fun x i => (fun y : ℝ => Real.sqrt h * y) (x i) from rfl,
    Measure.pi_map_pi (f := fun _ : Fin 3 => fun y : ℝ => Real.sqrt h * y)
      (fun _ => (measurable_const.mul measurable_id).aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · exact mul_zero _
  · ext
    simp [Real.sq_sqrt (NNReal.coe_nonneg h)]


theorem integral_gaussPos_eq {h : ℝ≥0} {F : Pos → ℝ} (hF : Measurable F) :
    ∫ y, F y ∂(gaussPos h) = ∫ z, F (Real.sqrt h • z) ∂(stdGaussian Pos) :=
  integral_gaussPos h hF

theorem integrable_gaussPos_iff {h : ℝ≥0} {F : Pos → ℝ} (hF : Measurable F) :
    Integrable F (gaussPos h) ↔ Integrable (fun z => F (Real.sqrt h • z)) (stdGaussian Pos) := by
  unfold gaussPos
  exact integrable_map_measure hF.aestronglyMeasurable (measurable_smul_sqrt h).aemeasurable

theorem integrable_norm_rpow_std {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun z : Pos => ‖z‖ ^ q) (stdGaussian Pos) := by
  rcases hq.eq_or_lt with h0 | hpos
  · subst h0
    simp
  · have hp0 : ENNReal.ofReal q ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hpos
    have key := (IsGaussian.memLp_id (stdGaussian Pos) (ENNReal.ofReal q)
      ENNReal.ofReal_ne_top).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hq] using key

theorem integrable_norm_rpow_gaussPos {q : ℝ} (hq : 0 ≤ q) (h : ℝ≥0) :
    Integrable (fun y : Pos => ‖y‖ ^ q) (gaussPos h) := by
  rw [integrable_gaussPos_iff (by fun_prop)]
  have := (integrable_norm_rpow_std hq).const_mul (Real.sqrt h ^ q)
  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)).symm

theorem integral_norm_gaussPos (h : ℝ≥0) (q : ℝ) :
    ∫ y, ‖y‖ ^ q ∂(gaussPos h) = (h : ℝ) ^ (q / 2) * ∫ x, ‖x‖ ^ q ∂(stdGaussian Pos) := by
  rw [integral_gaussPos_eq (by fun_prop)]
  have e : ∀ z : Pos, ‖Real.sqrt h • z‖ ^ q = Real.sqrt h ^ q * ‖z‖ ^ q := by
    intro z
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
  simp only [e]
  rw [integral_const_mul]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg h)]
  congr 1
  ring

theorem integral_inner_std (c : Pos) : ∫ z, inner ℝ c z ∂(stdGaussian Pos) = 0 := by
  have := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := stdGaussian Pos)) c
  simp only [id_eq, integral_id_stdGaussian, inner_zero_right] at this
  exact this

theorem integral_inner_mul_std (c c' : Pos) :
    ∫ z, inner ℝ c z * inner ℝ c' z ∂(stdGaussian Pos) = inner ℝ c c' := by
  have h2 : MemLp id 2 (stdGaussian Pos) := IsGaussian.memLp_id _ 2 (by simp)
  have := covarianceBilin_apply h2 c c'
  rw [covarianceBilin_stdGaussian] at this
  simp only [id_eq, integral_id_stdGaussian, sub_zero] at this
  exact this.symm

theorem integral_inner_gaussPos (c : Pos) (h : ℝ≥0) :
    ∫ y, inner ℝ c y ∂(gaussPos h) = 0 := by
  rw [integral_gaussPos_eq (by fun_prop)]
  simp only [real_inner_smul_right]
  rw [integral_const_mul, integral_inner_std, mul_zero]

theorem integral_inner_mul_gaussPos (c c' : Pos) (h : ℝ≥0) :
    ∫ y, inner ℝ c y * inner ℝ c' y ∂(gaussPos h) = (h : ℝ) * inner ℝ c c' := by
  rw [integral_gaussPos_eq (by fun_prop)]
  have hh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt (NNReal.coe_nonneg h)
  have e : ∀ z : Pos, inner ℝ c (Real.sqrt h • z) * inner ℝ c' (Real.sqrt h • z)
      = (h : ℝ) * (inner ℝ c z * inner ℝ c' z) := by
    intro z
    rw [real_inner_smul_right, real_inner_smul_right]
    linear_combination (inner ℝ c z * inner ℝ c' z) * hh
  simp only [e]
  rw [integral_const_mul, integral_inner_mul_std]

theorem integrable_inner_gaussPos (c : Pos) (h : ℝ≥0) :
    Integrable (fun y : Pos => inner ℝ c y) (gaussPos h) := by
  have h1 : Integrable (fun y : Pos => ‖y‖) (gaussPos h) := by
    simpa using integrable_norm_rpow_gaussPos (q := 1) zero_le_one h
  refine Integrable.mono' (h1.const_mul ‖c‖) (continuous_const.inner continuous_id).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  exact norm_inner_le_norm c y

/-- Evaluation of a function of one particle under the product Gaussian. -/
theorem integral_eval_pi {N : ℕ} (h : ℝ≥0) {f : Pos → ℝ} (hf : Measurable f) (i : Fin N) :
    ∫ x, f (x i) ∂(Measure.pi fun _ : Fin N => gaussPos h) = ∫ y, f y ∂(gaussPos h) := by
  have hm := (measurePreserving_eval (fun _ : Fin N => gaussPos h) i).map_eq
  rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]
  exact congrArg (fun μ : Measure Pos => ∫ y, f y ∂μ) hm

theorem integrable_eval_pi {N : ℕ} (h : ℝ≥0) {f : Pos → ℝ} (hf : Measurable f) (i : Fin N) :
    Integrable (fun x : Fin N → Pos => f (x i)) (Measure.pi fun _ : Fin N => gaussPos h) ↔
      Integrable f (gaussPos h) :=
  (measurePreserving_eval (fun _ : Fin N => gaussPos h) i).integrable_comp
    hf.aestronglyMeasurable

/-- Independence across particles, mean-zero products for distinct particles. -/
theorem integral_inner_pi {N : ℕ} (h : ℝ≥0) (c c' : Pos) {i j : Fin N} (hij : i ≠ j) :
    ∫ x : Fin N → Pos, inner ℝ c (x i) * inner ℝ c' (x j)
      ∂(Measure.pi fun _ : Fin N => gaussPos h) = 0 := by
  have hind0 := iIndepFun_pi (μ := fun _ : Fin N => gaussPos h) (X := fun _ : Fin N => (id : Pos → Pos))
    (fun _ => aemeasurable_id)
  have hind : IndepFun (fun x : Fin N → Pos => x i) (fun x : Fin N → Pos => x j)
      (Measure.pi fun _ : Fin N => gaussPos h) := hind0.indepFun hij
  have hind' := hind.comp (φ := fun y : Pos => inner ℝ c y) (ψ := fun y : Pos => inner ℝ c' y)
    (continuous_const.inner continuous_id).measurable (continuous_const.inner continuous_id).measurable
  have hA : Measurable (fun y : Pos => inner ℝ c y) := (continuous_const.inner continuous_id).measurable
  have hB : Measurable (fun y : Pos => inner ℝ c' y) := (continuous_const.inner continuous_id).measurable
  have key : ∫ x : Fin N → Pos, inner ℝ c (x i) * inner ℝ c' (x j)
      ∂(Measure.pi fun _ : Fin N => gaussPos h) =
      (∫ x : Fin N → Pos, inner ℝ c (x i) ∂(Measure.pi fun _ : Fin N => gaussPos h)) *
        ∫ x : Fin N → Pos, inner ℝ c' (x j) ∂(Measure.pi fun _ : Fin N => gaussPos h) :=
    ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind'
      ((hA.comp (measurable_pi_apply i)).aestronglyMeasurable)
      ((hB.comp (measurable_pi_apply j)).aestronglyMeasurable)
  rw [key, integral_eval_pi h hA i, integral_eval_pi h hB j, integral_inner_gaussPos, zero_mul]

end gauss

section law

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

theorem nnDist_add_val (t h : ℝ≥0) : nnDist (t + h).val t.val = h := by
  simp only [nnDist, Real.dist_eq]
  apply NNReal.eq
  show |((t + h : ℝ≥0) : ℝ) - (t : ℝ)| = (h : ℝ)
  rw [NNReal.coe_add, add_sub_cancel_left]
  exact abs_of_nonneg (NNReal.coe_nonneg h)

theorem measurable_coord (i : Fin 3) : Measurable (fun w : C(ℝ≥0, Pos) => fun s : ℝ≥0 => w s i) :=
  measurable_pi_iff.2 fun s => (measurable_coordPos i).comp (ContinuousMap.measurable_eval s)

theorem law_coord_delta_one {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t h : ℝ≥0)
    (i : Fin 3) : W.map (fun w : C(ℝ≥0, Pos) => w (t + h) i - w t i) = gaussianReal 0 h := by
  have hl := (hW.isBrownianReal_coord i).toIsPreBrownianReal.hasLaw_sub (t + h) t
  rw [nnDist_add_val] at hl
  exact hl.map_eq

theorem law_coord_delta {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t h : ℝ≥0) :
    W.map (fun w : C(ℝ≥0, Pos) => fun j : Fin 3 => w (t + h) j - w t j) =
      Measure.pi (fun _ : Fin 3 => gaussianReal 0 h) := by
  haveI := hW.isProbabilityMeasure
  have hg : ∀ _ : Fin 3, Measurable (fun f : ℝ≥0 → ℝ => f (t + h) - f t) :=
    fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hind := hW.iIndepFun_coord.comp (fun _ : Fin 3 => fun f : ℝ≥0 → ℝ => f (t + h) - f t)
    (fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hmeas : ∀ i : Fin 3,
      Measurable ((fun f : ℝ≥0 → ℝ => f (t + h) - f t) ∘
        (fun w : C(ℝ≥0, Pos) => fun s : ℝ≥0 => w s i)) :=
    fun i => (hg i).comp (measurable_coord i)
  have hmap := iIndepFun.map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable) hind
  have e : (fun w : C(ℝ≥0, Pos) => fun j : Fin 3 => w (t + h) j - w t j) =
      fun w => fun i => ((fun f : ℝ≥0 → ℝ => f (t + h) - f t) ∘
        (fun w : C(ℝ≥0, Pos) => fun s : ℝ≥0 => w s i)) w := rfl
  rw [e, hmap]
  congr 1
  funext i
  exact law_coord_delta_one hW t h i

theorem measurable_delta (t h : ℝ≥0) :
    Measurable (fun w : C(ℝ≥0, Pos) => w (t + h) - w t) :=
  (ContinuousMap.measurable_eval (t + h)).sub (ContinuousMap.measurable_eval t)

theorem law_delta {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t h : ℝ≥0) :
    W.map (fun w : C(ℝ≥0, Pos) => w (t + h) - w t) = gaussPos h := by
  have e : (fun w : C(ℝ≥0, Pos) => w (t + h) - w t) =
      (WithLp.toLp 2 : (Fin 3 → ℝ) → Pos) ∘
        (fun w : C(ℝ≥0, Pos) => fun j : Fin 3 => w (t + h) j - w t j) := by
    funext w
    ext j
    simp
  have hm : Measurable (fun w : C(ℝ≥0, Pos) => fun j : Fin 3 => w (t + h) j - w t j) :=
    measurable_pi_iff.2 fun j => (measurable_coordPos j).comp (measurable_delta t h)
  rw [e, ← Measure.map_map (WithLp.measurable_toLp 2 _) hm, law_coord_delta hW t h,
    gaussPos_eq]

/-- The law of the increments of `N` particles under the Wiener product measure. -/
theorem law_incr_noise {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t h : ℝ≥0) :
    (Measure.pi fun _ : Fin N => W).map
      (fun q : Fin N → C(ℝ≥0, Pos) => fun i => q i (t + h) - q i t) =
      Measure.pi (fun _ : Fin N => gaussPos h) := by
  haveI := hW.isProbabilityMeasure
  rw [show (fun q : Fin N → C(ℝ≥0, Pos) => fun i => q i (t + h) - q i t) =
      fun q i => (fun w : C(ℝ≥0, Pos) => w (t + h) - w t) (q i) from rfl,
    Measure.pi_map_pi (fun _ => (measurable_delta t h).aemeasurable)]
  congr 1
  funext i
  exact law_delta hW t h

/-- Blueprint D3, `law_incr`: the increments of the noise of all particles are i.i.d. Gaussians. -/
theorem law_incr {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (t h : ℝ≥0) :
    (Pr (N := N) ν W).map (incr t h) = Measure.pi (fun _ : Fin N => gaussPos h) := by
  haveI := hW.isProbabilityMeasure
  rw [← law_incr_noise hW t h]
  have hF := measurable_incr_noise (N := N) t h
  have hincr : (incr (U := U) t h) =
      (fun q : Fin N → C(ℝ≥0, Pos) => fun i => q i (t + h) - q i t) ∘ Prod.snd := rfl
  rw [hincr, ← Measure.map_map hF measurable_snd, Pr, Measure.map_snd_prod, measure_univ, one_smul]

theorem integral_incr_eq {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (t h : ℝ≥0) {F : (Fin N → Pos) → ℝ} (hF : Measurable F) :
    ∫ p, F (incr t h p) ∂(Pr ν W) = ∫ x, F x ∂(Measure.pi fun _ : Fin N => gaussPos h) := by
  rw [← law_incr (ν := ν) hW t h]
  exact (integral_map (measurable_incr t h).aemeasurable hF.aestronglyMeasurable).symm

theorem integrable_incr_iff {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (t h : ℝ≥0) {F : (Fin N → Pos) → ℝ} (hF : Measurable F) :
    Integrable (fun p => F (incr t h p)) (Pr ν W) ↔
      Integrable F (Measure.pi fun _ : Fin N => gaussPos h) := by
  rw [← law_incr (ν := ν) hW t h]
  exact (integrable_map_measure hF.aestronglyMeasurable (measurable_incr t h).aemeasurable).symm

/-- Blueprint D3, `integral_mul_incr_inner`. -/
theorem integral_mul_incr_inner {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (t h : ℝ≥0) (i : Fin N) (c : Pos) {G : Samp U N → ℝ}
    (hG : Measurable[filt t] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * inner ℝ c (incr t h p i) ∂(Pr ν W) = 0 := by
  have hH : Measurable (fun x : Fin N → Pos => inner ℝ c (x i)) :=
    (continuous_const.inner (continuous_apply i)).measurable
  have hHi : Integrable (fun p => inner ℝ c (incr t h p i)) (Pr ν W) :=
    (integrable_incr_iff (ν := ν) hW t h hH).2
      ((integrable_eval_pi h (f := fun y : Pos => inner ℝ c y)
        (continuous_const.inner continuous_id).measurable i).2 (integrable_inner_gaussPos c h))
  have h0 : ∫ p, inner ℝ c (incr t h p i) ∂(Pr ν W) = 0 := by
    rw [integral_incr_eq (ν := ν) hW t h hH]
    exact integral_eval_pi h (f := fun y : Pos => inner ℝ c y)
      (continuous_const.inner continuous_id).measurable i |>.trans (integral_inner_gaussPos c h)
  refine (integral_mul_incr hW t h hG hB hH hHi).trans ?_
  rw [h0, mul_zero]

/-- The product of two coordinates of the Gaussian vector is integrable. -/
theorem integrable_inner_mul_pi (h : ℝ≥0) (c c' : Pos) (i j : Fin N) :
    Integrable (fun x : Fin N → Pos => inner ℝ c (x i) * inner ℝ c' (x j))
      (Measure.pi fun _ : Fin N => gaussPos h) := by
  have hm2 : Measurable (fun y : Pos => ‖y‖ ^ (2 : ℝ)) := measurable_norm.pow_const _
  have hg : Integrable (fun x : Fin N → Pos =>
      ‖c‖ * ‖c'‖ * (‖x i‖ ^ (2 : ℝ) + ‖x j‖ ^ (2 : ℝ)))
      (Measure.pi fun _ : Fin N => gaussPos h) :=
    (((integrable_eval_pi h hm2 i).2 (integrable_norm_rpow_gaussPos (q := 2) (by norm_num) h)).add
      ((integrable_eval_pi h hm2 j).2 (integrable_norm_rpow_gaussPos (q := 2) (by norm_num) h))).const_mul
      (‖c‖ * ‖c'‖)
  refine Integrable.mono' hg ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((continuous_const.inner (continuous_apply i)).mul
      (continuous_const.inner (continuous_apply j))).measurable.aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] 
    calc |inner ℝ c (x i)| * |inner ℝ c' (x j)|
        ≤ (‖c‖ * ‖x i‖) * (‖c'‖ * ‖x j‖) :=
          mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _) (abs_nonneg _)
            (by positivity)
      _ ≤ ‖c‖ * ‖c'‖ * (‖x i‖ ^ (2 : ℝ) + ‖x j‖ ^ (2 : ℝ)) := by
          rw [Real.rpow_two, Real.rpow_two]
          nlinarith [two_mul_le_add_sq ‖x i‖ ‖x j‖, norm_nonneg c, norm_nonneg c',
            mul_nonneg (norm_nonneg c) (norm_nonneg c'), norm_nonneg (x i), norm_nonneg (x j)]

/-- Blueprint D3, `integral_mul_incr_inner_mul`. -/
theorem integral_mul_incr_inner_mul {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t h : ℝ≥0) (i j : Fin N) (c c' : Pos)
    {G : Samp U N → ℝ} (hG : Measurable[filt t] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (inner ℝ c (incr t h p i) * inner ℝ c' (incr t h p j)) ∂(Pr ν W)
      = (h : ℝ) * (if i = j then inner ℝ c c' else 0) * ∫ p, G p ∂(Pr ν W) := by
  have hH : Measurable (fun x : Fin N → Pos => inner ℝ c (x i) * inner ℝ c' (x j)) :=
    ((continuous_const.inner (continuous_apply i)).mul
      (continuous_const.inner (continuous_apply j))).measurable
  have hHi : Integrable (fun p => inner ℝ c (incr t h p i) * inner ℝ c' (incr t h p j))
      (Pr ν W) :=
    (integrable_incr_iff (ν := ν) hW t h hH).2 (integrable_inner_mul_pi h c c' i j)
  have h0 : ∫ p, inner ℝ c (incr t h p i) * inner ℝ c' (incr t h p j) ∂(Pr ν W) =
      (if i = j then (h : ℝ) * inner ℝ c c' else 0) := by
    rw [integral_incr_eq (ν := ν) hW t h hH]
    split_ifs with hij
    · subst hij
      exact (integral_eval_pi h (f := fun y : Pos => inner ℝ c y * inner ℝ c' y)
        ((continuous_const.inner continuous_id).mul
          (continuous_const.inner continuous_id)).measurable _).trans
        (integral_inner_mul_gaussPos c c' h)
    · exact integral_inner_pi h c c' hij
  refine (integral_mul_incr hW t h hG hB hH hHi).trans ?_
  rw [h0]
  split_ifs <;> ring

/-- Blueprint D3, `integral_norm_incr_rpow`. -/
theorem integral_norm_incr_rpow {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t h : ℝ≥0) (i : Fin N) (q : ℝ)
    (_hq : 0 ≤ q) :
    ∫ p, ‖incr t h p i‖ ^ q ∂(Pr ν W)
      = (h : ℝ) ^ (q / 2) * ∫ x, ‖x‖ ^ q ∂(stdGaussian Pos) := by
  have hF : Measurable (fun x : Fin N → Pos => ‖x i‖ ^ q) :=
    ((measurable_norm.comp (measurable_pi_apply i)).pow_const q)
  have key := integral_incr_eq (ν := ν) hW t h (F := fun x : Fin N → Pos => ‖x i‖ ^ q) hF
  rw [show (fun p => ‖incr t h p i‖ ^ q) = fun p => (fun x : Fin N → Pos => ‖x i‖ ^ q) (incr t h p)
    from rfl, key]
  rw [integral_eval_pi h (f := fun y : Pos => ‖y‖ ^ q)
    ((measurable_norm.pow_const q)) i]
  exact integral_norm_gaussPos h q

/-- Integrability of the `q`-th power of the norm of one increment. -/
theorem integrable_norm_incr_rpow {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t h : ℝ≥0) (i : Fin N) {q : ℝ}
    (hq : 0 ≤ q) : Integrable (fun p => ‖incr t h p i‖ ^ q) (Pr ν W) := by
  have hF : Measurable (fun x : Fin N → Pos => ‖x i‖ ^ q) :=
    ((measurable_norm.comp (measurable_pi_apply i)).pow_const q)
  exact (integrable_incr_iff hW t h hF).2
    ((integrable_eval_pi h (f := fun y : Pos => ‖y‖ ^ q) (measurable_norm.pow_const q) i).2
      (integrable_norm_rpow_gaussPos hq h))

end law

end VPFPChaos.Dynkin

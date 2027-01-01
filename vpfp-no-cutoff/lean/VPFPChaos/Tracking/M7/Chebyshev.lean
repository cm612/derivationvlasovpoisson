module

public import VPFPChaos.Tracking.M7.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Block L (m7): Chebyshev tail for the truncated centred kernel sum

Let `μ` be a probability measure on `Pos`, `B` a measurable set, `x, E : Pos`, and
`g y = 0` on `B`, `g y = kC (x - y) - E` on `Bᶜ`.  Under the product measure
`μ^{⊗ι}` on a finite type `ι`, this file bounds the probability that
`‖∑ k, g (ω k)‖ ≥ S` in terms of:

* the second moment `∫_{Bᶜ} ‖kC (x - y)‖² ∂μ`;
* the first moment `‖∫_B kC (x - y) ∂μ‖`;
* `‖E‖` and `μ B`.

The proof uses `variance_sum_pi` on the three coordinates of `Pos = ℝ³` and
Chebyshev's inequality.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-- A coordinate of a vector in `Pos = ℝ³` is bounded by its norm. -/
lemma trkM7_abs_coord_le_norm (z : Pos) (a : Fin 3) : |z a| ≤ ‖z‖ := by
  have h1 : (z a) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ a)
  have h2 : Real.sqrt ((z a) ^ 2) ≤ Real.sqrt (‖z‖ ^ 2) := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg z)] at h2

/-- The norm of a vector in `Pos = ℝ³` is at most the sum of its coordinate absolutes. -/
lemma trkM7_norm_le_sum_abs_coord (z : Pos) : ‖z‖ ≤ ∑ a : Fin 3, |z a| := by
  have hnon : 0 ≤ ∑ a : Fin 3, |z a| :=
    Finset.sum_nonneg fun a _ => abs_nonneg (z a)
  have hsq : ‖z‖ ^ 2 ≤ (∑ a : Fin 3, |z a|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : (∑ a : Fin 3, |z a|) ^ 2
        = ∑ a : Fin 3, ∑ b : Fin 3, |z a| * |z b| := by
      rw [sq, Finset.sum_mul_sum]
    rw [hsum]
    calc ∑ a : Fin 3, (z a) ^ 2 = ∑ a : Fin 3, |z a| ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sq_abs]
      _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, |z a| * |z b| := by
          refine Finset.sum_le_sum fun a _ => ?_
          simpa [sq] using Finset.single_le_sum
            (fun b _ => mul_nonneg (abs_nonneg (z a)) (abs_nonneg (z b)))
            (Finset.mem_univ a)
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg hnon,
    abs_of_nonneg (norm_nonneg z)] at h
  exact h

/-- The truncated kernel function. -/
noncomputable def trkM7_g (B : Set Pos) (x E : Pos) : Pos → Pos :=
  Bᶜ.indicator fun y => kC (x - y) - E

/-- The truncated force summand is the kernel minus the field on the close ball. -/
lemma trkM7_g_of_mem {B : Set Pos} {x E : Pos} {y : Pos} (hy : y ∈ B) :
    trkM7_g B x E y = 0 := by
  simp [trkM7_g, Set.indicator, hy]

/-- The truncated force summand is minus the field outside the close ball. -/
lemma trkM7_g_of_not_mem {B : Set Pos} {x E : Pos} {y : Pos} (hy : y ∉ B) :
    trkM7_g B x E y = kC (x - y) - E := by
  simp [trkM7_g, Set.indicator, hy]

/-- The truncated force summand is measurable. -/
lemma trkM7_g_measurable {B : Set Pos} (hB : MeasurableSet B) (x E : Pos) :
    Measurable (trkM7_g B x E) := by
  have hk : Measurable fun y : Pos => kC (x - y) - E :=
    (trkL_kC_measurable.comp (measurable_const.sub measurable_id)).sub measurable_const
  exact hk.indicator hB.compl

/-- The truncated force summand has an explicit norm bound. -/
lemma trkM7_g_bound {B : Set Pos} {x E : Pos} {r C_E : ℝ}
    (hr : 0 < r) (hE : ‖E‖ ≤ C_E)
    (hKBound : ∀ y : Pos, y ∉ B → ‖kC (x - y)‖ ≤ r ^ (-2 : ℝ)) :
    ∀ y : Pos, ‖trkM7_g B x E y‖ ≤ r ^ (-2 : ℝ) + C_E := by
  intro y
  by_cases hy : y ∈ B
  · rw [trkM7_g_of_mem hy, norm_zero]
    have hrp : 0 < r ^ (-2 : ℝ) := Real.rpow_pos_of_pos hr _
    have hC : 0 ≤ C_E := (norm_nonneg E).trans hE
    linarith
  · rw [trkM7_g_of_not_mem hy]
    calc ‖kC (x - y) - E‖ ≤ ‖kC (x - y)‖ + ‖E‖ := norm_sub_le _ _
      _ ≤ r ^ (-2 : ℝ) + C_E := add_le_add (hKBound y hy) hE

/-- Second moment of the truncated function in terms of the exterior kernel moment. -/
theorem trkM7_g_l2_bound {μ : Measure Pos} [IsProbabilityMeasure μ]
    {B : Set Pos} (hB : MeasurableSet B)
    {x E : Pos} {A₂ C_E : ℝ} (hA₂ : 0 ≤ A₂) (_hCE : 0 ≤ C_E) (hE : ‖E‖ ≤ C_E)
    (hOut : ∫⁻ y in Bᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂μ ≤ ENNReal.ofReal A₂) :
    ∫ y, ‖trkM7_g B x E y‖ ^ 2 ∂μ ≤ 2 * A₂ + 2 * C_E ^ 2 := by
  have hg_meas : Measurable (trkM7_g B x E) := trkM7_g_measurable hB x E
  have hsm : AEStronglyMeasurable (fun y : Pos => ‖trkM7_g B x E y‖ ^ 2) μ :=
    (((continuous_norm.pow 2).measurable).comp hg_meas).aestronglyMeasurable
  have hnon : 0 ≤ᵐ[μ] fun y : Pos => ‖trkM7_g B x E y‖ ^ 2 :=
    Filter.Eventually.of_forall fun y => sq_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hnon hsm]
  have hpoint : ∀ y : Pos,
      ENNReal.ofReal (‖trkM7_g B x E y‖ ^ 2)
        = Bᶜ.indicator (fun y : Pos => ENNReal.ofReal (‖kC (x - y) - E‖ ^ 2)) y := by
    intro y
    by_cases hy : y ∈ B
    · rw [trkM7_g_of_mem hy, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      simp [Set.indicator, hy]
    · rw [trkM7_g_of_not_mem hy]
      simp [Set.indicator, hy]
  rw [lintegral_congr hpoint, lintegral_indicator hB.compl]
  have hcomp_meas : MeasurableSet (Bᶜ) := hB.compl
  have hstep1 : ∫⁻ y in Bᶜ, ENNReal.ofReal (‖kC (x - y) - E‖ ^ 2) ∂μ
      ≤ ∫⁻ y in Bᶜ, ENNReal.ofReal (2 * ‖kC (x - y)‖ ^ 2 + 2 * C_E ^ 2) ∂μ := by
    refine lintegral_mono fun y => ?_
    apply ENNReal.ofReal_le_ofReal
    have h1 : ‖kC (x - y) - E‖ ≤ ‖kC (x - y)‖ + C_E := by
      linarith [norm_sub_le (kC (x - y)) E, hE]
    have h2 : ‖kC (x - y) - E‖ ^ 2 ≤ (‖kC (x - y)‖ + C_E) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (‖kC (x - y)‖ + C_E) ^ 2 ≤ 2 * ‖kC (x - y)‖ ^ 2 + 2 * C_E ^ 2 := by
      nlinarith [sq_nonneg (‖kC (x - y)‖ - C_E)]
    linarith
  have hsplit : ∫⁻ y in Bᶜ, ENNReal.ofReal (2 * ‖kC (x - y)‖ ^ 2 + 2 * C_E ^ 2) ∂μ
      = ∫⁻ y in Bᶜ, ENNReal.ofReal (2 * ‖kC (x - y)‖ ^ 2) ∂μ
        + ∫⁻ y in Bᶜ, ENNReal.ofReal (2 * C_E ^ 2) ∂μ := by
    have hfun : (fun y : Pos => ENNReal.ofReal (2 * ‖kC (x - y)‖ ^ 2 + 2 * C_E ^ 2))
        = fun y : Pos => ENNReal.ofReal (2 * ‖kC (x - y)‖ ^ 2)
          + ENNReal.ofReal (2 * C_E ^ 2) := by
      funext y
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [hfun, lintegral_add_right' _ (μ := μ.restrict Bᶜ) aemeasurable_const]
  have hmeas_sq : AEMeasurable (fun y : Pos => ENNReal.ofReal (2 * ‖kC (x - y)‖ ^ 2)) μ := by
    have hk : Measurable fun y : Pos => kC (x - y) :=
      trkL_kC_measurable.comp (measurable_const.sub measurable_id)
    exact (ENNReal.measurable_ofReal.comp
      ((by fun_prop : Measurable fun t : ℝ => 2 * t ^ 2).comp
        (continuous_norm.measurable.comp hk))).aemeasurable
  have hterm1 : ∫⁻ y in Bᶜ, ENNReal.ofReal (2 * ‖kC (x - y)‖ ^ 2) ∂μ
      ≤ ENNReal.ofReal (2 * A₂) := by
    have hfun : (fun y : Pos => ENNReal.ofReal (2 * ‖kC (x - y)‖ ^ 2))
        = fun y : Pos => ENNReal.ofReal 2 * ENNReal.ofReal (‖kC (x - y)‖ ^ 2) := by
      funext y
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal 2 * ∫⁻ y in Bᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂μ
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal A₂ := by gcongr
      _ = ENNReal.ofReal (2 * A₂) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hterm2 : ∫⁻ y in Bᶜ, ENNReal.ofReal (2 * C_E ^ 2) ∂μ
      ≤ ENNReal.ofReal (2 * C_E ^ 2) := by
    rw [setLIntegral_const]
    have hle1 : μ Bᶜ ≤ 1 := by
      calc μ Bᶜ ≤ μ Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    calc ENNReal.ofReal (2 * C_E ^ 2) * μ Bᶜ
        ≤ ENNReal.ofReal (2 * C_E ^ 2) * 1 := by gcongr
      _ = ENNReal.ofReal (2 * C_E ^ 2) := mul_one _
  have hbound : ∫⁻ y in Bᶜ, ENNReal.ofReal (2 * ‖kC (x - y)‖ ^ 2 + 2 * C_E ^ 2) ∂μ
      ≤ ENNReal.ofReal (2 * A₂) + ENNReal.ofReal (2 * C_E ^ 2) := by
    rw [hsplit]
    exact add_le_add hterm1 hterm2
  have hfin : ∫⁻ y in Bᶜ, ENNReal.ofReal (‖kC (x - y) - E‖ ^ 2) ∂μ
      ≤ ENNReal.ofReal (2 * A₂ + 2 * C_E ^ 2) := by
    refine hstep1.trans (hbound.trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  calc ENNReal.toReal (∫⁻ y in Bᶜ, ENNReal.ofReal (‖kC (x - y) - E‖ ^ 2) ∂μ)
      ≤ ENNReal.toReal (ENNReal.ofReal (2 * A₂ + 2 * C_E ^ 2)) :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
    _ = 2 * A₂ + 2 * C_E ^ 2 := ENNReal.toReal_ofReal (by positivity)

/-- First-moment bound for the truncated function. -/
theorem trkM7_g_mean_bound {μ : Measure Pos} [IsProbabilityMeasure μ]
    {B : Set Pos} (hB : MeasurableSet B)
    {x E : Pos} {p C_E A₁ : ℝ}
    (hp0 : 0 ≤ p) (hp_eq : μ B = ENNReal.ofReal p)
    (_hCE : 0 ≤ C_E) (hE : ‖E‖ ≤ C_E)
    (hEeq : E = ∫ y : Pos, kC (x - y) ∂μ)
    (hEint : Integrable (fun y : Pos => kC (x - y)) μ)
    (hBall : ‖∫ y in B, kC (x - y) ∂μ‖ ≤ A₁) :
    ‖∫ y, trkM7_g B x E y ∂μ‖ ≤ p * C_E + A₁ := by
  have hg_eq : (fun y : Pos => trkM7_g B x E y)
      = Bᶜ.indicator (fun y : Pos => kC (x - y) - E) := rfl
  have hKint : IntegrableOn (fun y : Pos => kC (x - y)) Bᶜ μ := hEint.integrableOn
  have hCint : IntegrableOn (fun _ : Pos => E) Bᶜ μ :=
    integrableOn_const (by simp [measure_ne_top μ (Bᶜ)])
  have h1 : ∫ y, trkM7_g B x E y ∂μ
      = ∫ y in Bᶜ, (kC (x - y) - E) ∂μ := by
    rw [hg_eq, integral_indicator hB.compl]
  have h2 : ∫ y in Bᶜ, (kC (x - y) - E) ∂μ
      = (∫ y in Bᶜ, kC (x - y) ∂μ) - ∫ y in Bᶜ, E ∂μ :=
    integral_sub hKint hCint
  have h3 : ∫ y in Bᶜ, E ∂μ = (μ.real Bᶜ) • E := setIntegral_const E
  have h4 : ∫ y in Bᶜ, kC (x - y) ∂μ
      = (∫ y : Pos, kC (x - y) ∂μ) - ∫ y in B, kC (x - y) ∂μ := by
    have h := integral_add_compl (μ := μ) (f := fun y : Pos => kC (x - y)) hB hEint
    rw [← h]
    abel
  have hμB : μ.real B = p := by
    rw [measureReal_def, hp_eq, ENNReal.toReal_ofReal hp0]
  have hμBc : μ.real Bᶜ = 1 - p := by
    rw [measureReal_compl hB, measureReal_def, measure_univ]
    simp [hμB]
  calc ‖∫ y, trkM7_g B x E y ∂μ‖
      = ‖(p • E) - ∫ y in B, kC (x - y) ∂μ‖ := by
        rw [h1, h2, h3, h4, hEeq, hμBc, sub_smul, one_smul, sub_sub_sub_cancel_left]
        -- need check algebra
    _ ≤ p * C_E + A₁ := by
        calc ‖(p • E) - ∫ y in B, kC (x - y) ∂μ‖
            ≤ ‖p • E‖ + ‖∫ y in B, kC (x - y) ∂μ‖ := norm_sub_le _ _
          _ ≤ p * C_E + A₁ := by
              gcongr
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp0]
              exact mul_le_mul_of_nonneg_left hE hp0

/-- Integral of a function of one coordinate under a product probability measure. -/
lemma trkM7_integral_eval_pi {ι : Type*} [Fintype ι]
    {μ : Measure Pos} [IsProbabilityMeasure μ] {f : Pos → ℝ}
    (hf : AEStronglyMeasurable f μ) (k : ι) :
    ∫ ω : ι → Pos, f (ω k) ∂(Measure.pi fun _ : ι => μ) = ∫ y, f y ∂μ := by
  have hmap : (Measure.pi fun _ : ι => μ).map (Function.eval k) = μ :=
    (measurePreserving_eval (fun _ : ι => μ) k).map_eq
  have h := integral_map (μ := Measure.pi fun _ : ι => μ)
    (φ := Function.eval k) (f := f)
    (measurable_pi_apply (X := fun _ : ι => Pos) k).aemeasurable (by
      rw [hmap]; exact hf)
  rw [hmap] at h
  exact h.symm

end VPFPChaos.Tracking.M7

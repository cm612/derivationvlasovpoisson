module

public import RieszChaos.ProofsB.StrongProfile.SFGauss
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.ProofsB.RieszFlowAux
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Riesz-kernel integral bounds against Gaussian majorants

For `1 < α < 2` and `c > 0` we prove uniform bounds, in the base point `x`,

`∫ |K_α(x-y)| e^{-c|y|²} dy ≤ C`,  `∫ |∇K_α(x-y)| e^{-c|y|²} dy ≤ C`.

These are the kernel estimates needed for the short-time contraction of the
field map.  The singular part is integrable because `α < 2`; the far part is
bounded by the Gaussian integral.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

lemma spGaussIntegral (c : ℝ) (hc : 0 < c) :
    (∫ z : Pos, Real.exp (-c * ‖z‖ ^ 2)) = (Real.pi / c) ^ (3 / 2 : ℝ) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Pos) (b := c) hc
  simpa using h

lemma spGaussIntegrable (c : ℝ) (hc : 0 < c) :
    Integrable (fun z : Pos => Real.exp (-c * ‖z‖ ^ 2)) volume := by
  have hcplx : Integrable (fun z : Pos =>
      Complex.exp (-(c : ℂ) * ((↑‖z‖ : ℂ) ^ 2) + 0 * (inner ℝ (0 : Pos) z : ℂ))) volume := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Pos)
      (b := (c : ℂ)) (c := 0) (w := 0) (by simpa using hc)
    simpa using h
  have hn := hcplx.norm
  have hnorm : (fun z : Pos =>
      ‖Complex.exp (-(c : ℂ) * ((↑‖z‖ : ℂ) ^ 2) + 0 * (inner ℝ (0 : Pos) z : ℂ))‖)
      = fun z : Pos => Real.exp (-c * ‖z‖ ^ 2) := by
    funext z
    rw [Complex.norm_exp]
    have hcast : ((↑‖z‖ : ℂ) ^ 2) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow]
    have hre : (-(c : ℂ) * ((↑‖z‖ : ℂ) ^ 2) + 0 * (inner ℝ (0 : Pos) z : ℂ)).re =
        -c * ‖z‖ ^ 2 := by
      rw [zero_mul, add_zero, hcast]
      have hcast2 : -(c : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) = ((-c * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast2, Complex.ofReal_re]
    rw [hre]
  rwa [hnorm] at hn

/-- Uniform `L¹` bound for the Riesz kernel against a Gaussian majorant. -/
lemma spKernelIntegralBound {α c : ℝ} (hα : 1 < α) (hα2 : α < 2) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖rieszKernel α (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) volume) ∧
      (∀ x : Pos,
        (∫ y : Pos, ‖rieszKernel α (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) ≤ C) := by
  -- The majorant is the near-ball singular kernel plus the full Gaussian.
  let g : Pos → ℝ := fun z => (Metric.ball (0 : Pos) 1).indicator (fun z : Pos => ‖z‖ ^ (-α)) z
  have hg_intOn : IntegrableOn (fun z : Pos => ‖z‖ ^ (-α)) (Metric.ball (0 : Pos) 1) volume :=
    CoulombCutoff.integrableOn_rpow_norm_ball (s := α) (by linarith) (by norm_num)
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hg_intOn
  let G : Pos → ℝ := fun y => Real.exp (-c * ‖y‖ ^ 2)
  have hG_int : Integrable G volume := spGaussIntegrable c hc
  -- Constant value of the near-ball integral.
  let C₁ : ℝ := ∫ z : Pos, g z
  have hC₁0 : 0 ≤ C₁ := integral_nonneg fun z => by
    simp only [g]
    by_cases hz : z ∈ Metric.ball (0 : Pos) 1
    · simp [g, hz]; positivity
    · simp [g, hz]
  have hC_total : 0 ≤ C₁ + (Real.pi / c) ^ (3 / 2 : ℝ) := by
    have hpi : 0 ≤ (Real.pi / c) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (div_pos Real.pi_pos hc).le _
    linarith
  have key : ∀ x : Pos,
      Integrable (fun y : Pos => ‖rieszKernel α (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) volume ∧
      (∫ y : Pos, ‖rieszKernel α (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) ≤
        C₁ + (Real.pi / c) ^ (3 / 2 : ℝ) := by
    intro x
    -- Majorant for the fixed `x`.
    let m : Pos → ℝ := fun y => g (x - y) + G y
    have hm_int : Integrable m volume := by
      have hg_shift : Integrable (fun y : Pos => g (x - y)) volume := by
        have := hg_int.comp_sub_left x
        simpa [Function.comp_def] using this
      exact hg_shift.add hG_int
    have hm_nonneg : ∀ y, 0 ≤ m y := by
      intro y
      have h1 : 0 ≤ g (x - y) := by
        simp only [g]
        by_cases hz : x - y ∈ Metric.ball (0 : Pos) 1
        · rw [Set.indicator_of_mem hz]; positivity
        · rw [Set.indicator_of_notMem hz]
      have h2 : 0 ≤ G y := (Real.exp_pos _).le
      exact add_nonneg h1 h2
    -- Pointwise domination of the integrand.
    have hdom : ∀ y : Pos,
        ‖rieszKernel α (x - y)‖ * G y ≤ m y := by
      intro y
      by_cases hmem : y ∈ Metric.ball x 1
      · have hmem' : ‖x - y‖ < 1 := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hmem
        have hz : x - y ∈ Metric.ball (0 : Pos) 1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hmem'
        have h1 : ‖rieszKernel α (x - y)‖ ≤ ‖x - y‖ ^ (-α) := by
          by_cases hxy : x - y = 0
          · rw [hxy, rieszKernel_zero, norm_zero]
            exact Real.rpow_nonneg (le_refl 0) _
          · rw [norm_rieszKernel α hxy]
        have hgval : g (x - y) = ‖x - y‖ ^ (-α) := by
          simp [g, hz]
        have hGy : G y ≤ 1 := by
          simp only [G]
          exact Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg y, sq_nonneg ‖y‖])
        have hG0 : 0 ≤ G y := (Real.exp_pos _).le
        calc ‖rieszKernel α (x - y)‖ * G y ≤ ‖x - y‖ ^ (-α) * G y := by gcongr
          _ ≤ ‖x - y‖ ^ (-α) * 1 := by gcongr
          _ = g (x - y) := by rw [hgval, mul_one]
          _ ≤ g (x - y) + G y := by linarith [hG0]
      · have hfar : 1 ≤ ‖x - y‖ := by
          simp only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hmem
          exact le_of_not_gt (by simpa [norm_sub_rev] using hmem)
        have hKle1 : ‖rieszKernel α (x - y)‖ ≤ 1 := by
          by_cases hxy : x - y = 0
          · rw [hxy, rieszKernel_zero]; simp
          · rw [norm_rieszKernel α hxy]
            exact Real.rpow_le_one_of_one_le_of_nonpos hfar (by linarith)
        have hg0 : 0 ≤ g (x - y) := by
          simp only [g]
          by_cases hz : x - y ∈ Metric.ball (0 : Pos) 1
          · rw [Set.indicator_of_mem hz]; positivity
          · rw [Set.indicator_of_notMem hz]
        have hG0 : 0 ≤ G y := (Real.exp_pos _).le
        calc ‖rieszKernel α (x - y)‖ * G y ≤ 1 * G y := by gcongr
          _ = G y := one_mul _
          _ ≤ g (x - y) + G y := by linarith
    have hmeas : AEStronglyMeasurable
        (fun y : Pos => ‖rieszKernel α (x - y)‖ * G y) volume := by
      have hK : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
        (RieszChaos.ProofsB.measurable_rieszKernel α).comp (measurable_const.sub measurable_id)
      have hGm : Measurable G := by
        simp only [G]
        exact Real.measurable_exp.comp (measurable_const.mul (measurable_norm.pow_const 2))
      exact (hK.norm.mul hGm).aestronglyMeasurable
    have hdom_norm : ∀ y : Pos,
        ‖‖rieszKernel α (x - y)‖ * G y‖ ≤ m y := by
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      exact hdom y
    have hint_le : Integrable (fun y : Pos => ‖rieszKernel α (x - y)‖ * G y) volume :=
      hm_int.mono' hmeas (Filter.Eventually.of_forall hdom_norm)
    have hmono := integral_mono hint_le hm_int hdom
    have hm_eq : (∫ y : Pos, m y) = C₁ + (Real.pi / c) ^ (3 / 2 : ℝ) := by
      simp only [m]
      rw [integral_add _ _]
      · congr 1
        · -- translation of the near-ball
          have htrans : (∫ y : Pos, g (x - y)) = ∫ z : Pos, g z :=
            integral_sub_left_eq_self g volume x
          exact htrans
        · exact spGaussIntegral c hc
      · have hg_shift : Integrable (fun y : Pos => g (x - y)) volume := by
          have := hg_int.comp_sub_left x
          simpa [Function.comp_def] using this
        exact hg_shift
      · exact hG_int
    exact ⟨hint_le, by linarith⟩
  refine ⟨C₁ + (Real.pi / c) ^ (3 / 2 : ℝ), hC_total, fun x => (key x).1, fun x => (key x).2⟩

/-- Uniform `L¹` bound for the derivative of the Riesz kernel against a
Gaussian majorant, for `1 < α < 2`. -/
lemma spKernelDerivIntegralBound {α c : ℝ} (hα : 1 < α) (hα2 : α < 2) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) volume) ∧
      (∀ x : Pos,
        (∫ y : Pos, ‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) ≤ C) := by
  let g : Pos → ℝ := fun z =>
    (Metric.ball (0 : Pos) 1).indicator (fun z : Pos => (2 + α) * ‖z‖ ^ (-(1 + α))) z
  have hbase_intOn : IntegrableOn (fun z : Pos => ‖z‖ ^ (-(1 + α)))
      (Metric.ball (0 : Pos) 1) volume :=
    CoulombCutoff.integrableOn_rpow_norm_ball (s := 1 + α) (by linarith) (by norm_num)
  have hg_int : Integrable g volume := by
    have h := hbase_intOn.const_mul (2 + α)
    exact (integrable_indicator_iff measurableSet_ball).mpr h
  let G : Pos → ℝ := fun y => Real.exp (-c * ‖y‖ ^ 2)
  have hG_int : Integrable G volume := spGaussIntegrable c hc
  let C₁ : ℝ := ∫ z : Pos, g z
  have hC₁0 : 0 ≤ C₁ := integral_nonneg fun z => by
    simp only [g]
    by_cases hz : z ∈ Metric.ball (0 : Pos) 1
    · simp [g, hz]
      have hαpos : 0 < α := by linarith
      positivity
    · simp [g, hz]
  have hC_total : 0 ≤ C₁ + (2 + α) * (Real.pi / c) ^ (3 / 2 : ℝ) := by
    have hpi : 0 ≤ (Real.pi / c) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (div_pos Real.pi_pos hc).le _
    have hαpos : 0 < α := by linarith
    nlinarith
  have key : ∀ x : Pos,
      Integrable (fun y : Pos => ‖fderiv ℝ (rieszKernel α) (x - y)‖ *
        Real.exp (-c * ‖y‖ ^ 2)) volume ∧
      (∫ y : Pos, ‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) ≤
        C₁ + (2 + α) * (Real.pi / c) ^ (3 / 2 : ℝ) := by
    intro x
    let m : Pos → ℝ := fun y => g (x - y) + (2 + α) * G y
    have hm_int : Integrable m volume := by
      have hg_shift : Integrable (fun y : Pos => g (x - y)) volume := by
        have := hg_int.comp_sub_left x
        simpa [Function.comp_def] using this
      exact hg_shift.add (hG_int.const_mul (2 + α))
    have hdom_ae : ∀ᵐ y : Pos ∂(volume : Measure Pos),
        ‖fderiv ℝ (rieszKernel α) (x - y)‖ * G y ≤ m y := by
      have hne : ∀ᵐ y : Pos ∂(volume : Measure Pos), y ≠ x := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [hne] with y hy
      have hz_ne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      by_cases hmem : y ∈ Metric.ball x 1
      · have hmem' : ‖x - y‖ < 1 := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hmem
        have hz : x - y ∈ Metric.ball (0 : Pos) 1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hmem'
        have hder := RieszChaos.ProofsB.norm_fderiv_rieszKernel_le hα hz_ne
        have hgval : g (x - y) = (2 + α) * ‖x - y‖ ^ (-(1 + α)) := by
          simp [g, hz]
        have hG0 : 0 ≤ G y := (Real.exp_pos _).le
        calc ‖fderiv ℝ (rieszKernel α) (x - y)‖ * G y
            ≤ ((2 + α) * ‖x - y‖ ^ (-(1 + α))) * G y := by gcongr
          _ ≤ ((2 + α) * ‖x - y‖ ^ (-(1 + α))) * 1 := by
              have hGy : G y ≤ 1 := by
                simp only [G]
                exact Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg y, sq_nonneg ‖y‖])
              gcongr
          _ = g (x - y) := by rw [hgval, mul_one]
          _ ≤ g (x - y) + (2 + α) * G y := by
              have : 0 ≤ (2 + α) * G y := by
                have hαpos : 0 < α := by linarith
                positivity
              linarith
      · have hfar : 1 ≤ ‖x - y‖ := by
          simp only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hmem
          exact le_of_not_gt (by simpa [norm_sub_rev] using hmem)
        have hder := RieszChaos.ProofsB.norm_fderiv_rieszKernel_le hα hz_ne
        have hpow : ‖x - y‖ ^ (-(1 + α)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hfar (by linarith)
        have hK : ‖fderiv ℝ (rieszKernel α) (x - y)‖ ≤ 2 + α := by
          have hαpos : 0 < α := by linarith
          calc ‖fderiv ℝ (rieszKernel α) (x - y)‖
              ≤ (2 + α) * ‖x - y‖ ^ (-(1 + α)) := hder
            _ ≤ (2 + α) * 1 := by gcongr
            _ = 2 + α := mul_one _
        have hG0 : 0 ≤ G y := (Real.exp_pos _).le
        have hg0 : 0 ≤ g (x - y) := by
          by_cases hz : x - y ∈ Metric.ball (0 : Pos) 1
          · simp only [g, Set.indicator_of_mem hz]
            have hαpos : 0 < α := by linarith
            positivity
          · simp only [g, Set.indicator_of_notMem hz]
            exact le_rfl
        calc ‖fderiv ℝ (rieszKernel α) (x - y)‖ * G y
            ≤ (2 + α) * G y := by gcongr
          _ ≤ g (x - y) + (2 + α) * G y := by linarith
    have hmeas : AEStronglyMeasurable
        (fun y : Pos => ‖fderiv ℝ (rieszKernel α) (x - y)‖ * G y) volume := by
      have hKmeas : Measurable (fun y : Pos => fderiv ℝ (rieszKernel α) (x - y)) :=
        (measurable_fderiv ℝ (rieszKernel α)).comp (measurable_const.sub measurable_id)
      have hGm : Measurable G := by
        simp only [G]
        exact Real.measurable_exp.comp (measurable_const.mul (measurable_norm.pow_const 2))
      exact (hKmeas.norm.mul hGm).aestronglyMeasurable
    have hdom_norm : ∀ᵐ y : Pos ∂(volume : Measure Pos),
        ‖‖fderiv ℝ (rieszKernel α) (x - y)‖ * G y‖ ≤ m y := by
      filter_upwards [hdom_ae] with y hy
      rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    have hint_le : Integrable (fun y : Pos => ‖fderiv ℝ (rieszKernel α) (x - y)‖ * G y) volume :=
      hm_int.mono' hmeas hdom_norm
    have hmono := integral_mono_ae hint_le hm_int hdom_ae
    have hm_eq : (∫ y : Pos, m y) = C₁ + (2 + α) * (Real.pi / c) ^ (3 / 2 : ℝ) := by
      simp only [m]
      rw [integral_add _ _]
      · congr 1
        · exact integral_sub_left_eq_self g volume x
        · rw [integral_const_mul, spGaussIntegral c hc]
      · have hg_shift : Integrable (fun y : Pos => g (x - y)) volume := by
          have := hg_int.comp_sub_left x
          simpa [Function.comp_def] using this
        exact hg_shift
      · exact hG_int.const_mul (2 + α)
    exact ⟨hint_le, by linarith⟩
  refine ⟨C₁ + (2 + α) * (Real.pi / c) ^ (3 / 2 : ℝ), hC_total,
    fun x => (key x).1, fun x => (key x).2⟩


/-- Uniform `L¹` bound for the singular power `|x-y|^{-(1+α)}` against a
Gaussian majorant, for `1 < α < 2`. -/
lemma spKernelPowerIntegralBound {α c : ℝ} (hα : 1 < α) (hα2 : α < 2) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖x - y‖ ^ (-(1 + α)) * Real.exp (-c * ‖y‖ ^ 2)) volume) ∧
      (∀ x : Pos,
        (∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) * Real.exp (-c * ‖y‖ ^ 2)) ≤ C) := by
  let f : Pos → ℝ := fun z =>
    (Metric.ball (0 : Pos) 1).indicator (fun z : Pos => ‖z‖ ^ (-(1 + α))) z
  have hfOn : IntegrableOn (fun z : Pos => ‖z‖ ^ (-(1 + α)))
      (Metric.ball (0 : Pos) 1) volume :=
    CoulombCutoff.integrableOn_rpow_norm_ball (s := 1 + α) (by linarith) (by norm_num)
  have hf : Integrable f volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hfOn
  let G : Pos → ℝ := fun y => Real.exp (-c * ‖y‖ ^ 2)
  have hG : Integrable G volume := spGaussIntegrable c hc
  let C₁ : ℝ := ∫ z : Pos, f z
  have hC₁0 : 0 ≤ C₁ := integral_nonneg fun z => by
    by_cases hz : z ∈ Metric.ball (0 : Pos) 1
    · simp only [f, Set.indicator_of_mem hz]
      exact Real.rpow_nonneg (norm_nonneg _) _
    · simp only [f, Set.indicator_of_notMem hz]
      exact le_rfl
  have hCtot : 0 ≤ C₁ + (Real.pi / c) ^ (3 / 2 : ℝ) := by
    have hpi : 0 ≤ (Real.pi / c) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (div_pos Real.pi_pos hc).le _
    linarith
  have key : ∀ x : Pos,
      Integrable (fun y : Pos => ‖x - y‖ ^ (-(1 + α)) * Real.exp (-c * ‖y‖ ^ 2)) volume ∧
      (∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) * Real.exp (-c * ‖y‖ ^ 2)) ≤
        C₁ + (Real.pi / c) ^ (3 / 2 : ℝ) := by
    intro x
    have hfshift : Integrable (fun y : Pos => f (x - y)) volume := by
      have := hf.comp_sub_left x
      simpa [Function.comp_def] using this
    let m : Pos → ℝ := fun y => f (x - y) + G y
    have hm : Integrable m volume := hfshift.add hG
    have hdom : ∀ y : Pos, ‖‖x - y‖ ^ (-(1 + α)) * G y‖ ≤ m y := by
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.exp_pos _).le)]
      by_cases hmem : y ∈ Metric.ball x 1
      · have hmem' : ‖x - y‖ < 1 := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hmem
        have hz : x - y ∈ Metric.ball (0 : Pos) 1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hmem'
        have hfval : f (x - y) = ‖x - y‖ ^ (-(1 + α)) := by
          simp [f, hz]
        have hexp : G y ≤ 1 := by
          simp only [G]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖, norm_nonneg y])
        have hG0 : 0 ≤ G y := (Real.exp_pos _).le
        calc ‖x - y‖ ^ (-(1 + α)) * G y ≤ ‖x - y‖ ^ (-(1 + α)) * 1 := by gcongr
          _ = f (x - y) := by rw [hfval, mul_one]
          _ ≤ f (x - y) + G y := by linarith
      · have hfar : 1 ≤ ‖x - y‖ := by
          simp only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hmem
          exact le_of_not_gt (by simpa [norm_sub_rev] using hmem)
        have hp : ‖x - y‖ ^ (-(1 + α)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hfar (by linarith)
        have hf0 : 0 ≤ f (x - y) := by
          by_cases hz : x - y ∈ Metric.ball (0 : Pos) 1
          · simp only [f, Set.indicator_of_mem hz]
            exact Real.rpow_nonneg (norm_nonneg _) _
          · simp only [f, Set.indicator_of_notMem hz]
            exact le_rfl
        have hG0 : 0 ≤ G y := (Real.exp_pos _).le
        calc ‖x - y‖ ^ (-(1 + α)) * G y ≤ 1 * G y := by gcongr
          _ = G y := one_mul _
          _ ≤ f (x - y) + G y := by linarith
    have hmeas : AEStronglyMeasurable
        (fun y : Pos => ‖x - y‖ ^ (-(1 + α)) * G y) volume := by
      have h1 : Measurable (fun y : Pos => ‖x - y‖ ^ (-(1 + α))) := by
        have hnorm : Measurable (fun y : Pos => ‖x - y‖) :=
          measurable_norm.comp (measurable_const.sub measurable_id)
        exact hnorm.pow_const _
      have h2 : Measurable G := by
        simp only [G]
        exact Real.measurable_exp.comp (measurable_const.mul (measurable_norm.pow_const 2))
      exact (h1.mul h2).aestronglyMeasurable
    have hint : Integrable (fun y : Pos => ‖x - y‖ ^ (-(1 + α)) * G y) volume :=
      hm.mono' hmeas (Filter.Eventually.of_forall hdom)
    have hdom' : ∀ y : Pos, ‖x - y‖ ^ (-(1 + α)) * G y ≤ m y := by
      intro y
      have h0 : 0 ≤ ‖x - y‖ ^ (-(1 + α)) * G y :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
      have := hdom y
      rwa [Real.norm_eq_abs, abs_of_nonneg h0] at this
    have hmono := integral_mono hint hm hdom'
    have hm_eq : (∫ y : Pos, m y) = C₁ + (Real.pi / c) ^ (3 / 2 : ℝ) := by
      simp only [m]
      rw [integral_add _ _]
      · congr 1
        · exact integral_sub_left_eq_self f volume x
        · exact spGaussIntegral c hc
      · exact hfshift
      · exact hG
    exact ⟨hint, by linarith⟩
  refine ⟨C₁ + (Real.pi / c) ^ (3 / 2 : ℝ), hCtot,
    fun x => (key x).1, fun x => (key x).2⟩

end RieszChaos.I1

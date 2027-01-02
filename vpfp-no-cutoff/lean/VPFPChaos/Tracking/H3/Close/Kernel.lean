module

public import VPFPChaos.Tracking.H3.Close.H3Residuals
public import VPFPChaos.Tracking.A4.KernelBounds
public import VPFPChaos.Tracking.A4.A4KernelL2
public import VPFPChaos.Tracking.A4.KernelLocal
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Deterministic estimates for the H3 backward kernel `trkH3_Ja`

The H3 block writes its backward test with `trkH3_Ja`, while the A4 support files
prove the corresponding estimates for `trkA4_Ja`.  This module identifies the two
definitions and exposes the deterministic `J_a` bounds in the H3 vocabulary:
supremum, Lipschitz and continuity estimates, pointwise decay, the global
`(a + |y - x|)^{-2}` domination, and the `L^2` bound `∫ J_a^2 ≤ C / a`.  It
also records the finite Gaussian integral in `Pos = ℝ^3` needed by the exterior
weight estimates.  No stochastic process, Dynkin formula or density argument is
used here.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A4

/-- The H3 and A4 rescaled mollifiers agree definitionally. -/
lemma trkH3M7_phiA_eq_trkA4 (φ : Pos → ℝ) (a : ℝ) (x : Pos) :
    trkH3_phiA φ a x = trkA4_phiA φ a x := rfl

/-- The H3 and A4 mollified Coulomb convolutions agree. -/
lemma trkH3M7_kernelConv_eq_trkA4 (φ : Pos → ℝ) (a : ℝ) (x : Pos) :
    trkH3_kernelConv (trkH3_phiA φ a) x = trkA4_convK φ a x := by
  unfold trkH3_kernelConv trkA4_convK
  refine integral_congr_ae ?_
  filter_upwards with y
  rw [trkH3M7_phiA_eq_trkA4]

/-- The H3 backward kernel `trkH3_Ja` is the A4 kernel `trkA4_Ja`. -/
lemma trkH3M7_Ja_eq_trkA4 (φ : Pos → ℝ) (a : ℝ) (y x : Pos) (jc : Fin 3) :
    trkH3_Ja φ a y x jc = trkA4_Ja φ a y x jc := by
  unfold trkH3_Ja trkA4_Ja
  rw [trkH3M7_kernelConv_eq_trkA4]

/-- The H3 mollifier predicate implies the A4 one. -/
lemma trkH3M7_mollifier_to_A4 {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) :
    trkA4_Mollifier φ := by
  rcases hφ with ⟨hnonneg, hrad, hcd, hsupp, hint⟩
  exact ⟨hcd, hnonneg, hrad, hsupp, hint⟩

/-- Uniform pointwise bound for the H3 kernel `J_a`: `‖J_a‖ ≤ C a⁻²`. -/
lemma trkH3M7_Ja_bound {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y x : Pos) (jc : Fin 3),
      ‖trkH3_Ja φ a y x jc‖ ≤ C * a ^ (-(2 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := trkA4_Ja_bound (trkH3M7_mollifier_to_A4 hφ)
  refine ⟨C, hC0, fun a ha y x jc => ?_⟩
  simpa only [trkH3M7_Ja_eq_trkA4] using hC a ha y x jc

/-- The H3 kernel `J_a` is Lipschitz in its second spatial variable with constant `C a⁻³`. -/
lemma trkH3M7_Ja_lipschitz {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y x x' : Pos) (jc : Fin 3),
      |trkH3_Ja φ a y x jc - trkH3_Ja φ a y x' jc| ≤
        C * a ^ (-(3 : ℝ)) * ‖x - x'‖ := by
  obtain ⟨C, hC0, hC⟩ := trkA4_Ja_lipschitz (trkH3M7_mollifier_to_A4 hφ)
  refine ⟨C, hC0, fun a ha y x x' jc => ?_⟩
  simpa only [trkH3M7_Ja_eq_trkA4] using hC a ha y x x' jc

/-- Continuity of the H3 kernel `J_a` in its second spatial variable. -/
lemma trkH3M7_Ja_continuous {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (y : Pos) (jc : Fin 3) :
    Continuous (fun x : Pos => trkH3_Ja φ a y x jc) := by
  have h := trkA4_Ja_continuous (trkH3M7_mollifier_to_A4 hφ) ha y jc
  simpa only [trkH3M7_Ja_eq_trkA4] using h

/-- Pointwise decay of the H3 kernel: `|J_a(y - x)| ≤ 4 |y - x|⁻²` for `a ≤ |y - x|`. -/
lemma trkH3M7_Ja_decay {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {y x : Pos} (hx : a ≤ ‖y - x‖) (jc : Fin 3) :
    ‖trkH3_Ja φ a y x jc‖ ≤ 4 * ‖y - x‖ ^ (-(2 : ℝ)) := by
  rw [trkH3M7_Ja_eq_trkA4]
  exact (PiLp.norm_apply_le (trkA4_convK φ a (y - x)) jc).trans
    (trkA4_convK_decay (trkH3M7_mollifier_to_A4 hφ) ha hx)

/-- Global domination of the H3 kernel by `C (a + |y - x|)⁻²`. -/
lemma trkH3M7_Ja_global_bound {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y x : Pos) (jc : Fin 3),
      ‖trkH3_Ja φ a y x jc‖ ≤ C * (a + ‖y - x‖) ^ (-(2 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := trkA4_convK_global_bound (trkH3M7_mollifier_to_A4 hφ)
  refine ⟨C, hC0, fun a ha y x jc => ?_⟩
  rw [trkH3M7_Ja_eq_trkA4]
  exact (PiLp.norm_apply_le (trkA4_convK φ a (y - x)) jc).trans (hC a ha (y - x))

/-- The squared H3 kernel is integrable and its integral is at most `C a⁻¹`. -/
theorem trkH3M7_Ja_sq_L2 {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y : Pos) (jc : Fin 3),
      Integrable (fun x : Pos => (trkH3_Ja φ a y x jc) ^ 2) volume ∧
        (∫ x : Pos, (trkH3_Ja φ a y x jc) ^ 2) ≤ C * a⁻¹ := by
  obtain ⟨C, hC0, hC⟩ :=
    trkA4_lintegral_Ja_sq_le (trkH3M7_mollifier_to_A4 hφ)
  refine ⟨C, hC0, fun a ha y jc => ?_⟩
  have hcont : Continuous (fun x : Pos => ‖trkH3_Ja φ a y x jc‖ ^ 2) :=
    ((trkH3M7_Ja_continuous hφ ha y jc).norm).pow 2
  have hL2norm : (∫⁻ x : Pos, ENNReal.ofReal (‖trkH3_Ja φ a y x jc‖ ^ 2)) ≤
      ENNReal.ofReal (C * a⁻¹) := by
    simpa only [trkH3M7_Ja_eq_trkA4] using hC a ha y jc
  have hL2sq : (∫⁻ x : Pos, ENNReal.ofReal ((trkH3_Ja φ a y x jc) ^ 2)) ≤
      ENNReal.ofReal (C * a⁻¹) := by
    refine le_trans (le_of_eq ?_) hL2norm
    apply lintegral_congr_ae
    filter_upwards with x
    rw [Real.norm_eq_abs, sq_abs]
  have hne : (∫⁻ x : Pos, ENNReal.ofReal (‖trkH3_Ja φ a y x jc‖ ^ 2)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL2norm
  have hint_norm : Integrable (fun x : Pos => ‖trkH3_Ja φ a y x jc‖ ^ 2) volume :=
    (lintegral_ofReal_ne_top_iff_integrable hcont.aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).1 hne
  have hnorm_eq : (fun x : Pos => ‖trkH3_Ja φ a y x jc‖ ^ 2) =
      fun x : Pos => (trkH3_Ja φ a y x jc) ^ 2 := by
    funext x
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq] at hint_norm
  refine ⟨hint_norm, ?_⟩
  have hlint_eq : ENNReal.ofReal (∫ x : Pos, (trkH3_Ja φ a y x jc) ^ 2) =
      ∫⁻ x : Pos, ENNReal.ofReal ((trkH3_Ja φ a y x jc) ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal hint_norm (Eventually.of_forall fun _ => sq_nonneg _)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 (inv_nonneg.mpr ha.le))).mp
    (hlint_eq.symm ▸ hL2sq)
  exact hreal

/-- The `L²` bound for `J_a` transferred to any measure dominated by `M • volume`. -/
theorem trkH3M7_Ja_sq_integral_le_of_le_smul {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y : Pos) (jc : Fin 3)
      (μ : Measure Pos) (M : ℝ), 0 ≤ M →
      μ ≤ ENNReal.ofReal M • (volume : Measure Pos) →
      Integrable (fun x : Pos => (trkH3_Ja φ a y x jc) ^ 2) μ ∧
        (∫ x : Pos, (trkH3_Ja φ a y x jc) ^ 2 ∂μ) ≤ M * (C * a⁻¹) := by
  obtain ⟨C, hC0, hC⟩ := trkH3M7_Ja_sq_L2 hφ
  refine ⟨C, hC0, fun a ha y jc μ M hM hμ => ?_⟩
  have hcont : Continuous (fun x : Pos => (trkH3_Ja φ a y x jc) ^ 2) :=
    (trkH3M7_Ja_continuous hφ ha y jc).pow 2
  have hlin_vol : (∫⁻ x : Pos,
      ENNReal.ofReal ((trkH3_Ja φ a y x jc) ^ 2) ∂volume) ≤
      ENNReal.ofReal (C * a⁻¹) := by
    obtain ⟨hint_vol, hint_le_vol⟩ := hC a ha y jc
    rw [← ofReal_integral_eq_lintegral_ofReal hint_vol
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hint_le_vol
  have hlin_le : (∫⁻ x : Pos,
      ENNReal.ofReal ((trkH3_Ja φ a y x jc) ^ 2) ∂μ) ≤
      ENNReal.ofReal (M * (C * a⁻¹)) := by
    have hmono := lintegral_mono' hμ (le_refl (fun x : Pos =>
      ENNReal.ofReal ((trkH3_Ja φ a y x jc) ^ 2)))
    rw [lintegral_smul_measure] at hmono
    calc (∫⁻ x : Pos, ENNReal.ofReal ((trkH3_Ja φ a y x jc) ^ 2) ∂μ)
        ≤ ENNReal.ofReal M • (∫⁻ x : Pos,
            ENNReal.ofReal ((trkH3_Ja φ a y x jc) ^ 2) ∂volume) := hmono
      _ ≤ ENNReal.ofReal M • ENNReal.ofReal (C * a⁻¹) := by
          gcongr
      _ = ENNReal.ofReal M * ENNReal.ofReal (C * a⁻¹) := rfl
      _ = ENNReal.ofReal (M * (C * a⁻¹)) := by rw [← ENNReal.ofReal_mul hM]
  have hne : (∫⁻ x : Pos,
      ENNReal.ofReal ((trkH3_Ja φ a y x jc) ^ 2) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin_le
  have hint_mu : Integrable (fun x : Pos => (trkH3_Ja φ a y x jc) ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hcont.measurable.aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)).1 hne
  refine ⟨hint_mu, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hint_mu
    (Eventually.of_forall fun _ => sq_nonneg _)
  have hreal_le : ENNReal.ofReal (∫ x : Pos, (trkH3_Ja φ a y x jc) ^ 2 ∂μ) ≤
      ENNReal.ofReal (M * (C * a⁻¹)) := by
    rw [heq]
    exact hlin_le
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hM (mul_nonneg hC0 (inv_nonneg.mpr ha.le)))).mp hreal_le

/-- Derivative bound in the spatial variable for the H3 kernel. -/
lemma trkH3M7_Ja_fderiv_norm_le {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y z : Pos) (jc : Fin 3),
      ‖fderiv ℝ (fun z : Pos => trkH3_Ja φ a y z jc) z‖ ≤
        C * (a + ‖y - z‖) ^ (-(3 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := trkA4_Ja_fderiv_norm_le (trkH3M7_mollifier_to_A4 hφ)
  refine ⟨C, hC0, fun a ha y z jc => ?_⟩
  have hfun : (fun z : Pos => trkH3_Ja φ a y z jc) =
      fun z : Pos => trkA4_Ja φ a y z jc := by
    funext z
    exact trkH3M7_Ja_eq_trkA4 φ a y z jc
  rw [hfun]
  exact hC a ha y z jc

/-- Uniform-in-point local Lipschitz bound for the H3 kernel in its spatial variable. -/
lemma trkH3M7_Ja_uniform_local_bound {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y : Pos) (jc : Fin 3),
      ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ z z' : Pos, ‖z' - z‖ < ρ →
        |trkH3_Ja φ a y z' jc - trkH3_Ja φ a y z jc| ≤
          C * ((a + ‖y - z‖) ^ (-(3 : ℝ)) + δ) * ‖z' - z‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    trkA4_Ja_uniform_local_bound (trkH3M7_mollifier_to_A4 hφ)
  refine ⟨C, hC0, fun a ha y jc δ hδ => ?_⟩
  obtain ⟨ρ, hρpos, hρ⟩ := hC a ha y jc δ hδ
  refine ⟨ρ, hρpos, fun z z' hz => ?_⟩
  simpa only [trkH3M7_Ja_eq_trkA4] using hρ z z' hz

/-- Integrability of `J_a(·, x)` against any probability measure on positions. -/
lemma trkH3M7_Ja_integrable_prob {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (y : Pos) (jc : Fin 3) {μ : Measure Pos} [IsProbabilityMeasure μ] :
    Integrable (fun x : Pos => trkH3_Ja φ a y x jc) μ := by
  obtain ⟨C, _hC0, hC⟩ := trkH3M7_Ja_bound hφ
  refine Integrable.of_bound (trkH3M7_Ja_continuous hφ ha y jc).aestronglyMeasurable
    (C * a ^ (-(2 : ℝ))) ?_
  filter_upwards with x
  exact hC a ha y x jc

/-- Uniform bound for the expectation of `J_a` against any probability measure. -/
lemma trkH3M7_Ja_integral_abs_le {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y : Pos) (jc : Fin 3)
      (μ : Measure Pos) [IsProbabilityMeasure μ],
      |∫ x : Pos, trkH3_Ja φ a y x jc ∂μ| ≤ C * a ^ (-(2 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := trkH3M7_Ja_bound hφ
  refine ⟨C, hC0, fun a ha y jc μ _hprob => ?_⟩
  have hbound : ∀ᵐ x ∂μ, ‖trkH3_Ja φ a y x jc‖ ≤ C * a ^ (-(2 : ℝ)) :=
    Eventually.of_forall fun x => hC a ha y x jc
  have h := norm_integral_le_of_norm_le_const hbound
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

/-- Exact Gaussian integral in the velocity space `Pos = ℝ^3`. -/
theorem trkH3M7_gaussian_integral (b : ℝ) (hb : 0 < b) :
    (∫ v : Pos, Real.exp (-b * ‖v‖ ^ 2)) = (Real.pi / b) ^ ((3 : ℝ) / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Pos) hb
  have hfin : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  simpa [hfin] using h

/-- Integrability of the Gaussian weight in `Pos = ℝ^3` for positive parameter. -/
theorem trkH3M7_gaussian_integrable (b : ℝ) (hb : 0 < b) :
    Integrable (fun v : Pos => Real.exp (-b * ‖v‖ ^ 2)) volume := by
  have hbC : 0 < ((b : ℂ)).re := by simpa using hb
  have hC : Integrable (fun v : Pos => Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)) volume := by
    have h0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Pos)
      hbC (0 : ℂ) (0 : Pos)
    simpa using h0
  have hR : Integrable (fun v : Pos =>
      (Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)).re) volume := hC.re
  convert hR using 1
  funext v
  rw [← Complex.exp_ofReal_re (-b * ‖v‖ ^ 2)]
  congr 1
  push_cast
  ring

/-- Exact nonnegative integral of the Gaussian weight in `Pos = ℝ^3`. -/
theorem trkH3M7_gaussian_lintegral_eq (b : ℝ) (hb : 0 < b) :
    (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) =
      ENNReal.ofReal ((Real.pi / b) ^ ((3 : ℝ) / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (trkH3M7_gaussian_integrable b hb)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  rw [trkH3M7_gaussian_integral b hb]

/-- Positivity of the Gaussian integral in `Pos = ℝ^3`. -/
theorem trkH3M7_gaussian_integral_pos (b : ℝ) (hb : 0 < b) :
    0 < ∫ v : Pos, Real.exp (-b * ‖v‖ ^ 2) := by
  rw [trkH3M7_gaussian_integral b hb]
  exact Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _

/-- The Gaussian weight has finite nonnegative integral in `Pos = ℝ^3`. -/
theorem trkH3M7_gaussian_lintegral_ne_top (b : ℝ) (hb : 0 < b) :
    (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) ≠ ⊤ := by
  have hint := trkH3M7_gaussian_integrable b hb
  exact (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)).2 hint

end VPFPChaos.Tracking.H3Close

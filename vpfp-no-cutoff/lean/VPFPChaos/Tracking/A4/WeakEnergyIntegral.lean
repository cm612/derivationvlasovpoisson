module

public import VPFPChaos.Tracking.A4.A4WeightAdj
public import VPFPChaos.Tracking.S2.SpatialDensityBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A4 support: weighted energy integrals

This file records the basic Bochner integrability facts for the Gaussian-polynomial
weight `w(z) = (1 + |x|²)^{-m/2} exp(-lam |v|²)` used by the weak backward energy
identity: `w`, `(1 + |v|²) w`, and the absolute adjoint weight coefficient are all
integrable, with bounds uniform in the field and in `0 ≤ ν ≤ 1`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- The A4 weight `w = trkA4_w m lam` is integrable for `m > 3`, `lam > 0`. -/
lemma trkA4_w_integrable {m lam : ℝ} (hm : 3 < m) (hlam : 0 < lam) :
    Integrable (fun z : Phase => trkA4_w m lam z) volume := by
  have hmeas : Measurable (fun z : Phase => trkA4_w m lam z) := by
    unfold trkA4_w
    fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hnn : ∀ z : Phase, 0 ≤ trkA4_w m lam z := fun z => trkA4_w_nonneg m lam z
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
  have hcongr : (∫⁻ z : Phase, ENNReal.ofReal (trkA4_w m lam z)) =
      ∫⁻ z : Phase, ENNReal.ofReal (trkS2_weight m lam z) := by
    apply lintegral_congr
    intro z
    simp [trkA4_w, trkS2_weight]
  rw [hcongr, trkS2_weight_lintegral m lam hm hlam]
  exact ENNReal.ofReal_lt_top

/-- The weighted density `(1 + |v|²) w` is integrable for `m > 3`, `lam > 0`. -/
lemma trkA4_weighted_integrable {m lam : ℝ} (hm : 3 < m) (hlam : 0 < lam) :
    Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) volume := by
  have hmeas : Measurable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) := by
    unfold trkA4_w
    fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hnn : ∀ z : Phase, 0 ≤ (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z := by
    intro z
    have h1 : 0 < 1 + ‖z.2‖ ^ 2 := by positivity
    have h2 : 0 ≤ trkA4_w m lam z := trkA4_w_nonneg m lam z
    positivity
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
  have hcongr : (∫⁻ z : Phase,
        ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) =
      ∫⁻ z : Phase,
        ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) * trkS2_weight m lam z) := by
    apply lintegral_congr
    intro z
    simp [trkA4_w, trkS2_weight]
  rw [hcongr]
  exact lt_of_le_of_lt (trkS2_weighted_lintegral_le m lam hm hlam) ENNReal.ofReal_lt_top

/-- Absolute integrability of the adjoint coefficient `L^* w` against `w`. -/
lemma trkA4_LstarW_integrable {m lam ν C₀ : ℝ} (hm : 3 < m) (hlam : 0 < lam)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hC0 : 0 ≤ C₀)
    {E : ℝ → Pos → Pos} (s : ℝ) (hE_meas : Measurable (fun x : Pos => E s x))
    (hEb : ∀ x : Pos, ‖E s x‖ ≤ C₀) :
    Integrable (fun z : Phase => |trkA4_LstarW m lam ν E s z|) volume := by
  let CL : ℝ := m / 2 + lam * C₀ + 4 * lam ^ 2 + 6 * lam
  have hCL_nn : 0 ≤ CL := by
    have hm0 : 0 ≤ m := by linarith
    have h1 : 0 ≤ lam * C₀ := mul_nonneg hlam.le hC0
    have h2 : 0 ≤ 4 * lam ^ 2 := by positivity
    have h3 : 0 ≤ 6 * lam := by positivity
    dsimp [CL]
    linarith
  have hmaj : Integrable (fun z : Phase =>
      CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) volume :=
    (trkA4_weighted_integrable hm hlam).const_mul CL
  have hLmeas : Measurable (fun z : Phase => |trkA4_LstarW m lam ν E s z|) := by
    have hw_meas : Measurable (fun z : Phase => trkA4_w m lam z) := by
      unfold trkA4_w
      fun_prop
    have hEmeas : Measurable (fun z : Phase => E s z.1) :=
      hE_meas.comp measurable_fst
    unfold trkA4_LstarW
    fun_prop
  refine hmaj.mono' hLmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  simpa [Real.norm_eq_abs] using
    trkA4_abs_LstarW_le (m := m) (lam := lam) (ν := ν) (C₀ := C₀)
      (by linarith) hlam.le hν0 hν1 hC0 s hEb z

end VPFPChaos.Tracking.A4

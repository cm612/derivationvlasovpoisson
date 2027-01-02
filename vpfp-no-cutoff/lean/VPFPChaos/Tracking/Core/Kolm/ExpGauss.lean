module

public import VPFPChaos.Tracking.Core.Kolm.GaussMoments
public import VPFPChaos.Tracking.Core.Kolm.NoiseMoments

/-!
# Gaussian expectations of the velocity-kick polynomial

For `s ≥ 0`, `h ≥ 0` the increment `trkCK_incr s h w = w((s+h)⁺) - w(s⁺)` has law `gaussPos h⁺`
under the Wiener measure.  Consequently the expectations of continuous functions of the
increment are Gaussian integrals (`trkCK_incr_integral`).  The Gaussian integrability of linear
and quadratic forms is in `trkCK_integrable_lin` and `trkCK_integrable_bil`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory ProbabilityTheory VPFPChaos.Dynkin VPFPChaos.Tracking.S2
open scoped NNReal

/-- The Wiener increment over `[s, s+h]`, in the form used by the noise. -/
noncomputable def trkCK_incr (s h : ℝ) (w : C(ℝ≥0, Pos)) : Pos :=
  w (s + h).toNNReal - w s.toNNReal

/-- The increment has law `gaussPos h⁺`: the expectation of a continuous function of the
increment is a Gaussian integral. -/
lemma trkCK_incr_integral {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) {s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) {F : Pos → ℝ} (hF : Continuous F) :
    ∫ w, F (trkCK_incr s h w) ∂W = ∫ y, F y ∂(gaussPos h.toNNReal) := by
  have := hW.isProbabilityMeasure
  have hmeas : Measurable (fun w : C(ℝ≥0, Pos) => w (s.toNNReal + h.toNNReal) - w s.toNNReal) :=
    measurable_delta _ _
  rw [← law_delta hW s.toNNReal h.toNNReal, integral_map hmeas.aemeasurable
    hF.aestronglyMeasurable]
  congr 1
  funext w
  unfold trkCK_incr
  rw [Real.toNNReal_add hs hh]

/-- Integrability of a continuous function of the increment, from Gaussian integrability. -/
lemma trkCK_incr_integrable {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) {s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) {F : Pos → ℝ} (hF : Continuous F)
    (hI : Integrable F (gaussPos h.toNNReal)) :
    Integrable (fun w => F (trkCK_incr s h w)) W := by
  have := hW.isProbabilityMeasure
  have hmeas : Measurable (fun w : C(ℝ≥0, Pos) => w (s.toNNReal + h.toNNReal) - w s.toNNReal) :=
    measurable_delta _ _
  have hI' : Integrable F (W.map (fun w : C(ℝ≥0, Pos) => w (s.toNNReal + h.toNNReal) - w s.toNNReal)) := by
    rw [law_delta hW s.toNNReal h.toNNReal]
    exact hI
  have hm := (integrable_map_measure hI'.aestronglyMeasurable hmeas.aemeasurable).1 hI'
  refine hm.congr (Filter.Eventually.of_forall fun w => ?_)
  unfold trkCK_incr
  rw [Real.toNNReal_add hs hh]
  rfl

/-- Gaussian integrability of a continuous linear functional. -/
lemma trkCK_integrable_lin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℝ≥0)
    (f : Pos →L[ℝ] F) : Integrable (fun y : Pos => f y) (gaussPos h) := by
  have hI : Integrable (fun y : Pos => ‖f‖ * ‖y‖) (gaussPos h) := by
    have := (integrable_norm_rpow_gaussPos (q := 1) zero_le_one h).const_mul ‖f‖
    simpa [Real.rpow_one] using this
  refine hI.mono' (f.continuous.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
  exact f.le_opNorm y

/-- Gaussian integrability of a continuous bilinear form along a linear map. -/
lemma trkCK_integrable_bil {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℝ≥0)
    (B : F →L[ℝ] F →L[ℝ] ℝ) (L : Pos →L[ℝ] F) :
    Integrable (fun y : Pos => B (L y) (L y)) (gaussPos h) := by
  have hI : Integrable (fun y : Pos => (‖B‖ * ‖L‖ * ‖L‖) * ‖y‖ ^ (2 : ℝ)) (gaussPos h) :=
    (integrable_norm_rpow_gaussPos (q := 2) (by norm_num) h).const_mul _
  refine hI.mono' ((B.continuous₂.comp (L.continuous.prodMk L.continuous)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  have h1 : ‖B (L y) (L y)‖ ≤ ‖B‖ * ‖L y‖ * ‖L y‖ := (B.le_opNorm₂ (L y) (L y))
  have h2 : ‖L y‖ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
  have h3 : 0 ≤ ‖L y‖ := norm_nonneg _
  have hy : ‖y‖ ^ (2 : ℝ) = ‖y‖ ^ 2 := Real.rpow_two _
  rw [hy]
  calc ‖B (L y) (L y)‖ ≤ ‖B‖ * ‖L y‖ * ‖L y‖ := h1
    _ ≤ ‖B‖ * (‖L‖ * ‖y‖) * (‖L‖ * ‖y‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (norm_nonneg B)) h2 h3
          (mul_nonneg (norm_nonneg B) (mul_nonneg (norm_nonneg L) (norm_nonneg y)))
    _ = (‖B‖ * ‖L‖ * ‖L‖) * ‖y‖ ^ 2 := by ring

/-- The Gaussian mean of the velocity-kick polynomial: the linear and mixed terms have zero mean,
and the quadratic term gives `τ · (1/2) ∑ᵢ B(L bᵢ, L bᵢ)`. -/
lemma trkCK_Pfun_integral {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ℝ≥0)
    (b : OrthonormalBasis ι ℝ Pos) {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (L : Pos →L[ℝ] Φ) (ℓ : Φ →L[ℝ] ℝ) (B : Φ →L[ℝ] Φ →L[ℝ] ℝ) (v : Φ) :
    ∫ y, (ℓ (L y) + (1 / 2 : ℝ) * B (L y) (L y) + ((τ : ℝ) / 2) * (B (L y) v + B v (L y)))
        ∂(gaussPos τ) =
      (τ : ℝ) * ((1 / 2 : ℝ) * ∑ i, B (L (b i)) (L (b i))) := by
  have hI1 : Integrable (fun y => ℓ (L y)) (gaussPos τ) := trkCK_integrable_lin τ (ℓ.comp L)
  have hI2 : Integrable (fun y => B (L y) (L y)) (gaussPos τ) := trkCK_integrable_bil τ B L
  have hI3 : Integrable (fun y => B (L y) v) (gaussPos τ) :=
    trkCK_integrable_lin τ ((ContinuousLinearMap.flip B v).comp L)
  have hI4 : Integrable (fun y => B v (L y)) (gaussPos τ) :=
    trkCK_integrable_lin τ ((B v).comp L)
  have hI2' : Integrable (fun y => (1 / 2 : ℝ) * B (L y) (L y)) (gaussPos τ) := hI2.const_mul _
  have hI12 : Integrable (fun y => ℓ (L y) + (1 / 2 : ℝ) * B (L y) (L y)) (gaussPos τ) :=
    hI1.add hI2'
  have hI34 : Integrable (fun y => ((τ : ℝ) / 2) * (B (L y) v + B v (L y))) (gaussPos τ) :=
    ((hI3.add hI4).const_mul _)
  have hI34' : Integrable (fun y => B (L y) v + B v (L y)) (gaussPos τ) := hI3.add hI4
  have m1 : ∫ y, ℓ (L y) ∂(gaussPos τ) = 0 := trkCK_gauss_mean_lin τ b L ℓ
  have m3 : ∫ y, B (L y) v ∂(gaussPos τ) = 0 :=
    trkCK_gauss_mean_lin τ b L (ContinuousLinearMap.flip B v)
  have m4 : ∫ y, B v (L y) ∂(gaussPos τ) = 0 := trkCK_gauss_mean_lin τ b L (B v)
  rw [integral_add hI12 hI34, integral_add hI1 hI2', integral_const_mul,
    integral_const_mul, integral_add hI3 hI4, trkCK_gauss_quad τ b L B, m1, m3, m4]
  ring

end VPFPChaos.Tracking.Core

module

public import VPFPChaos.Tracking.A2.InterpMain

/-!
# A2: strong `L^p` estimate (`1 < p < 2`) from explicit weak `(1,1)` and `L²`

This is the final form of the layer-cake interpolation increment: the root of the
`L^p` integral bound gives the strong estimate with explicit constant
`C_p = (p (2 A₁/(p-1) + 4 A₂²/(2-p)))^{1/p}`, blowing up at most like `1/(p-1)`
as `p → 1` and at most like `1/(2-p)` as `p → 2`.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

/-- Strong `L^p` estimate for `1 < p < 2`, conditional on a weak `(1,1)` bound. -/
theorem trkA2_interp_strong_of_weak11
    (T : (Pos → Pos) → (Pos → Pos)) {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hweak : trkA2_WeakType11 T A₁)
    (hL2 : ∀ Q : Pos → Pos, Measurable Q →
      trkA2_lp 2 (T Q) ≤ ENNReal.ofReal A₂ * trkA2_lp 2 Q)
    (hlin : ∀ F G : Pos → Pos, Measurable F → Measurable G →
      Integrable (fun z : Pos => ‖F z‖ ^ 2) (volume : Measure Pos) →
      Integrable (fun z : Pos => ‖G z‖ ^ 2) (volume : Measure Pos) →
      T (F + G) = T F + T G)
    (hmeas : ∀ G : Pos → Pos, Measurable G →
      Integrable (fun z : Pos => ‖G z‖ ^ 2) (volume : Measure Pos) →
      AEMeasurable (fun y : Pos => ‖T G y‖) (volume : Measure Pos))
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {Q : Pos → Pos} (hQm : Measurable Q)
    (hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos)) :
    trkA2_lp p (T Q) ≤
      ENNReal.ofReal ((p * (2 * A₁ / (p - 1) + 4 * A₂ ^ 2 / (2 - p))) ^ (1 / p)) *
        trkA2_lp p Q := by
  have hp0 : 0 < p := by linarith
  have hbound := trkA2_interp_lintegral_bound T hA₁ hA₂ hweak hL2 hlin hmeas
    hp1 hp2 hQm hQ2
  have hC0 : 0 ≤ p * (2 * A₁ / (p - 1) + 4 * A₂ ^ 2 / (2 - p)) := by
    have h1 : 0 < p - 1 := by linarith
    have h2 : 0 < 2 - p := by linarith
    positivity
  have hinv0 : 0 ≤ (1 : ℝ) / p := by positivity
  unfold trkA2_lp
  calc (∫⁻ y : Pos, ENNReal.ofReal (‖T Q y‖ ^ p)) ^ (1 / p)
      ≤ (ENNReal.ofReal (p * (2 * A₁ / (p - 1) + 4 * A₂ ^ 2 / (2 - p))) *
          ∫⁻ z : Pos, ENNReal.ofReal (‖Q z‖ ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hbound hinv0
    _ = (ENNReal.ofReal (p * (2 * A₁ / (p - 1) + 4 * A₂ ^ 2 / (2 - p)))) ^ (1 / p) *
          (∫⁻ z : Pos, ENNReal.ofReal (‖Q z‖ ^ p)) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ hinv0
    _ = ENNReal.ofReal
          ((p * (2 * A₁ / (p - 1) + 4 * A₂ ^ 2 / (2 - p))) ^ (1 / p)) *
          (∫⁻ z : Pos, ENNReal.ofReal (‖Q z‖ ^ p)) ^ (1 / p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hC0 hinv0]

end VPFPChaos.Tracking.A2

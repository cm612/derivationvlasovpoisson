module

public import VPFPChaos.Tracking.A2.DualTools
public import VPFPChaos.Tracking.A2.Adjoint
public import VPFPChaos.Tracking.A2.InterpStrong
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# A2: strong `L^p` bounds for smooth fields and duality to `L^r`, `r > 2`

The layer-cake interpolation estimate is first applied to smooth compactly supported
fields.  Using self-adjointness in the `L²` pairing and density of smooth compact
fields in `L^p`, the same bound transfers by duality to the conjugate exponent
`r = p / (p - 1) > 2`.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

lemma trkA2_integrable_norm_rpow_of_compact {F : Pos → Pos} (hF : Continuous F)
    (hFs : HasCompactSupport F) {q : ℝ} (hq : 0 < q) :
    Integrable (fun x : Pos => ‖F x‖ ^ q) (volume : Measure Pos) := by
  have hcont : Continuous (fun x : Pos => ‖F x‖ ^ q) :=
    (Real.continuous_rpow_const (q := q) hq.le).comp hF.norm
  have hcs : HasCompactSupport (fun x : Pos => ‖F x‖ ^ q) := by
    have h := hFs.comp_left (g := fun p : Pos => ‖p‖ ^ q)
      (by simp [Real.zero_rpow hq.ne'])
    simpa [Function.comp_def] using h
  exact trkA2_integrable_of_continuous_compactSupport hcont hcs

/-- Additivity of `DK_a *` on measurable square-integrable fields. -/
lemma trkA2_DKQ_add_of_L2 {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {F G : Pos → Pos} (hFm : Measurable F) (hGm : Measurable G)
    (hF2 : Integrable (fun z : Pos => ‖F z‖ ^ 2) (volume : Measure Pos))
    (hG2 : Integrable (fun z : Pos => ‖G z‖ ^ 2) (volume : Measure Pos)) :
    trkA2_DKQ φ a (F + G) = trkA2_DKQ φ a F + trkA2_DKQ φ a G := by
  have hsum_m : Measurable (F + G) := hFm.add hGm
  have hsum2 : Integrable (fun z : Pos => ‖(F + G) z‖ ^ 2) (volume : Measure Pos) := by
    have hdom : Integrable (fun z : Pos => 2 * (‖F z‖ ^ 2 + ‖G z‖ ^ 2))
        (volume : Measure Pos) := (hF2.add hG2).const_mul 2
    have hmeas : AEStronglyMeasurable (fun z : Pos => ‖(F + G) z‖ ^ 2)
        (volume : Measure Pos) :=
      (hsum_m.norm.pow_const (2 : ℕ)).aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
    have h1 : ‖(F + G) z‖ ≤ ‖F z‖ + ‖G z‖ := norm_add_le _ _
    have h2 : (‖F z‖ + ‖G z‖) ^ 2 ≤ 2 * (‖F z‖ ^ 2 + ‖G z‖ ^ 2) := by
      nlinarith [sq_nonneg (‖F z‖ - ‖G z‖)]
    have h3 : ‖(F + G) z‖ ^ 2 ≤ (‖F z‖ + ‖G z‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hnorm : ‖‖(F + G) z‖ ^ 2‖ = ‖(F + G) z‖ ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnorm]
    exact h3.trans h2
  funext y
  have h := trkA2_DKQ_sub_eq hφ ha hsum_m hGm hsum2 hG2 y
  have hfun : (fun z : Pos => (F + G) z - G z) = F := by
    funext z
    simp
  rw [hfun] at h
  have h' := sub_eq_iff_eq_add.mp h
  simpa [add_comm] using h'

/-- Strong `L^p` bound (`1 < p < 2`) for smooth compactly supported fields, conditional
on a weak `(1,1)` bound. -/
theorem trkA2_interp_smooth_p_bound {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {A₁ : ℝ} (hA₁ : 0 ≤ A₁)
    (hweak : trkA2_WeakType11 (trkA2_DKQ φ a) A₁)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    trkA2_lp p (trkA2_DKQ φ a Q) ≤
      ENNReal.ofReal ((p * (2 * A₁ / (p - 1) +
        4 * (4 * Real.pi) ^ 2 / (2 - p))) ^ (1 / p)) * trkA2_lp p Q := by
  have hL2 : ∀ R : Pos → Pos, Measurable R →
      trkA2_lp 2 (trkA2_DKQ φ a R) ≤ ENNReal.ofReal (4 * Real.pi) * trkA2_lp 2 R :=
    fun R hR => trkA2_l2_bound_measurable hφ ha R hR
  have hlin : ∀ F G : Pos → Pos, Measurable F → Measurable G →
      Integrable (fun z : Pos => ‖F z‖ ^ 2) (volume : Measure Pos) →
      Integrable (fun z : Pos => ‖G z‖ ^ 2) (volume : Measure Pos) →
      trkA2_DKQ φ a (F + G) = trkA2_DKQ φ a F + trkA2_DKQ φ a G :=
    fun F G hF hG hF2 hG2 => trkA2_DKQ_add_of_L2 hφ ha hF hG hF2 hG2
  have hmeas : ∀ G : Pos → Pos, Measurable G →
      Integrable (fun z : Pos => ‖G z‖ ^ 2) (volume : Measure Pos) →
      AEMeasurable (fun y : Pos => ‖trkA2_DKQ φ a G y‖) (volume : Measure Pos) := by
    intro G hG hG2
    exact ((trkA2_DKQ_measurable_of_L2 hφ ha hG hG2)).norm.aemeasurable
  have hQmeas : Measurable Q := hQ.continuous.measurable
  have hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos) :=
    trkA2_integrable_norm_sq_of_cont_compact hQ.continuous hQs
  exact trkA2_interp_strong_of_weak11 (trkA2_DKQ φ a) hA₁ (by positivity) hweak
    hL2 hlin hmeas hp1 hp2 hQmeas hQ2

end VPFPChaos.Tracking.A2

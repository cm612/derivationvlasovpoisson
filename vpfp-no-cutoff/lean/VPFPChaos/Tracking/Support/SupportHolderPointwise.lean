module

public import VPFPChaos.Tracking.Support.SupportHolder
public import VPFPChaos.Tracking.Support.SupportBasic

/-!
# Support library for H2--H4: repaired Hölder projection, pointwise corollary

This file states the pointwise hypothesis version of
`trkSupport_projection_holder_hk_ae`, for callers which already control
`𝔥_{k+j}(z,y) ≥ 𝔥_k(z) + ∑ |v_y|²` everywhere (for example after restricting to
configurations with distinct positions).
-/

@[expose] public section

namespace VPFPChaos.Tracking.Support

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

set_option maxHeartbeats 800000 in
/-- **Repaired projected Hölder estimate (pointwise `𝔥` hypothesis).** -/
theorem trkSupport_projection_holder_hk
    {k j q : ℕ} (hq2 : 2 ≤ q) {m lamS lamT : ℝ}
    (φ : Pos → ℝ) (N : ℕ)
    (hlamS : 0 ≤ lamS) (hlam : lamT ≤ lamS)
    {h : (Fin (k + j) → Phase) → ℝ} (hh : ∀ w, 0 ≤ h w) (hhm : Measurable h)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hΦ : ∀ z y, 0 ≤ Φ z y)
    (hΦm : Measurable (Function.uncurry Φ))
    (hHk_total_meas : Measurable fun w : Fin (k + j) → Phase =>
      Interface.trkH3_Hk φ N (k + j) w)
    (hHk : ∀ (z : Fin k → Phase) (y : Fin j → Phase),
      Interface.trkH3_Hk φ N k z + (∑ l : Fin j, ‖(y l).2‖ ^ 2) ≤
        Interface.trkH3_Hk φ N (k + j) (Fin.append z y)) :
    (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N k z) *
              h (Fin.append z y) * Φ z y)
            ∂(volume : Measure (Fin j → Phase))) ^ q *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ)
      ≤ (∫⁻ w : Fin (k + j) → Phase,
          ENNReal.ofReal (Real.exp (lamS * Interface.trkH3_Hk φ N (k + j) w) * h w) ^ q *
            ENNReal.ofReal (Interface.trkH3_Wcal m q (k + j) w)
          ∂(volume : Measure (Fin (k + j) → Phase))) ^ (1 / (q : ℝ) : ℝ)
        * (⨆ z : Fin k → Phase,
            (∫⁻ y : Fin j → Phase,
                ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                  Interface.trkH3_wtensor m lamT j y)
                ∂(volume : Measure (Fin j → Phase)))
              ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
  refine trkSupport_projection_holder_hk_ae (k := k) (j := j) (q := q) hq2
    (m := m) (lamS := lamS) (lamT := lamT) φ N hlamS hlam hh hhm hΦ hΦm
    hHk_total_meas ?_
  exact Filter.Eventually.of_forall fun p => hHk p.1 p.2

end VPFPChaos.Tracking.Support

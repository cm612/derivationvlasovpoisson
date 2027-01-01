module

public import VPFPChaos.Tracking.Support.SupportHolderPointwise
public import VPFPChaos.Tracking.Support.SupportBasic

/-!
# Support library for H2--H4: repaired Hölder projection, H4 form

This is the H4 counterpart of `trkSupport_projection_holder_hk`, obtained by
transferring the H3 definitions of `𝔥_k`, `𝒲_k`, and `w^{⊗j}` to their definitionally
equal H4 counterparts.  It has the same constant `1` and no exterior kinetic moment.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Support

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

set_option maxHeartbeats 800000 in
/-- **Repaired projected Hölder estimate (H4 definitions).** -/
theorem trkSupport_projection_holder_hk_H4_pointwise
    {k j q : ℕ} (hq2 : 2 ≤ q) {m lamS lamT : ℝ}
    (φ : Pos → ℝ) (N : ℕ)
    (hlamS : 0 ≤ lamS) (hlam : lamT ≤ lamS)
    {h : (Fin (k + j) → Phase) → ℝ} (hh : ∀ w, 0 ≤ h w) (hhm : Measurable h)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hΦ : ∀ z y, 0 ≤ Φ z y)
    (hΦm : Measurable (Function.uncurry Φ))
    (hHk_total_meas : Measurable fun w : Fin (k + j) → Phase =>
      Interface.trkH4_Hk φ N (k + j) w)
    (hHk : ∀ (z : Fin k → Phase) (y : Fin j → Phase),
      Interface.trkH4_Hk φ N k z + (∑ l : Fin j, ‖(y l).2‖ ^ 2) ≤
        Interface.trkH4_Hk φ N (k + j) (Fin.append z y)) :
    (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lamS * Interface.trkH4_Hk φ N k z) *
              h (Fin.append z y) * Φ z y)
            ∂(volume : Measure (Fin j → Phase))) ^ q *
          ENNReal.ofReal (Interface.trkH4_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ)
      ≤ (∫⁻ w : Fin (k + j) → Phase,
          ENNReal.ofReal (Real.exp (lamS * Interface.trkH4_Hk φ N (k + j) w) * h w) ^ q *
            ENNReal.ofReal (Interface.trkH4_Wcal m q (k + j) w)
          ∂(volume : Measure (Fin (k + j) → Phase))) ^ (1 / (q : ℝ) : ℝ)
        * (⨆ z : Fin k → Phase,
            (∫⁻ y : Fin j → Phase,
                ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                  Interface.trkH4_wtensor m lamT j y)
                ∂(volume : Measure (Fin j → Phase)))
              ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
  have hHk3 : ∀ (z : Fin k → Phase) (y : Fin j → Phase),
      Interface.trkH3_Hk φ N k z + (∑ l : Fin j, ‖(y l).2‖ ^ 2) ≤
        Interface.trkH3_Hk φ N (k + j) (Fin.append z y) := by
    intro z y
    rw [← trkSupport_trkH4_Hk_eq_trkH3 φ N k z,
      ← trkSupport_trkH4_Hk_eq_trkH3 φ N (k + j) (Fin.append z y)]
    exact hHk z y
  have htot3 : Measurable fun w : Fin (k + j) → Phase =>
      Interface.trkH3_Hk φ N (k + j) w := by
    simpa only [trkSupport_trkH4_Hk_eq_trkH3] using hHk_total_meas
  have hres := trkSupport_projection_holder_hk
    (k := k) (j := j) (q := q) hq2 (m := m) (lamS := lamS) (lamT := lamT)
    φ N hlamS hlam hh hhm hΦ hΦm htot3 hHk3
  simpa only [trkSupport_trkH4_Hk_eq_trkH3, trkSupport_trkH4_Wcal_eq_trkH3,
    trkSupport_trkH4_wtensor_eq_trkH3] using hres

end VPFPChaos.Tracking.Support

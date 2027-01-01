module

public import VPFPChaos.Tracking.Support.SupportHolderPointwise
public import VPFPChaos.Tracking.Support.SupportDiagonal

/-!
# Support library for H2--H4: repaired projection with all non-pointwise hypotheses discharged

Combining `trkSupport_projection_holder_hk_ae` with the almost-everywhere energy
splitting `trkSupport_trkH3_Hk_append_ge_ae` (respectively its H4 form) removes the
explicit `𝔥` hypothesis: distinct positions hold almost everywhere and the Newton
defect `g` is nonnegative away from the origin.  The constant is still `1`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Support

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

set_option maxHeartbeats 800000 in
/-- **Repaired H3 projected Hölder estimate**, with the `𝔥_k` splitting supplied by
almost-everywhere distinctness of positions. -/
theorem trkSupport_projection_holder_hk_H3
    {k j q : ℕ} (hq2 : 2 ≤ q) {m lamS lamT : ℝ}
    (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ) (N : ℕ) (hN : 2 ≤ N)
    (hlamS : 0 ≤ lamS) (hlam : lamT ≤ lamS)
    {h : (Fin (k + j) → Phase) → ℝ} (hh : ∀ w, 0 ≤ h w) (hhm : Measurable h)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hΦ : ∀ z y, 0 ≤ Φ z y)
    (hΦm : Measurable (Function.uncurry Φ))
    (hHk_total_meas : Measurable fun w : Fin (k + j) → Phase =>
      Interface.trkH3_Hk φ N (k + j) w) :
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
              ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) :=
  trkSupport_projection_holder_hk_ae (k := k) (j := j) (q := q) hq2
    (m := m) (lamS := lamS) (lamT := lamT) φ N hlamS hlam hh hhm hΦ hΦm
    hHk_total_meas (trkSupport_trkH3_Hk_append_ge_ae hφ hN k j)

set_option maxHeartbeats 800000 in
/-- **Repaired H4 projected Hölder estimate**, with the `𝔥_k` splitting supplied by
almost-everywhere distinctness of positions. -/
theorem trkSupport_projection_holder_hk_H4
    {k j q : ℕ} (hq2 : 2 ≤ q) {m lamS lamT : ℝ}
    (φ : Pos → ℝ) (hφ : Interface.trkH4_Mollifier φ) (N : ℕ) (hN : 2 ≤ N)
    (hlamS : 0 ≤ lamS) (hlam : lamT ≤ lamS)
    {h : (Fin (k + j) → Phase) → ℝ} (hh : ∀ w, 0 ≤ h w) (hhm : Measurable h)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hΦ : ∀ z y, 0 ≤ Φ z y)
    (hΦm : Measurable (Function.uncurry Φ))
    (hHk_total_meas : Measurable fun w : Fin (k + j) → Phase =>
      Interface.trkH4_Hk φ N (k + j) w) :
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
  have hHk3_ae : ∀ᵐ p ∂((volume : Measure (Fin k → Phase)).prod
      (volume : Measure (Fin j → Phase))),
      Interface.trkH3_Hk φ N k p.1 + (∑ l : Fin j, ‖(p.2 l).2‖ ^ 2) ≤
        Interface.trkH3_Hk φ N (k + j) (Fin.append p.1 p.2) := by
    filter_upwards [trkSupport_trkH4_Hk_append_ge_ae hφ hN k j] with p hp
    rw [← trkSupport_trkH4_Hk_eq_trkH3 φ N k p.1,
      ← trkSupport_trkH4_Hk_eq_trkH3 φ N (k + j) (Fin.append p.1 p.2)]
    exact hp
  have htot3 : Measurable fun w : Fin (k + j) → Phase =>
      Interface.trkH3_Hk φ N (k + j) w := by
    simpa only [trkSupport_trkH4_Hk_eq_trkH3] using hHk_total_meas
  have hres := trkSupport_projection_holder_hk_ae
    (k := k) (j := j) (q := q) hq2 (m := m) (lamS := lamS) (lamT := lamT)
    φ N hlamS hlam hh hhm hΦ hΦm htot3 hHk3_ae
  simpa only [trkSupport_trkH4_Hk_eq_trkH3, trkSupport_trkH4_Wcal_eq_trkH3,
    trkSupport_trkH4_wtensor_eq_trkH3] using hres

end VPFPChaos.Tracking.Support

module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.KernelGeometry

/-! # Convolution bounds for the kernel `|x - y|^(-2)` in `ℝ³` (lower-integral form) -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The kernel `|x - y|^(-2)` is integrable on the unit ball around `x`. -/
lemma mxk_ball_kernel_lt_top (x : Pos) :
    ∫⁻ y in Metric.ball x 1, ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) < ⊤ := by
  have hI := Geometry.integrableOn_ball_rpow_norm_sub (q := 2) (by norm_num) x
  have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball x 1)] fun y => ‖x - y‖ ^ (-(2 : ℝ)) :=
    ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _
  exact (hasFiniteIntegral_iff_ofReal hnn).mp hI.2

/-- Convolution bound: for `G` bounded by `M` with finite lower integral, the lower integral of
`|x - y|^(-2) G(y)` is finite, for every `x`. -/
lemma mxk_conv_lt_top (x : Pos) (G : Pos → ℝ≥0∞) (hGm : Measurable G) {M : ℝ≥0∞} (hM : M < ⊤)
    (hGb : ∀ y, G y ≤ M) (hGi : ∫⁻ y, G y < ⊤) :
    ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) * G y < ⊤ := by
  have hKm : Measurable (fun y : Pos => ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ)))) :=
    ((measurable_const.sub measurable_id).norm.pow_const _).ennreal_ofReal
  have hmeasInd : Measurable ((Metric.ball x 1).indicator
      (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) * M)) :=
    (hKm.mul_const M).indicator measurableSet_ball
  have hpt : ∀ y : Pos, ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) * G y ≤
      (Metric.ball x 1).indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) * M) y + G y := by
    intro y
    by_cases hy : y ∈ Metric.ball x 1
    · rw [Set.indicator_of_mem hy]
      exact le_add_of_le_left (by gcongr; exact hGb y)
    · rw [Set.indicator_of_notMem hy, zero_add]
      have hy1 : 1 ≤ ‖x - y‖ := by
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy
        rw [norm_sub_rev]
        exact hy
      have hle : ‖x - y‖ ^ (-(2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
      have hle' : ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hle
      calc ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) * G y ≤ 1 * G y := by gcongr
        _ = G y := one_mul _
  have hind : ∫⁻ y, (Metric.ball x 1).indicator
      (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) * M) y < ⊤ := by
    rw [lintegral_indicator measurableSet_ball]
    rw [lintegral_mul_const' M _ hM.ne]
    exact ENNReal.mul_lt_top (mxk_ball_kernel_lt_top x) hM
  calc ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) * G y
      ≤ ∫⁻ y, ((Metric.ball x 1).indicator
          (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) * M) y + G y) :=
        lintegral_mono hpt
    _ = (∫⁻ y, (Metric.ball x 1).indicator
          (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) * M) y) + ∫⁻ y, G y := by
        rw [lintegral_add_left hmeasInd]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hind, hGi⟩

end RieszChaos.ProofsB.Mxw

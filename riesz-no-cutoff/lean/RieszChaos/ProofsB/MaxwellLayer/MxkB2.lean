module

public import RieszChaos.ProofsB.MaxwellLayer.MxkB1
public import RieszChaos.ProofsB.MaxwellLayer.MxkG

/-! # Weighted lower-integral bounds for the Vlasov density -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- Uniform bound: the lower integral of `Φ(y) |x - y|^(-2)` is bounded independently of `x`. -/
lemma mxk_conv_uniform : ∃ CK : ℝ≥0∞, CK < ⊤ ∧ ∀ x : Pos,
    ∫⁻ y, ENNReal.ofReal (mxkPhi y) * ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) ≤ CK := by
  have hfin0 : ∫⁻ u in Metric.ball (0 : Pos) 1, ENNReal.ofReal (‖(0 : Pos) - u‖ ^ (-(2 : ℝ))) < ⊤ :=
    mxk_ball_kernel_lt_top 0
  have hPhi : ∫⁻ y, ENNReal.ofReal (mxkPhi y) < ⊤ := by
    have hnn : 0 ≤ᵐ[volume] fun y : Pos => mxkPhi y :=
      ae_of_all _ fun y => mxkPhi_nonneg y
    exact (hasFiniteIntegral_iff_ofReal hnn).mp mxkPhi_integrable.2
  set I0 : ℝ≥0∞ := ∫⁻ u in Metric.ball (0 : Pos) 1, ENNReal.ofReal (‖(0 : Pos) - u‖ ^ (-(2 : ℝ)))
    with hI0
  refine ⟨I0 + ∫⁻ y, ENNReal.ofReal (mxkPhi y), ENNReal.add_lt_top.mpr ⟨hfin0, hPhi⟩, ?_⟩
  intro x
  have hpt : ∀ y : Pos, ENNReal.ofReal (mxkPhi y) * ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) ≤
      (Metric.ball x 1).indicator
        (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ)))) y + ENNReal.ofReal (mxkPhi y) := by
    intro y
    by_cases hy : y ∈ Metric.ball x 1
    · rw [Set.indicator_of_mem hy]
      have hle : ENNReal.ofReal (mxkPhi y) ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (mxkPhi_le_one y)
      calc ENNReal.ofReal (mxkPhi y) * ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ)))
          ≤ 1 * ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) := by gcongr
        _ = ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) := one_mul _
        _ ≤ _ := le_self_add
    · rw [Set.indicator_of_notMem hy, zero_add]
      have hy1 : 1 ≤ ‖x - y‖ := by
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy
        rw [norm_sub_rev]; exact hy
      have hle : ‖x - y‖ ^ (-(2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
      have hle' : ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))) ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hle
      calc ENNReal.ofReal (mxkPhi y) * ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ)))
          ≤ ENNReal.ofReal (mxkPhi y) * 1 := by gcongr
        _ = ENNReal.ofReal (mxkPhi y) := mul_one _
  have hmeas : Measurable ((Metric.ball x 1).indicator
      (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ))))) := by
    apply Measurable.indicator _ measurableSet_ball
    exact ((measurable_const.sub measurable_id).norm.pow_const _).ennreal_ofReal
  have hball : ∫⁻ y, (Metric.ball x 1).indicator
      (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ)))) y = I0 := by
    have iff : ∀ y : Pos, y ∈ Metric.ball x 1 ↔ x - y ∈ Metric.ball (0 : Pos) 1 := by
      intro y
      rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, sub_zero, norm_sub_rev]
    have e : ∀ y : Pos, (Metric.ball x 1).indicator
        (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ)))) y =
        (Metric.ball (0 : Pos) 1).indicator
          (fun u => ENNReal.ofReal (‖(0 : Pos) - u‖ ^ (-(2 : ℝ)))) (x - y) := by
      intro y
      by_cases hy : y ∈ Metric.ball x 1
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((iff y).mp hy)]
        rw [zero_sub, norm_neg]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h => hy ((iff y).mpr h))]
    simp_rw [e]
    rw [lintegral_sub_left_eq_self (fun u => (Metric.ball (0 : Pos) 1).indicator
      (fun u => ENNReal.ofReal (‖(0 : Pos) - u‖ ^ (-(2 : ℝ)))) u) x]
    rw [lintegral_indicator measurableSet_ball]
  calc ∫⁻ y, ENNReal.ofReal (mxkPhi y) * ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ)))
      ≤ ∫⁻ y, ((Metric.ball x 1).indicator
          (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ)))) y + ENNReal.ofReal (mxkPhi y)) :=
        lintegral_mono hpt
    _ = (∫⁻ y, (Metric.ball x 1).indicator
          (fun y => ENNReal.ofReal (‖x - y‖ ^ (-(2 : ℝ)))) y) + ∫⁻ y, ENNReal.ofReal (mxkPhi y) := by
        rw [lintegral_add_left hmeas]
    _ = I0 + ∫⁻ y, ENNReal.ofReal (mxkPhi y) := by rw [hball]

/-- The density transfer: integrals against `vlasovMeasure f t` are weighted integrals against
`f t` on phase space, for a measurable density. -/
lemma mxk_vlasov_lintegral {f : ℝ → Phase → ℝ} {t : ℝ} (hm : Measurable (f t))
    (F : Phase → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z ∂(vlasovMeasure f t) = ∫⁻ z, ENNReal.ofReal (f t z) * F z := by
  unfold vlasovMeasure
  exact lintegral_withDensity_eq_lintegral_mul _ (hm.ennreal_ofReal) hF

end RieszChaos.ProofsB.Mxw

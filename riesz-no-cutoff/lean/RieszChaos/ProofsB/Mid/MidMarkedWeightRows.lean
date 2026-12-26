module
public import RieszChaos.ProofsB.Mid.MidN8MarkedDifferenceActual
public import RieszChaos.ProofsB.IndDbBall
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
/-- Both marked singular forces and arbitrary uniformly bounded
missing means satisfy the weighted M3 row, without a supremum of
the singular kernel. The sign/orientation of the force is irrelevant. -/
theorem mid_marked_weight_rows {μ : Measure Phase} {α : ℝ}
    (H₀ : Phase→Phase→ℝ) (hHm₀ : Measurable (Function.uncurry H₀))
    (hH₀ : ∀ i j,0 ≤ H₀ i j)
    (D W : ℝ≥0∞)
    (hD : ∀ z : Phase,∫⁻ j,ENNReal.ofReal (H₀ z j) ∂μ ≤ D)
    (hW : ∀ z : Phase,∀ x : Pos,∫⁻ j,ENNReal.ofReal (‖rieszKernel α (position j-x)‖*H₀ z j) ∂μ ≤ W)
    {C : ℝ} (hC : 0 ≤ C) (E E' : Phase→Phase→Phase→Pos)
    (hE : ∀ i j k,‖E i j k‖ ≤ C) (hE' : ∀ i j k,‖E' i j k‖ ≤
      ‖rieszKernel α (position j-position i)‖+‖rieszKernel α (position j-position k)‖+C) :
    (∀ i k z : Phase,∫⁻ j,ENNReal.ofReal (‖E i j k‖*H₀ z j) ∂μ ≤ ENNReal.ofReal C*D) ∧
    (∀ i k z : Phase,∫⁻ j,ENNReal.ofReal (‖E' i j k‖*H₀ z j) ∂μ ≤ 2*W+ENNReal.ofReal C*D) := by
  have hm (z : Phase) : Measurable (fun j=>ENNReal.ofReal (H₀ z j)) :=
    (hHm₀.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hmass (z : Phase) : (∫⁻ j,ENNReal.ofReal (C*H₀ z j) ∂μ) ≤ ENNReal.ofReal C*D := by
    simp_rw [ENNReal.ofReal_mul hC]
    rw [lintegral_const_mul _ (hm z)]
    exact mul_le_mul_of_nonneg_left (hD z) bot_le
  constructor
  · intro i k z
    exact (lintegral_mono fun j=>ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hE i j k) (hH₀ z j))).trans (hmass z)
  · intro i k z
    let H (j : Phase) := H₀ z j
    let A (j : Phase) := ‖rieszKernel α (position j-position i)‖
    let B (j : Phase) := ‖rieszKernel α (position j-position k)‖
    have hHm : Measurable H := (hHm₀.comp (measurable_const.prodMk measurable_id))
    have hH (j : Phase) : 0 ≤ H j := hH₀ z j
    have hA (j : Phase) : 0 ≤ A j := norm_nonneg _
    have hB (j : Phase) : 0 ≤ B j := norm_nonneg _
    have hAm : Measurable A := ((indd_kernel_meas α).comp (measurable_fst.sub measurable_const)).norm
    have hBm : Measurable B := ((indd_kernel_meas α).comp (measurable_fst.sub measurable_const)).norm
    calc
      _  ≤  ∫⁻ j,ENNReal.ofReal (A j*H j)+ENNReal.ofReal (B j*H j)+ENNReal.ofReal (C*H j) ∂μ := by
        apply lintegral_mono
        intro j
        change ENNReal.ofReal (‖E' i j k‖*H j) ≤ ENNReal.ofReal (A j*H j)+ENNReal.ofReal (B j*H j)+ENNReal.ofReal (C*H j)
        rw [←ENNReal.ofReal_add (mul_nonneg (hA j) (hH j)) (mul_nonneg (hB j) (hH j)),
          ←ENNReal.ofReal_add (add_nonneg (mul_nonneg (hA j) (hH j)) (mul_nonneg (hB j) (hH j))) (mul_nonneg hC (hH j))]
        rw [←add_mul,←add_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hE' i j k) (hH₀ z j))
      _ = (∫⁻ j,ENNReal.ofReal (A j*H j) ∂μ)+(∫⁻ j,ENNReal.ofReal (B j*H j) ∂μ)+(∫⁻ j,ENNReal.ofReal (C*H j) ∂μ) := by
        have ha : Measurable (fun j=>ENNReal.ofReal (A j*H j)) := (hAm.mul hHm).ennreal_ofReal
        have hb : Measurable (fun j=>ENNReal.ofReal (B j*H j)) := (hBm.mul hHm).ennreal_ofReal
        have hab : Measurable (fun j=>ENNReal.ofReal (A j*H j)+ENNReal.ofReal (B j*H j)) := ha.add hb
        rw [lintegral_add_left hab,lintegral_add_left ha]
      _  ≤  2*W+ENNReal.ofReal C*D := by rw [two_mul]; exact add_le_add (add_le_add (hW z _) (hW z _)) (hmass z)
end RieszChaos.ProofsB

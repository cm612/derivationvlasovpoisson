module

public import RieszChaos.ProofsB.Cut.DiscardKernel

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory

/-- Oddness cancels the constant term in a convolution with a spatial
density. One spatial difference replaces the unweighted force by its
first radial moment. -/
theorem cut_discard_odd_convolution {K : Pos → Pos} (hK : Integrable K)
    (hodd : ∀ y, K (-y) = -K y)
    (hW : Integrable (fun y => ‖y‖ * ‖K y‖))
    {ρ : Pos → ℝ} (hρ : Continuous ρ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖ρ x - ρ y‖ ≤ L * ‖x-y‖) (x : Pos) :
    ‖∫ y : Pos, ρ (x-y) • K y‖ ≤ L * ∫ y : Pos, ‖y‖ * ‖K y‖ := by
  have hz : (∫ y, K y) = 0 := by
    have h := integral_neg_eq_self K (volume : Measure Pos)
    simp_rw [hodd] at h
    rw [integral_neg] at h
    have hv : (∫ y, K y) + (∫ y, K y) = 0 := by
      calc
        _ = -(∫ y, K y) + (∫ y, K y) := congrArg (fun z => z + ∫ y, K y) h.symm
        _ = _ := neg_add_cancel _
    rw [← two_smul ℝ] at hv
    exact (smul_eq_zero.mp hv).resolve_left (by norm_num)
  let G := fun y => (ρ (x-y) - ρ x) • K y
  have hGb (y : Pos) : ‖G y‖ ≤ L * (‖y‖ * ‖K y‖) := by
    rw [show ‖G y‖ = ‖ρ (x-y) - ρ x‖ * ‖K y‖ from norm_smul _ _, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [sub_sub_cancel_left, norm_neg] using hLip (x-y) x
  have hmρ : AEStronglyMeasurable (fun y => ρ (x-y) - ρ x) volume :=
    ((hρ.comp (continuous_const.sub continuous_id)).sub continuous_const).measurable.aestronglyMeasurable
  have hmG : AEStronglyMeasurable G volume := hmρ.smul hK.aestronglyMeasurable
  have hiG : Integrable G := (hW.const_mul L).mono' hmG (ae_of_all _ hGb)
  have hiK : Integrable (fun y => ρ x • K y) := by
    change Integrable (ρ x • K) volume
    exact hK.smul _
  have heq (y : Pos) : ρ (x-y) • K y = G y + ρ x • K y := by
    dsimp [G]
    rw [sub_smul, sub_add_cancel]
  simp_rw [heq]
  rw [integral_add hiG hiK, integral_smul, hz, smul_zero, add_zero]
  exact (norm_integral_le_integral_norm G).trans
    ((integral_mono hiG.norm (hW.const_mul L) hGb).trans_eq (integral_const_mul _ _))

end RieszChaos.ProofsB

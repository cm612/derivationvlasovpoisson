module
public import RieszChaos.ProofsB.Mid.MidChordLIntegral
public import RieszChaos.ProofsB.Mid.MidCLMChord
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- First j norm of the actual translated derivative difference,
including an arbitrary nonnegative measurable force weight.
The integral over the velocity chord costs exactly |offset|. -/
theorem mid_N8_weighted_difference_row {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g : Phase→Phase→(Pos→L[ℝ]ℝ))
    (hgd : ∀ x : Pos,∀ j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))
    (hDgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2))
    {C : ℝ} (hC : 0≤C)
    (hDb : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤C)
    (W : Phase→ℝ) (hWm : Measurable W) (hW0 : ∀ j,0≤W j) (Q : ℝ≥0∞)
    (hDr : ∀ i : Phase,∫⁻ j,ENNReal.ofReal (W j*‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖) ∂μ≤Q)
    (i : Phase) (t : Pos) :
    ∫⁻ j,ENNReal.ofReal (‖g (i.1,i.2+t) j-g i j‖*W j) ∂μ≤ENNReal.ofReal ‖t‖*Q := by
  let D (l : ℝ) (j : Phase) := ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) (i.2+l•t)‖
  have hmap : Measurable (fun q : ℝ×Phase=>((i.1,i.2+q.1•t),q.2)) :=
    (measurable_const.prodMk (measurable_const.add (measurable_fst.smul measurable_const))).prodMk measurable_snd
  have hDm : Measurable (Function.uncurry D) := (hDgm.comp hmap).norm
  have hD0 (l : ℝ) (j : Phase) : 0≤D l j := by unfold D; exact norm_nonneg (fderiv ℝ (fun v : Pos=>g (i.1,v) j) (i.2+l•t))
  have hD' (l : ℝ) (j : Phase) : D l j≤C := hDb (i.1,i.2+l•t) j
  have H := mid_chord_lintegral_bound W D hWm hDm hW0 hD0 hC hD' Q
    (fun l _=>hDr (i.1,i.2+l•t))
  have hp (j : Phase) : ENNReal.ofReal (‖g (i.1,i.2+t) j-g i j‖*W j)≤
      ENNReal.ofReal ‖t‖*ENNReal.ofReal (W j*(∫ l in (0:ℝ)..1,D l j)) := by
    have hh := mid_clm_chord_norm_le (fun v=>g (i.1,v) j) (hgd i.1 j) i.2 t
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hh (hW0 j))).trans_eq ?_
    rw [←ENNReal.ofReal_mul (norm_nonneg _)]
    congr 1
    ring
  refine (lintegral_mono hp).trans ?_
  have hDint : Measurable (fun j=>∫ l in (0:ℝ)..1,D l j) := by
    rw [show (fun j=>∫ l in (0:ℝ)..1,D l j)=(fun j=>∫ l,D l j ∂(volume.restrict (Ioc (0:ℝ) 1))) from
      funext (fun _=>intervalIntegral.integral_of_le zero_le_one)]
    exact (hDm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable (fun j=>ENNReal.ofReal (W j*(∫ l in (0:ℝ)..1,D l j))) := (hWm.mul hDint).ennreal_ofReal
  rw [lintegral_const_mul _ hm]
  exact mul_le_mul_of_nonneg_left H bot_le
end RieszChaos.ProofsB

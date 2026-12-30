module

public import RieszChaos.ProofsB.Cut.DiscardKernel
public import RieszChaos.ProofsB.Cut.ChartDecay

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- A velocity envelope bounds each radial phase integral by a spatial
integral and a velocity convolution. -/
theorem cut_discard_row_lintegral {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) {W U V : Pos → ℝ≥0∞} (hW : Measurable W)
    (hU : Measurable U) (hV : Measurable V)
    (hd : ∀ z, ENNReal.ofReal (f s z) ≤ W (velocity z))
    (z : Phase) :
    (∫⁻ w, U (position z - position w) * V (velocity z - velocity w) ∂vlasovMeasure f s) ≤
      (∫⁻ x : Pos, U x) * ∫⁻ v : Pos, W v * V (velocity z - v) := by
  have hUx : Measurable (fun x : Pos => U (position z - x)) :=
    hU.comp (measurable_const.sub measurable_id)
  have hVv : Measurable (fun v : Pos => V (velocity z - v)) :=
    hV.comp (measurable_const.sub measurable_id)
  have hm : Measurable (fun w : Phase => U (position z - position w) *
      V (velocity z - velocity w)) := (hUx.comp measurable_fst).mul (hVv.comp measurable_snd)
  rw [vlasovMeasure, lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hm]
  calc
    _ ≤ ∫⁻ w : Phase, U (position z - position w) *
        (W (velocity w) * V (velocity z - velocity w)) := by
      apply lintegral_mono
      intro w
      change ENNReal.ofReal (f s w) * (U (position z - position w) * V (velocity z - velocity w)) ≤ _
      rw [mul_left_comm (ENNReal.ofReal (f s w))]
      exact mul_le_mul' le_rfl (mul_le_mul' (hd w) le_rfl)
    _ = (∫⁻ x : Pos, U (position z - x)) * ∫⁻ v : Pos, W v * V (velocity z - v) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod_mul hUx.aemeasurable (hW.mul hVv).aemeasurable
    _ = _ := by rw [((volume : Measure Pos).measurePreserving_sub_left (position z)).lintegral_comp hU]

/-- A bounded velocity envelope allows an additional factor given by
the volume integral of the relative velocity restriction. -/
theorem cut_discard_row_lintegral_velocity {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) {W U V : Pos → ℝ≥0∞} (hW : Measurable W)
    (hU : Measurable U) (hV : Measurable V)
    (hd : ∀ z, ENNReal.ofReal (f s z) ≤ W (velocity z))
    {C : ℝ≥0∞} (hC : ∀ v, W v ≤ C) (z : Phase) :
    (∫⁻ w, U (position z - position w) * V (velocity z - velocity w) ∂vlasovMeasure f s) ≤
      (∫⁻ x : Pos, U x) * (C * ∫⁻ v : Pos, V v) := by
  refine (cut_discard_row_lintegral hf hW hU hV hd z).trans (mul_le_mul' le_rfl ?_)
  calc
    _ ≤ ∫⁻ v : Pos, C * V (velocity z - v) :=
      lintegral_mono fun v => mul_le_mul' (hC v) le_rfl
    _ = C * ∫⁻ v : Pos, V (velocity z - v) :=
      lintegral_const_mul _ (hV.comp (measurable_const.sub measurable_id))
    _ = _ := by rw [((volume : Measure Pos).measurePreserving_sub_left (velocity z)).lintegral_comp hV]

end RieszChaos.ProofsB

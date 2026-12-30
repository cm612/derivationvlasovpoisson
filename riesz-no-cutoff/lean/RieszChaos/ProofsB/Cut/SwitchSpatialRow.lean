module

public import RieszChaos.ProofsB.Cut.SwitchDerivative
public import RieszChaos.ProofsB.Cut.SwitchSpatial
public import RieszChaos.ProofsB.Sign.SignSwitchMeasure

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal InnerProductSpace

/-- The force-weighted spatial slice for the physical velocity derivative. -/
theorem cut_switch_spatial_row {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (i : Phase) (w : Pos), i.2 ≠ w →
      let W := i.2 - w
      let B := predictionRadius row N (signB row N) W
      let ρ := predictionRho row N (signB row N) W
      let L := 3 * B + 3 * signm row N * ‖W‖
      L ≤ 1 / 2 →
      (∫⁻ x : Pos, ENNReal.ofReal
        (‖fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) (x,w)) i.2‖ *
         ‖rieszKernel α (i.1 - x)‖)) ≤
        ENNReal.ofReal (C * (B * (‖W‖⁻¹ + ρ⁻¹) * (2 + Real.logb 2 (L / B)))) := by
  obtain ⟨A, hA, hsharp⟩ := cut_switch_velocity_sharp hχ row hrow
  refine ⟨A * 32400, by positivity, ?_⟩
  intro N hN i w hw W B ρ L hL
  let S := {Y : Pos | switchMinimum row N Y W ≤ 8}
  let F (Y : Pos) := ENNReal.ofReal
    (‖rieszKernel α Y‖ * (|switchMinimizer row N Y W| / B + ρ⁻¹))
  let e := subLeftEquiv i.1
  have hB : 0 < B := predictionRadius_pos row hN (swi_signB_pos row hN) W
  have hρ : 0 < ρ := predictionRho_pos row N (signB row N) W
    (predictionTheta_pos row hN (swi_signB_pos row hN))
  have hW : W ≠ 0 := sub_ne_zero.mpr hw
  have hmc : Continuous (fun Y : Pos => switchMinimum row N Y W) :=
    (swi_minimum_comp_contDiff row hN (contDiff_id.prodMk contDiff_const)).continuous
  have hS : MeasurableSet S := hmc.measurable measurableSet_Iic
  have hτ : Measurable (fun Y : Pos => switchMinimizer row N Y W) := by
    unfold switchMinimizer
    fun_prop
  have hτ' : Measurable (fun Y => |switchMinimizer row N Y W|) := by
    simpa only [Real.norm_eq_abs] using hτ.norm
  have hF : Measurable F :=
    ((measurable_rieszKernel α).norm.mul
      ((hτ'.div_const B).add_const ρ⁻¹)).ennreal_ofReal
  have hE : MeasurePreserving e (volume : Measure Pos) volume := measurePreserving_subLeftEquiv i.1
  have hBnd := cut_switch_spatial_weight hα1 hα2 row hN hW hL
  calc
    _ ≤ ∫⁻ x : Pos, ENNReal.ofReal A * ((S.indicator F) ∘ e) x := by
      apply lintegral_mono
      intro x
      have he : e x = i.1 - x := subLeftEquiv_apply i.1 x
      have h := hsharp N hN i (x,w)
      change ‖fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) (x,w)) i.2‖ ≤
        A * switchS row N i (x,w) * (|switchMinimizer row N (i.1 - x) W| / B + ρ⁻¹) at h
      by_cases hx : e x ∈ S
      · have hSw : switchS row N i (x,w) = 1 := by
          change switchMinimum row N (e x) W ≤ 8 at hx
          rw [he] at hx
          exact ite_eq_left hx
        change _ ≤ ENNReal.ofReal A * S.indicator F (e x)
        rw [indicator_of_mem hx, he]
        dsimp only [F]
        rw [← ENNReal.ofReal_mul hA]
        apply ENNReal.ofReal_le_ofReal
        rw [hSw, mul_one] at h
        calc
          _ ≤ (A * (|switchMinimizer row N (i.1 - x) W| / B + ρ⁻¹)) *
              ‖rieszKernel α (i.1 - x)‖ :=
            mul_le_mul_of_nonneg_right h (norm_nonneg _)
          _ = _ := by ring
      · have hSw : switchS row N i (x,w) = 0 := by
          change ¬ switchMinimum row N (e x) W ≤ 8 at hx
          rw [he] at hx
          exact ite_eq_right hx
        rw [hSw, mul_zero, zero_mul] at h
        have hz := le_antisymm h (norm_nonneg _)
        simp only [hz, zero_mul, ENNReal.ofReal_zero, Function.comp_apply, indicator_of_notMem hx]
        exact zero_le
    _ = ENNReal.ofReal A * ∫⁻ Y in S, F Y := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hpull : (∫⁻ x, ((S.indicator F) ∘ e) x) = ∫⁻ Y, S.indicator F Y :=
        hE.lintegral_comp (hF.indicator hS)
      rw [hpull, lintegral_indicator hS]
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (32400 * B * (‖W‖⁻¹ + ρ⁻¹) *
        (2 + Real.logb 2 (L / B))) := by
      gcongr <;> exact hBnd
    _ = _ := by
      rw [← ENNReal.ofReal_mul hA]
      congr 1
      ring

end RieszChaos.ProofsB

module

public import ChaosF.Section3.Proofs.GtMassBox

/-! # Part F, Section 3: the sheared box bound for the marks (`gg_marks`, part 1)

`gm_shear_box`: the set `{z | ‖z.1 + a z.2 - x₀‖ ≤ H ρ, ‖z.2 - c‖ ≤ ρ}` (the mark coordinates of
the launch marks, sheared by the slab offset `a`) has one-mark mass `≤ C (Hρ)³ min(1,ρ)³`.
The proof is Fubini in the order (velocity, position): for fixed velocity the position set is a
ball of radius `Hρ`, and the density is bounded by `Cf exp(-cf |v|)` uniformly in the position. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- The sheared box bound. -/
lemma gm_shear_box (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (a H ρ : ℝ) (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (x0 c2 : Pos) :
    CoulombCutoff.initialMeasure (f t₀)
        {z : Phase | ‖z.1 + a • z.2 - x0‖ ≤ H * ρ ∧ ‖z.2 - c2‖ ≤ ρ}
      ≤ ENNReal.ofReal (gm_Cb Cf cf * ((H * ρ) ^ 3 * (min 1 ρ) ^ 3)) := by
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hJr : 0 ≤ (gm_J cf).toReal := ENNReal.toReal_nonneg
  have hJ : gm_J cf = ENNReal.ofReal (gm_J cf).toReal :=
    (ENNReal.ofReal_toReal (gm_J_ne_top cf hf.c_pos)).symm
  have hS0 : 0 ≤ sp_C0 := sp_C0_nonneg
  have hpt : t₀ ∈ paddedWindow T pad :=
    ⟨by linarith [ht₀.1, hf.pad_pos], by linarith [ht₀.2, hf.pad_pos]⟩
  have hdens : ∀ z : Phase, f t₀ z ≤ Cf * Real.exp (-cf * ‖z.2‖) :=
    fun z => gm_dens_decay T pad Cf cf f hf t₀ hpt z
  have m1 : Measurable (fun z : Phase => ‖z.1 + a • z.2 - x0‖) := by fun_prop
  have m2 : Measurable (fun z : Phase => ‖z.2 - c2‖) := by fun_prop
  have hS : MeasurableSet {z : Phase | ‖z.1 + a • z.2 - x0‖ ≤ H * ρ ∧ ‖z.2 - c2‖ ≤ ρ} :=
    (measurableSet_le m1 measurable_const).inter (measurableSet_le m2 measurable_const)
  set S := {z : Phase | ‖z.1 + a • z.2 - x0‖ ≤ H * ρ ∧ ‖z.2 - c2‖ ≤ ρ} with hSdef
  set g : Phase → ℝ≥0∞ := fun z => ENNReal.ofReal (Cf * Real.exp (-cf * ‖z.2‖)) with hgdef
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (by fun_prop)
  -- the inner bound: the position slice is a ball of radius `Hρ`
  have hin : ∀ v : Pos, ∫⁻ w, S.indicator g (w, v) ≤
      (Metric.closedBall c2 ρ).indicator
        (fun v => ENNReal.ofReal (sp_C0 * (H * ρ) ^ 3) * ENNReal.ofReal (Cf * Real.exp (-cf * ‖v‖))) v := by
    intro v
    by_cases hv : v ∈ Metric.closedBall c2 ρ
    · rw [Set.indicator_of_mem hv]
      calc ∫⁻ w, S.indicator g (w, v)
          ≤ ∫⁻ w, (Metric.closedBall (x0 - a • v) (H * ρ)).indicator
              (fun _ => ENNReal.ofReal (Cf * Real.exp (-cf * ‖v‖))) w := by
            refine lintegral_mono fun w => ?_
            by_cases hw : (w, v) ∈ S
            · rw [Set.indicator_of_mem hw]
              have hw1 : w ∈ Metric.closedBall (x0 - a • v) (H * ρ) := by
                rw [Metric.mem_closedBall, dist_eq_norm]
                have e : w - (x0 - a • v) = w + a • v - x0 := by abel
                rw [e]
                exact hw.1
              rw [Set.indicator_of_mem hw1]
            · simp [Set.indicator_of_notMem hw]
        _ = ENNReal.ofReal (sp_C0 * (H * ρ) ^ 3) * ENNReal.ofReal (Cf * Real.exp (-cf * ‖v‖)) := by
            rw [lintegral_indicator_const measurableSet_closedBall, gm_vol_ball _ _
              (mul_nonneg hH hρ), mul_comm]
    · rw [Set.indicator_of_notMem hv]
      have h0 : ∀ w, S.indicator g (w, v) = 0 := fun w => by
        rw [Set.indicator_of_notMem]
        intro hw
        exact hv (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hw.2)
      simp [h0]
  have hsplit : ∫⁻ z, S.indicator g z = ∫⁻ v, ∫⁻ w, S.indicator g (w, v) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_symm _ (hgm.indicator hS).aemeasurable
  have hmain : CoulombCutoff.initialMeasure (f t₀) S ≤
      ∫⁻ v, (Metric.closedBall c2 ρ).indicator
        (fun v => ENNReal.ofReal (sp_C0 * (H * ρ) ^ 3) * ENNReal.ofReal (Cf * Real.exp (-cf * ‖v‖))) v := by
    calc CoulombCutoff.initialMeasure (f t₀) S
        = ∫⁻ z in S, ENNReal.ofReal (f t₀ z) := by
          unfold CoulombCutoff.initialMeasure
          rw [withDensity_apply' _ S]
      _ ≤ ∫⁻ z in S, g z := setLIntegral_mono' hS fun z _ => ENNReal.ofReal_le_ofReal (hdens z)
      _ = ∫⁻ z, S.indicator g z := (lintegral_indicator hS g).symm
      _ = ∫⁻ v, ∫⁻ w, S.indicator g (w, v) := hsplit
      _ ≤ _ := lintegral_mono hin
  refine hmain.trans ?_
  rw [lintegral_indicator measurableSet_closedBall, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hX : 0 ≤ (H * ρ) ^ 3 := pow_nonneg (mul_nonneg hH hρ) 3
  have hA : 0 ≤ sp_C0 * (H * ρ) ^ 3 := mul_nonneg hS0 hX
  rcases le_total ρ 1 with hρ1 | hρ1
  · have hmin : min 1 ρ = ρ := min_eq_right hρ1
    rw [hmin]
    have hI : ∫⁻ v in Metric.closedBall c2 ρ, ENNReal.ofReal (Cf * Real.exp (-cf * ‖v‖))
        ≤ ENNReal.ofReal Cf * ENNReal.ofReal (sp_C0 * ρ ^ 3) := by
      calc _ ≤ ∫⁻ v in Metric.closedBall c2 ρ, ENNReal.ofReal Cf :=
            setLIntegral_mono' measurableSet_closedBall fun v _ =>
              ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hCf
                (Real.exp_le_one_iff.2 (by rw [neg_mul]; exact neg_nonpos.2 (mul_nonneg hf.c_pos.le (norm_nonneg v)))))
        _ = _ := by rw [setLIntegral_const, gm_vol_ball _ _ hρ]
    have hY : 0 ≤ sp_C0 * ρ ^ 3 := mul_nonneg hS0 (pow_nonneg hρ 3)
    calc ENNReal.ofReal (sp_C0 * (H * ρ) ^ 3) * ∫⁻ v in Metric.closedBall c2 ρ, ENNReal.ofReal (Cf * Real.exp (-cf * ‖v‖))
        ≤ ENNReal.ofReal (sp_C0 * (H * ρ) ^ 3) * (ENNReal.ofReal Cf * ENNReal.ofReal (sp_C0 * ρ ^ 3)) :=
          by gcongr
      _ = ENNReal.ofReal ((sp_C0 * (H * ρ) ^ 3) * (Cf * (sp_C0 * ρ ^ 3))) := by
          rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hCf]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          unfold gm_Cb
          have hX' : 0 ≤ (H * ρ) ^ 3 * ρ ^ 3 := mul_nonneg hX (pow_nonneg hρ 3)
          have key : 0 ≤ Cf * sp_C0 * (gm_J cf).toReal * ((H * ρ) ^ 3 * ρ ^ 3) :=
            mul_nonneg (mul_nonneg (mul_nonneg hCf hS0) hJr) hX'
          nlinarith [key]
  · have hmin : min 1 ρ = 1 := min_eq_left hρ1
    rw [hmin, one_pow, mul_one]
    have hI : ∫⁻ v in Metric.closedBall c2 ρ, ENNReal.ofReal (Cf * Real.exp (-cf * ‖v‖))
        ≤ ENNReal.ofReal Cf * gm_J cf :=
      (setLIntegral_le_lintegral _ _).trans (le_of_eq (gm_scaled Cf cf hCf))
    rw [hJ] at hI
    calc ENNReal.ofReal (sp_C0 * (H * ρ) ^ 3) * ∫⁻ v in Metric.closedBall c2 ρ, ENNReal.ofReal (Cf * Real.exp (-cf * ‖v‖))
        ≤ ENNReal.ofReal (sp_C0 * (H * ρ) ^ 3) * (ENNReal.ofReal Cf * ENNReal.ofReal (gm_J cf).toReal) :=
          by gcongr
      _ = ENNReal.ofReal ((sp_C0 * (H * ρ) ^ 3) * (Cf * (gm_J cf).toReal)) := by
          rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hCf]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          unfold gm_Cb
          have key : 0 ≤ Cf * sp_C0 * (gm_J cf).toReal * (H * ρ) ^ 3 :=
            mul_nonneg (mul_nonneg (mul_nonneg hCf hS0) hJr) hX
          have key2 : 0 ≤ Cf * sp_C0 * sp_C0 * (H * ρ) ^ 3 :=
            mul_nonneg (mul_nonneg (mul_nonneg hCf hS0) hS0) hX
          nlinarith [key, key2]

end ChaosF.Proofs

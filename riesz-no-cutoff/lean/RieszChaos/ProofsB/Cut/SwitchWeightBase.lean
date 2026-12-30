module

public import RieszChaos.ProofsB.Cut.SwitchMeanBase
public import RieszChaos.ProofsB.Cut.SwitchScale
public import RieszChaos.ProofsB.Cut.SwitchSpatialRow
public import RieszChaos.ProofsB.Cut.SwitchSpeedMean
public import RieszChaos.ProofsB.Cut.SwitchGradMeas

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 450000 in
/-- Conditional force-weighted switch mean, with the support radius and
the logarithmic shell count stated explicitly on the velocity cutoff. -/
theorem cut_switch_weighted_conditional_base {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ s ∈ Icc (0 : ℝ) T,
    ∀ (i : Phase) (U D : ℝ), 0 ≤ D →
      (∀ W : Pos, ‖W‖ ≤ U →
        let B := predictionRadius row N (signB row N) W
        let L := 3 * B + 3 * signm row N * ‖W‖
        L ≤ 1 / 2 ∧ 2 + Real.logb 2 (L / B) ≤ D) →
      (∫⁻ j in {j : Phase | ‖i.2 - j.2‖ ≤ U},
        ENNReal.ofReal (‖fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) j) i.2‖ *
          ‖rieszKernel α (i.1 - j.1)‖) ∂vlasovMeasure f s) ≤
        ENNReal.ofReal (C * (1 + ‖i.2‖) * (signB row N * D)) := by
  obtain ⟨Cp, hCp, hp⟩ := cut_switch_spatial_row hα1 hα2 hχ row hrow
  obtain ⟨Cv, hCv, hv⟩ := cut_switch_speed_mean row hrow
  obtain ⟨Cf, hCf, hfd⟩ := cut_phase_density_decay_base hf
  refine ⟨Cf * Cp * Cv, by positivity, ?_⟩
  intro N hN s hs i U D hD hcut
  let b := signB row N
  have hb : 0 < b := swi_signB_pos row hN
  let ρ (w : Pos) := predictionRho row N b (i.2 - w)
  let G (w : Pos) := (1 + ‖w‖ ^ 2) ^ (-4 : ℝ)
  let A (j : Phase) := ‖fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) j) i.2‖ *
    ‖rieszKernel α (i.1 - j.1)‖
  let S := {j : Phase | ‖i.2 - j.2‖ ≤ U}
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hfm : Measurable (fun j : Phase => ENNReal.ofReal (f s j)) :=
    (hf.toC2.contDiff_two s hs').continuous.measurable.ennreal_ofReal
  have hS : MeasurableSet S := measurableSet_le
    ((measurable_const.sub measurable_snd).norm) measurable_const
  have hAm : Measurable A :=
    ((cut_switch_first_derivative_measurable hχ row hN).comp
      (measurable_const.prodMk measurable_id)).norm.mul
      ((measurable_rieszKernel α).comp (measurable_const.sub measurable_fst)).norm
  let Q (j : Phase) := ENNReal.ofReal (f s j) * S.indicator (fun z => ENNReal.ofReal (A z)) j
  have hQ : Measurable Q := hfm.mul (hAm.ennreal_ofReal.indicator hS)
  let V (w : Pos) := G w * (ρ w ^ (-predictionP row) * (‖i.2-w‖⁻¹ + (ρ w)⁻¹))
  let M := Cf * Cp * (b * D)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hvbound := hv N hN i.2
  have hposition (w : Pos) (hw : w ≠ i.2) : (∫⁻ x : Pos, Q (x,w)) ≤
      ENNReal.ofReal M * ENNReal.ofReal (V w) := by
    by_cases hUw : ‖i.2 - w‖ ≤ U
    · have ⟨hshort, hlog⟩ := hcut (i.2 - w) hUw
      let B := predictionRadius row N b (i.2 - w)
      let L := 3 * B + 3 * signm row N * ‖i.2 - w‖
      have hpos := hp N hN i w hw.symm hshort
      have hg : 0 ≤ G w := by dsimp [G]; positivity
      have hρ : 0 < ρ w := predictionRho_pos row N b (i.2-w)
        (predictionTheta_pos row hN hb)
      have hB : 0 < B := predictionRadius_pos row hN hb (i.2-w)
      have hlogmul : Cp * (B * (‖i.2-w‖⁻¹ + (ρ w)⁻¹) * (2 + Real.logb 2 (L / B))) ≤
          Cp * (B * (‖i.2-w‖⁻¹ + (ρ w)⁻¹) * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) hCp
      calc
        _ ≤ ∫⁻ x : Pos, ENNReal.ofReal (Cf * G w) * ENNReal.ofReal (A (x,w)) := by
          apply lintegral_mono
          intro x
          have hx : (x,w) ∈ S := hUw
          dsimp only [Q]
          rw [indicator_of_mem hx]
          have hd : ENNReal.ofReal (f s (x,w)) ≤ ENNReal.ofReal (Cf * G w) :=
            ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hfd s hs' _))
          gcongr
        _ = ENNReal.ofReal (Cf * G w) * ∫⁻ x : Pos, ENNReal.ofReal (A (x,w)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Cf * G w) *
            ENNReal.ofReal (Cp * (B * (‖i.2-w‖⁻¹ + (ρ w)⁻¹) * D)) :=
          by
            have hh := hpos.trans (ENNReal.ofReal_le_ofReal hlogmul)
            gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hCf hg), ← ENNReal.ofReal_mul hM]
          congr 1
          change (Cf * G w) * (Cp * ((b * ρ w ^ (-predictionP row)) *
            (‖i.2 - w‖⁻¹ + (ρ w)⁻¹) * D)) = _
          dsimp [M, V]
          ring
    · have hQ0 (x : Pos) : Q (x,w) = 0 := by
        dsimp only [Q]
        rw [indicator_of_notMem (show (x,w) ∉ S from hUw), mul_zero]
      simp [hQ0]
  have hne : ∀ᵐ w : Pos ∂volume, w ≠ i.2 := by
    rw [ae_iff]
    simp
  calc
    _ = ∫⁻ j, Q j := by
      rw [← lintegral_indicator hS, vlasovMeasure,
        lintegral_withDensity_eq_lintegral_mul _ hfm (hAm.ennreal_ofReal.indicator hS)]
      rfl
    _ = ∫⁻ w : Pos, ∫⁻ x : Pos, Q (x,w) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod_symm Q hQ.aemeasurable
    _ ≤ ∫⁻ w : Pos, ENNReal.ofReal M * ENNReal.ofReal (V w) :=
      lintegral_mono_ae (hne.mono fun w hw => hposition w hw)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal (Cv * (1 + ‖i.2‖)) := by gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_mul hM]
          congr 1
          dsimp [M, b]
          ring

open Set Filter MeasureTheory

/-- Force-weighted switch mean on the relative-velocity cutoff. The
velocity exponent in the cutoff can be taken arbitrarily small. -/
theorem cut_switch_weighted_mean_base {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) T, ∀ i : Phase,
      (∫⁻ j in {j : Phase | ‖i.2 - j.2‖ ≤ 2 * (N : ℝ) ^ min η (1 / 20)},
        ENNReal.ofReal (‖fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) j) i.2‖ *
          ‖rieszKernel α (i.1 - j.1)‖) ∂vlasovMeasure f s) ≤
        ENNReal.ofReal (C * (1 + ‖i.2‖) * signB row N * (N : ℝ) ^ η) := by
  obtain ⟨C, hC, hbound⟩ := cut_switch_weighted_conditional_base hf hα1 hα2 hχ row hrow
  obtain ⟨D, hD, hscale⟩ := cut_switch_scale row hrow hη
  refine ⟨C * D, by positivity, ?_⟩
  filter_upwards [hscale] with N ⟨hN, hNscale⟩ s hs i
  refine (hbound N hN s hs i (2 * (N : ℝ) ^ min η (1 / 20)) (D * (N : ℝ) ^ η)
    (by positivity) hNscale).trans_eq ?_
  congr 1
  ring

end RieszChaos.ProofsB

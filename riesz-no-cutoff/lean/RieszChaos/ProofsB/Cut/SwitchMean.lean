module

public import RieszChaos.ProofsB.Sign.SignSwitchVisit

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- The switch support has one-mark mean of order `signM`, with the
linear velocity weight on the fixed mark. -/
theorem cut_switch_mean {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ i : Phase,
        (∫⁻ j, ENNReal.ofReal (switchS row N i j) ∂vlasovMeasure f s) ≤
          ENNReal.ofReal (C * (1 + ‖velocity i‖) * signM row N) := by
  obtain ⟨C, hC, hbound⟩ := switchS_volume_integral_le hf row hrow
  refine ⟨C, hC, fun N hN s hs i => ?_⟩
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hf₀ (j : Phase) : 0 ≤ f s j := (hf.toBaseProfile.positive s hs' j).le
  have hfm : Measurable (fun j : Phase => ENNReal.ofReal (f s j)) :=
    (hf.toBaseProfile.toC2.contDiff_two s hs').continuous.measurable.ennreal_ofReal
  have hsm : Measurable (fun j : Phase => ENNReal.ofReal (switchS row N i j)) :=
    ((measurable_switchS row hN).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hs₀ (j : Phase) : 0 ≤ switchS row N i j := by unfold switchS; split <;> norm_num
  rw [vlasovMeasure, lintegral_withDensity_eq_lintegral_mul _ hfm hsm]
  calc
    _ = ∫⁻ j, ENNReal.ofReal (f s j * switchS row N i j) :=
      lintegral_congr fun j => (ENNReal.ofReal_mul (hf₀ j)).symm
    _ = ENNReal.ofReal (∫ j, f s j * switchS row N i j) :=
      (ofReal_integral_eq_lintegral_ofReal (hbound N hN s hs i).1
        (ae_of_all _ fun j => mul_nonneg (hf₀ j) (hs₀ j))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hbound N hN s hs i).2

end RieszChaos.ProofsB

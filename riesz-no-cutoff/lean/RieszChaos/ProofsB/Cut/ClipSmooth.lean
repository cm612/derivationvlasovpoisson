module

public import RieszChaos.ProofsB.Cut.CutMicroEnd

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set

/-- Clipping gives a bounded smooth symmetric correction even when the raw
symbol has polynomial growth and the raw observable is not bounded. -/
theorem cut_clip_smooth (h0 : cut_E0) (D : CutTrial) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      SmoothSymmetricCorrection D.T (D.S N) (cut_clipped D n N) ∧
      ∀ s Z, |cut_clipped D n N s Z| ≤ 2 * cut_threshold N := by
  filter_upwards [h0 D] with n hn
  filter_upwards [hn, eventually_ge_atTop (1 : ℕ)] with N h hN
  obtain ⟨hm,ht,hc,hp,_⟩ := h
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hl : 0 < cut_threshold N := by unfold cut_threshold; positivity
  have hΛ : ContDiff ℝ 1 micLambda := micLambda_contDiff.of_le (by simp)
  have hΛd := hΛ.differentiable (by norm_num)
  have hbd : ∀ s Z, |cut_clipped D n N s Z| ≤ 2 * cut_threshold N :=
    fun _ _ => micTrunc_abs_le micLambda_abs_le_two hl _
  refine ⟨⟨⟨?_, ⟨_, mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hl.le, fun s _ => hbd s⟩, ?_⟩,
    ?_, ?_⟩, hbd⟩
  · exact measurable_const.mul (hΛ.continuous.measurable.comp (hm.div_const (cut_threshold N)))
  · intro s hs Z hZ
    exact (micTrunc_hasDerivAt hΛd hl _).differentiableAt.comp_differentiableWithinAt s (ht s hs Z hZ)
  · have hf : ContDiff ℝ 1 (fun x : ℝ => cut_threshold N * micLambda (x / cut_threshold N)) :=
      contDiff_const.mul (hΛ.comp (contDiff_id.div_const _))
    exact hf.comp_contDiffOn hc
  · intro s σ Z
    simp only [cut_clipped, micTruncObs, hp s σ Z]

end RieszChaos.ProofsB

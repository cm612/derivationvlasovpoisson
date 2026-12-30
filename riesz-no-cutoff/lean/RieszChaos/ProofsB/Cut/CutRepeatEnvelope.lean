module

public import RieszChaos.ProofsB.Cut.CutDefs
public import RieszChaos.ProofsB.Sign.SignBasic

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

/-- The absolute score multiplier has a polynomial integral envelope on
the whole configuration space, including off the good set. -/
theorem cut_repeat_score_envelope {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 T) (labels : ∀ N : ℕ, 2 ≤ N → Fin N × Fin N) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ Z : Config N,
      |(if hN : 2 ≤ N then ∫ u in (0 : ℝ)..signH row N,
        |cutPredictedSymbol (velocityScore f) χ row flow n s (labels N hN).1 (labels N hN).2 u Z|
        else 0)| ≤ C * (N : ℝ) ^ ((row.a : ℝ) * α) := by
  obtain ⟨C, hC, hψ⟩ := hf.score_boundedLipschitz.bounded
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN Z
  have hN1 : 1 ≤ N := (by decide : 1 ≤ 2).trans hN
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hN1)
  have hh := signH_pos row hN1
  have hh1 := signH_le_one hrow hN1
  simp only [dite_eq_left hN, cut_predictedSymbol_score]
  rw [intervalIntegral.integral_of_le hh.le,
    abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  let B := 2 * C * signA row N ^ (-α)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Real.rpow_nonneg (signA_pos row hN1).le _)
  have hpoint (u : ℝ) (hu : u ∈ Ioc 0 (signH row N)) :
      |predictionL row χ flow n s (labels N hN).1 (labels N hN).2 u Z| ≤ B := by
    have htime : s + u ∈ profileTimeInterval T :=
      ⟨add_nonneg hs.1 hu.1.le, by linarith [hs.2, hu.2, hh1]⟩
    exact abs_predictionL_le hα row hrow hχ flow n s hN1 _ _ u hC (hψ (s + u) htime) Z
  calc
    _ ≤ ∫ _u in Ioc (0 : ℝ) (signH row N), B := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) integrableOn_const
      exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hpoint)
    _ = signH row N * B := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hh.le]
    _ ≤ B := mul_le_of_le_one_left hB hh1
    _ = _ := by
      dsimp [B, signA, lengthScale]
      rw [← Real.rpow_mul hN0.le]
      congr 2 <;> ring

end RieszChaos.ProofsB

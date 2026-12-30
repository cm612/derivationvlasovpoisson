module

public import RieszChaos.ProofsB.Cut.CutRepeatGoodAssembly
public import RieszChaos.ProofsB.Cut.CutRepeatScoreMeas

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

/-- The score version of E1 with an explicit good-set moment input.
The complementary probability, envelope, and integrability are proved. -/
theorem cut_repeat_score_conditional {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    (hf : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    {s : ℝ} (hs : s ∈ Icc 0 T) (n : ℕ) (labels : ∀ N : ℕ, 2 ≤ N → Fin N × Fin N) :
    let P := fun N (Z : Config N) => if hN : 2 ≤ N then
      ∫ u in (0 : ℝ)..signH row N,
        |cutPredictedSymbol (velocityScore f) χ row flow n s (labels N hN).1 (labels N hN).2 u Z|
      else 0
    StarBound (fun N => ∫ Z in {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z},
        P N Z ^ 2 ∂productLaw f s N)
      (fun N => signH row N * signRstar row N ^ (2 * (row.d : ℝ))) →
    StarBound (fun N => ∫ Z, P N Z ^ 2 ∂productLaw f s N)
      (fun N => signH row N * signRstar row N ^ (2 * (row.d : ℝ))) := by
  intro P hg
  obtain ⟨C, hC, hP⟩ := cut_repeat_score_envelope hα hf hχ hrow flow n hs labels
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    hf.isProbabilityMeasure_vlasovMeasure hframe (profileTimeInterval_subset hs)
  have hi : ∀ᶠ N : ℕ in atTop, Integrable (fun Z => P N Z ^ 2) (productLaw f s N) := by
    filter_upwards [hP, eventually_ge_atTop (2 : ℕ)] with N hPN hN
    have hN1 : 1 ≤ N := (by decide : 1 ≤ 2).trans hN
    haveI : IsFiniteMeasure (productLaw f s N) := by rw [productLaw_eq_pi]; infer_instance
    have hm : Measurable (P N) := by
      dsimp [P]
      simp only [dite_eq_left hN]
      exact cut_repeat_score_meas hf hχ hrow flow n hs hN1 _ _
    have hcap : ∀ Z, |P N Z| ≤ C * (N : ℝ) ^ ((row.a : ℝ) * α) := hPN
    refine (integrable_const ((C * (N : ℝ) ^ ((row.a : ℝ) * α)) ^ 2)).mono'
      ((hm.pow_const 2).aestronglyMeasurable) (ae_of_all _ fun Z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (P N Z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcap Z) 2
  exact cut_repeat_from_good_conditional hα hrow hd hf hframe hχ hs hC hP hi hg

end RieszChaos.ProofsB

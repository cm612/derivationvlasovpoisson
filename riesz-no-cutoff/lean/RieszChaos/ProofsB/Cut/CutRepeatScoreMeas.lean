module

public import RieszChaos.ProofsB.Cut.CutSymbolMeas
public import RieszChaos.ProofsB.Cut.CutRepeatEnvelope
public import RieszChaos.Proofs.PulledBackContinuity

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open RieszChaos.Proofs

/-- The score may be extended by clamping time without affecting the
integral over the prediction window. -/
theorem cut_repeat_score_meas {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 T) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Measurable (fun Z => ∫ u in (0 : ℝ)..signH row N,
      |cutPredictedSymbol (velocityScore f) χ row flow n s i j u Z|) := by
  let a : ℝ → Phase → Pos := fun t => velocityScore f (max 0 (min t (T + 1)))
  have ha : Measurable (Function.uncurry a) := by
    let g : ℝ × Phase → ℝ × Phase := fun p => (max 0 (min p.1 (T + 1)), p.2)
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hm : MapsTo g univ (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
      intro p _
      exact ⟨⟨le_max_left _ _, max_le (by linarith [hf.hT]) (min_le_right _ _)⟩, mem_univ _⟩
    have hc := (pr_score_continuousOn hf.toC2).comp hg.continuousOn hm
    exact (continuousOn_univ.mp hc).measurable
  have hF := cut_meas_predictedSymbol ha hχ row flow n hN i j
  have hm0 : Measurable (fun p : Config N × ℝ => ((s, p.1), p.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hm0' := (hF.comp hm0).norm
  have hm : Measurable (fun p : Config N × ℝ =>
      |cutPredictedSymbol a χ row flow n s i j p.2 p.1|) := by
    simpa only [Real.norm_eq_abs, Function.comp_apply] using hm0'
  have hi : Measurable (fun Z => ∫ u in Ioc (0 : ℝ) (signH row N),
      |cutPredictedSymbol a χ row flow n s i j u Z|) :=
    (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0 : ℝ) (signH row N)))).measurable
  have heq : (fun Z => ∫ u in (0 : ℝ)..signH row N,
      |cutPredictedSymbol (velocityScore f) χ row flow n s i j u Z|) =
      (fun Z => ∫ u in Ioc (0 : ℝ) (signH row N),
        |cutPredictedSymbol a χ row flow n s i j u Z|) := by
    funext Z
    rw [intervalIntegral.integral_of_le (signH_pos row hN).le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hs0 : 0 ≤ s + u := add_nonneg hs.1 hu.1.le
    have hsT : s + u ≤ T + 1 := by linarith [hs.2, hu.2, signH_le_one hrow hN]
    simp only [cutPredictedSymbol, a, min_eq_left hsT, max_eq_right hs0]
  rw [heq]
  exact hi

end RieszChaos.ProofsB

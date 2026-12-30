module
public import RieszChaos.ProofsB.Cut.PathDirectionRow
public import RieszChaos.ProofsB.Cut.RepShellCap

public import RieszChaos.ProofsB.Cut.RepRowApply
public import RieszChaos.ProofsB.Cut.CutRepeatPredictedCap
public import RieszChaos.ProofsB.Sign.SignBasic
public import RieszChaos.ProofsB.S11.Weighted.KernelDefs

@[expose] public section

namespace RieszChaos.ProofsB
open MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace

theorem cut_path_shell_cap {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (i j : Fin N) (Z : Config N), i ≠ j → PredictionGoodRow 1 α T f χ row flow s N Z →
      ∀ (a : ℝ → Phase → Pos) (C r : ℝ), 0 ≤ C → 0 < r → r ≤ signRstar row N →
      let h := signH row N
      let Y := fun u => position (predictedPath α χ row flow.Φ n s N i j i u Z) -
        position (predictedPath α χ row flow.Φ n s N i j j u Z)
      (∀ u ∈ Ioc 0 h, ∀ z z', ‖a (s + u) z - a (s + u) z'‖ ≤ C * phaseDist z z') →
      (∫ u in (0 : ℝ)..h, if r ≤ ‖Y u‖ ∧ ‖Y u‖ ≤ 2 * r then
          |cutPredictedSymbol a χ row flow n s i j u Z| else 0) ≤
        24 * C * r ^ (-1 + (row.d : ℝ)) := by
  filter_upwards [cut_path_direction_row hα hf hframe hχ hrow hd,
    cut_repeat_row_scales row hrow 0, eventually_ge_atTop (1 : ℕ)] with N H hscl hN
  intro s hs n hn i j Z hij hgood a C r hC hr hrR h Y ha
  by_cases hvis : ∃ u ∈ Ioc 0 h, cutPredictedSymbol a χ row flow n s i j u Z ≠ 0
  · obtain ⟨u, hu, hne⟩ := hvis
    have hsupp := cut_repeat_active_support (a := a) hχ hrow flow n s hN i j u Z hne
    obtain ⟨U, hU, e, he, hprog, hvel⟩ :=
      H s hs n hn i j Z hij hgood u (Ioc_subset_Icc_self hu) hsupp.2.1 hsupp.2.2
    have hU0 : 0 < U := by linarith [signW_pos row hN]
    have hrU : 2 * r ≤ 3 * U := by linarith [hscl.2.2.2]
    refine cut_repeat_predicted_cap_conditional (a := a) hα.pos hχ row hN hd flow n s i j Z
      hr (hrR.trans (S11.signRstar_le_one hrow hN)) hC hU0 hrU e he hprog ?_ ha
    exact fun v hv _ _ => hvel v (Ioc_subset_Icc_self hv)
  · push Not at hvis
    rw [intervalIntegral.integral_of_le (signH_pos row hN).le]
    have hzero : (∫ u in Ioc 0 h, if r ≤ ‖Y u‖ ∧ ‖Y u‖ ≤ 2 * r then
        |cutPredictedSymbol a χ row flow n s i j u Z| else 0) = 0 := by
      calc
        _ = ∫ _u in Ioc 0 h, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioc fun u hu => by simp [hvis u hu]
        _ = 0 := by simp
    rw [hzero]
    positivity

end RieszChaos.ProofsB

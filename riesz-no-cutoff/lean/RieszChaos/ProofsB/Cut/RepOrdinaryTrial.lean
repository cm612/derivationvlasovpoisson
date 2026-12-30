module

public import RieszChaos.ProofsB.Cut.RepOrdinary
public import RieszChaos.ProofsB.Cut.ChartDecay
public import RieszChaos.ProofsB.Cut.TrialTransfer

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

/-- The repeated-pair estimate for an ordinary score trial, with the
spatial chart supplied by the actual predictor. -/
theorem cut_repeat_ordinary_trial (D : CutTrial) (hD : cut_is_score D) :
    cut_uniform D (fun N => signH D.row N * signRstar D.row N ^ (2 * (D.row.d : ℝ)))
      fun n N s B => ∀ i j : Fin N, i ≠ j →
        let X := fun Z => (∫ u in (0 : ℝ)..signH D.row N, |cut_raw D n N s i j u Z|)^2
        Integrable X (productLaw (D.F N) s N) ∧ (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ B := by
  obtain ⟨C, hC, hW⟩ := cut_chart_ordinary_weight D hD.1.toBaseProfile hD.2.1
  let ν := (volume : Measure Pos).withDensity (cut_chart_weight C)
  let _ : IsFiniteMeasure ν := cut_chart_weight_finite C
  let Q := (ν univ * 64).toReal
  have hfinite : ν univ * 64 ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top ν _) (by norm_num)
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hco : ENNReal.ofReal Q = ν univ * 64 := ENNReal.ofReal_toReal hfinite
  unfold cut_uniform
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hchart : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ i j : Fin N, i ≠ j →
      ∀ u ∈ Ioc 0 (signH D.row N),
        ((productLaw D.g s N).restrict
          {Z : Config N | PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z}).map
            (fun Z => position (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z) -
              position (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z)) ≤
          ENNReal.ofReal Q • (volume : Measure Pos) := by
    filter_upwards [cut_chart_trial D hD.1.toBaseProfile] with N hN
    intro s hs i j hij u hu
    rw [hco]
    have hc := (hN s hs n hn (cut_chart_weight C) (cut_chart_weight_meas C)
      (hW N s hs) i j hij u (Ioc_subset_Icc_self hu)).1
    rwa [hD.2.1 N] at hc
  intro η hη
  obtain ⟨A, hA, hmom⟩ := cut_repeat_ordinary_from_chart D.hα hD.1.toBaseProfile D.frame
    D.hχ D.hrow D.hd hn hQ hchart η hη
  refine ⟨A, hA, ?_⟩
  filter_upwards [hmom, eventually_ge_atTop (1 : ℕ)] with N H hN
  intro s hs i j hij X
  have hEq (Z : Config N) : (∫ u in (0 : ℝ)..signH D.row N, |cut_raw D n N s i j u Z|) =
      ∫ u in (0 : ℝ)..signH D.row N,
        |cutPredictedSymbol (velocityScore D.g) D.χ D.row D.flow n s i j u Z| := by
    rw [intervalIntegral.integral_of_le (signH_pos D.row hN).le,
      intervalIntegral.integral_of_le (signH_pos D.row hN).le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hsu : s + u ∈ profileTimeInterval D.T :=
      ⟨add_nonneg hs.1 hu.1.le, by linarith [hs.2, hu.2, signH_le_one D.hrow hN]⟩
    simp only [cut_raw, cutPredictedSymbol, hD.2.2 N, flowClamp_eq_of_mem hsu]
  simpa only [X, hEq, hD.2.1 N] using H s hs i j hij

end RieszChaos.ProofsB

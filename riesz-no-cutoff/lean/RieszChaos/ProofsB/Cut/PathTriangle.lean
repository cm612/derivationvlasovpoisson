module
public import RieszChaos.ProofsB.Cut.PathChart
public import RieszChaos.ProofsB.Cut.MixEnvelope
public import RieszChaos.ProofsB.Cut.PathTrial

public import RieszChaos.ProofsB.Cut.ChartDecay

@[expose] public section

namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The actual triangle charts for the ordinary sampling law, together
with the finite and bounded retained velocity measure used in E2. -/
theorem cut_path_tri_ordinary_chart (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C ≥ 0,
      let ν := (volume : Measure Pos).withDensity (cut_chart_weight C)
      IsFiniteMeasure ν ∧ ν ≤ ENNReal.ofReal C • (volume : Measure Pos) ∧
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      let μ := (productLaw (D.F N) s N).restrict (cut_chart_good D s N)
      let root := (vlasovMeasure (D.F N) s).prod (ν.prod ν)
      let vol := (volume : Measure Pos).prod volume
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N), ∀ k ∈ predictionIndexSet i j,
      let R := fun Z : Config N => (Z i,velocity (Z j),velocity (Z k))
      let Y := cut_tree_position D n N s i j u
      μ.map (fun Z => (R Z, Y Z, position (Z k))) ≤ (64 : ℝ≥0∞) • root.prod vol ∧
        ∀ t ∈ Icc 0 (signH D.row N),
          μ.map (fun Z => (R Z, Y Z, cut_tree_position D n N s i k t Z)) ≤
            (4096 : ℝ≥0∞) • root.prod vol := by
  obtain ⟨C,hC,hW⟩ := cut_mix_chart_weight D hm
  let ν := (volume : Measure Pos).withDensity (cut_chart_weight C)
  letI hν : IsFiniteMeasure ν := cut_chart_weight_finite C
  refine ⟨C,hC,hν,?_,?_⟩
  · rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ (cut_chart_weight_bound hC))
  · filter_upwards [cut_path_chart_trial D (cut_path_trial D)] with N hN
    intro s hs n hn μ root vol i j hij u hu k hk
    exact (hN s hs n hn (cut_chart_weight C) (cut_chart_weight_meas C)
      (hW N s hs) i j hij u hu).2 k hk

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.Cut.TreeMixedTests
public import RieszChaos.ProofsB.Cut.PathRestricted

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Function Filter
open scoped ENNReal

theorem cut_path_tree_chart_tests (D : CutTrial) (hf : SgcPath D.α D.T D.g) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (ι : Type) [Fintype ι] (T : CutForest (N := N) ι m) (U : ι → Option ℝ),
    (∀ a t, U a = some t → t ∈ Icc 0 (signH D.row N)) →
    ∀ V : ℝ, 0 ≤ V → ∀ (ν : Measure Pos) [IsFiniteMeasure ν] (c : ℝ≥0∞),
    vlasovMeasure (D.F N) s ≤ volume.prod ν → ν ≤ c • (volume : Measure Pos) →
    ∀ G ⊆ cut_chart_good D s N, MeasurableSet G →
    ∀ (L : Config N → ℝ≥0∞), Measurable L →
    ∀ (S : ι → Pos → ℝ≥0∞), (∀ a, Measurable (S a)) →
    (∀ z ∈ G, L z ≤ ∏ a, cut_forest_test D.row N V (S a) (U a)
      (velocity (z (T.parent (T.child a)))) (velocity (z (T.child a)))
      (cut_forest_output D n N s T U z a)) →
    (∫⁻ z in G, L z ∂productLaw (D.F N) s N) ≤
      ((2 * 4^m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) *
      ∏ a, cut_forest_cost D.row N V c (ν univ) (∫⁻ y, S a y) (U a) := by
  filter_upwards [cut_path_forest_restricted D hf m,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn ι _ T U hu V hv ν _ c hμ hν G hg hG L hL S hm hdom
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    D.prob N hN s (profileTimeInterval_subset hs)
  exact cut_tree_mixed_tests T U D.hrow hN hv hμ hν hL hG
    (cut_forest_output_meas D n N s T U)
    (fun Z v => H s hs n hn ι T Z v U hu G hg) S hm _ (fun _ => le_rfl) hdom

end RieszChaos.ProofsB

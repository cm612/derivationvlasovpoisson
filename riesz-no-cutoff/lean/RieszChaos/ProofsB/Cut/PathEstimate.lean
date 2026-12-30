module
public import RieszChaos.ProofsB.Cut.PathRestricted

public import RieszChaos.ProofsB.Cut.ForestActual

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 650000 in
theorem cut_path_forest_estimate (D : CutTrial) (hf : SgcPath D.α D.T D.g) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (ι : Type) [Fintype ι] (T : CutForest (N := N) ι m) (U : ι → Option ℝ),
    (∀ a t, U a = some t → t ∈ Icc 0 (signH D.row N)) →
    ∀ V : ℝ, 0 ≤ V → ∀ (ν : Measure Pos) [IsFiniteMeasure ν] (c : ℝ≥0∞),
    vlasovMeasure (D.F N) s ≤ volume.prod ν → ν ≤ c • (volume : Measure Pos) →
    ∀ G ⊆ cut_chart_good D s N, MeasurableSet G →
    (∀ Z ∈ G, ∀ k l, ‖velocity (Z k) - velocity (Z l)‖ ≤ V) →
    ∀ S : Pos → ℝ≥0∞, Measurable S →
    (∀ Z ∈ G, ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc 0 (signH D.row N),
      ENNReal.ofReal |cut_raw D n N s i j t Z| ≤ S (cut_tree_position D n N s i j t Z)) →
    (∫⁻ Z in G, ∏ a, cut_forest_actual D n N s (T.child a) (T.parent (T.child a)) (U a) Z
        ∂productLaw (D.F N) s N) ≤
      ((2 * 4^m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) *
      ∏ a, cut_forest_cost D.row N V c (ν univ) (∫⁻ y, S y) (U a) := by
  filter_upwards [cut_path_forest_restricted D hf m,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn ι _ T U hu V hv ν _ c hμ hν G hg hG hvel S hS hdom
  letI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    D.prob N hN s ⟨hs.1,by linarith [hs.2]⟩
  have hm : Measurable (fun Z => ∏ a,
      cut_forest_actual D n N s (T.child a) (T.parent (T.child a)) (U a) Z) :=
    Finset.measurable_fun_prod _ fun a _ => cut_forest_actual_meas D n N hN s _ _ _
  refine cut_forest_mixed T U D.hrow hN hv hμ hν hm hG
    (cut_forest_output_meas D n N s T U)
    (fun Z v => H s hs n hn ι T Z v U hu G hg) S hS le_rfl ?_
  intro Z hz
  refine Finset.prod_le_prod fun a _ => ?_
  have hne : T.child a ≠ T.parent (T.child a) :=
    fun h => (T.lower _ (T.active a)).ne (congrArg T.depth h.symm)
  unfold cut_forest_output
  cases he : U a with
  | none =>
    simp only [cut_forest_actual,cut_forest_test,cut_forest_edge,
      cut_forest_switch_eq D.row N _ _ (hvel Z hz _ _)]
    exact le_of_eq (congrArg ENNReal.ofReal (cut_forest_switch_symm _ _ _ _))
  | some t => exact hdom Z hz _ _ hne t (hu a t he)

end RieszChaos.ProofsB

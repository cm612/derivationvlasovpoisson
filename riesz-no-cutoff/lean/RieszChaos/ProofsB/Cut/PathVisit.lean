module
public import RieszChaos.ProofsB.Cut.PathRestricted

public import RieszChaos.ProofsB.Cut.ForestVisitChart

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

/- The one-row estimate for a prediction and distinct visits attached to
either endpoint. The law enters only through the spatial density envelope. -/
set_option maxHeartbeats 740000 in
theorem cut_path_visit_estimate (D : CutTrial) (hf : SgcPath D.α D.T D.g) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (κ : Type) [Fintype κ] (i j : Fin N) (V : CutVisitLabels κ i j),
    ∀ u ∈ Icc 0 (signH D.row N), ∀ U : ℝ, 0 ≤ U →
    ∀ (ν : Measure Pos) [IsFiniteMeasure ν] (c : ℝ≥0∞),
    vlasovMeasure (D.F N) s ≤ volume.prod ν → ν ≤ c • (volume : Measure Pos) →
    ∀ G ⊆ cut_chart_good D s N, MeasurableSet G →
    (∀ Z ∈ G, ∀ k l, ‖velocity (Z k) - velocity (Z l)‖ ≤ U) →
    ∀ L : Config N → ℝ≥0∞, Measurable L →
    ∀ S : Pos → ℝ≥0∞, Measurable S →
    (∀ Z ∈ G, L Z ≤ S (cut_tree_position D n N s i j u Z) *
      ∏ a, ENNReal.ofReal (switchS D.row N (Z (cut_visit_anchor V a)) (Z (V.leaf a)))) →
    (∫⁻ Z in G, L Z ∂productLaw (D.F N) s N) ≤
      ((2 * 4^2 : ℝ≥0∞) ^ Module.finrank ℝ (Option κ → Pos)) * (∫⁻ y, S y) *
      ((ENNReal.ofReal (5400 * signM D.row N) * cut_forest_speed_cost D.row U c (ν univ)) ^
        Fintype.card κ * ν univ) := by
  filter_upwards [cut_path_forest_restricted D hf 2,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn κ _ i j V u hu U hU ν _ c hμ hν G hg hG hv L hL S hS hdom
  letI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    D.prob N hN s ⟨hs.1,hs.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have ht (a : Option κ) (t : ℝ) (he : cut_visit_times u a = some t) :
      t ∈ Icc 0 (signH D.row N) := by
    cases a with
    | none => exact (Option.some.inj he) ▸ hu
    | some a => cases he
  refine cut_forest_visit_law V D.hrow hN hU hμ hν hL hG
    (cut_forest_output_meas D n N s (cut_visit_forest V) (cut_visit_times u))
    (fun Z v => H s hs n hn _ (cut_visit_forest V) Z v _ ht G hg) S hS le_rfl ?_
  intro Z hz
  rw [cut_visit_output_seed]
  refine (hdom Z hz).trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun a _ => ?_))
  rw [cut_visit_output_leaf,cut_forest_switch_eq _ _ _ _ (hv Z hz _ _)]

end RieszChaos.ProofsB

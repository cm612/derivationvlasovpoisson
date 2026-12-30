module

public import RieszChaos.ProofsB.Cut.ForestVisitEstimate
public import RieszChaos.ProofsB.Cut.ForestVisitSum

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

noncomputable def cut_visit_chart_cost : ℝ≥0∞ :=
  (2 * 4^2 : ℝ≥0∞) ^ Module.finrank ℝ (Option Bool → Pos)

set_option maxHeartbeats 720000 in
theorem cut_forest_visit_raw (D : CutTrial) (hf : BaseProfile D.α D.T D.g) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j → ∀ k ∈ predictionIndexSet i j, ∀ l ∈ predictionIndexSet i j,
    k ≠ l → ∀ u ∈ Icc 0 (signH D.row N), ∀ U : ℝ, 0 ≤ U →
    ∀ (ν : Measure Pos) [IsFiniteMeasure ν] (c : ℝ≥0∞),
    vlasovMeasure (D.F N) s ≤ volume.prod ν → ν ≤ c • (volume : Measure Pos) →
    ∀ G ⊆ cut_chart_good D s N, MeasurableSet G →
    (∀ Z ∈ G, ∀ a b, ‖velocity (Z a) - velocity (Z b)‖ ≤ U) →
    Measurable (cut_raw D n N s i j u) →
    ∀ S : Pos → ℝ≥0∞, Measurable S →
    (∀ Z ∈ G, ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ S (cut_tree_position D n N s i j u Z)) →
    (∫⁻ Z in G, ENNReal.ofReal (|cut_raw D n N s i j u Z| * cut_twoVisitBlock D.row i j k l Z)
        ∂productLaw (D.F N) s N) ≤ 4 * (cut_visit_chart_cost * (∫⁻ y, S y) *
      ((ENNReal.ofReal (5400 * signM D.row N) * cut_forest_speed_cost D.row U c (ν univ)) ^
        2 * ν univ)) := by
  filter_upwards [cut_forest_visit_estimate D hf,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn i j hij k hk l hl hkl u hu U hU ν _ c hμ hν G hg hG hv hL S hS hdom
  refine cut_visit_pair_integral D.row hN _ _ _ _ _ hkl hL.abs (fun _ => abs_nonneg _) ?_
  intro b d
  let V := cut_visit_pair hij hk hl hkl b d
  let F := fun Z => ENNReal.ofReal |cut_raw D n N s i j u Z| *
      (ENNReal.ofReal (cut_twoVisitS D.row i j Z (k,b)) *
       ENNReal.ofReal (cut_twoVisitS D.row i j Z (l,d)))
  have hm : Measurable F := hL.abs.ennreal_ofReal.mul
    ((cut_visit_pair_meas D.row hN i j k b).ennreal_ofReal.mul
     (cut_visit_pair_meas D.row hN i j l d).ennreal_ofReal)
  have hd (Z) (hz : Z ∈ G) : F Z ≤ S (cut_tree_position D n N s i j u Z) *
      ∏ a, ENNReal.ofReal (switchS D.row N (Z (cut_visit_anchor V a)) (Z (V.leaf a))) := by
    rw [cut_visit_pair_prod]
    exact mul_le_mul' (hdom Z hz) le_rfl
  have h := H s hs n hn Bool i j V u hu U hU ν c hμ hν G hg hG hv F hm S hS hd
  simpa only [Fintype.card_bool,cut_visit_chart_cost] using h

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.Cut.ForestMixed
public import RieszChaos.ProofsB.Cut.ForestVisitChart

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Function Filter
open scoped ENNReal

/-- A retained radial test can use its own shell on each forest edge.
All velocity costs are integrated with the same joint chart. -/
theorem cut_tree_mixed_tests {N m : ℕ} {ι : Type} [Fintype ι] (T : CutForest (N := N) ι m)
    (U : ι → Option ℝ) {r : ScalesRow} (hr : IsSignScaleRow r)
    (hn : 1 ≤ N) {V : ℝ} (hv : 0 ≤ V)
    {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure Pos} [IsFiniteMeasure ν]
    (h : μ ≤ volume.prod ν) {c : ℝ≥0∞} (hν : ν ≤ c • (volume : Measure Pos))
    {L : Config N → ℝ≥0∞} (hL : Measurable L)
    {G : Set (Config N)} (hG : MeasurableSet G)
    {Y : Config N → (ι → Pos)} (hY : Measurable Y) {C : ℝ≥0∞}
    (hchart : ∀ Z v, let A := cut_forest_section T Z v
      Measure.map (Y ∘ A) (volume.restrict (A ⁻¹' G)) ≤ C • (volume : Measure (ι → Pos)))
    (S : ι → Pos → ℝ≥0∞) (hs : ∀ a, Measurable (S a))
    (B : ι → ℝ≥0∞) (hb : ∀ a, (∫⁻ y, S a y) ≤ B a)
    (hdom : ∀ z ∈ G, L z ≤ ∏ a, cut_forest_test r N V (S a) (U a)
      (velocity (z (T.parent (T.child a)))) (velocity (z (T.child a))) (Y z a)) :
    (∫⁻ Z in G, L Z ∂productMeasure μ N) ≤
      C * ∏ a, cut_forest_cost r N V c (ν univ) (B a) (U a) := by
  let q := ENNReal.ofReal (5400 * signM r N)
  let W := fun (a : ι) (u v : Pos) => match U a with
    | none => q * cut_forest_speed r N V (u-v)
    | some _ => B a
  refine cut_forest_joint T h hL hG hY hchart (fun a => cut_forest_test r N V (S a) (U a))
    ?_ hdom W ?_ ?_ (fun a => cut_forest_cost r N V c (ν univ) (B a) (U a)) ?_
  · intro a u v
    cases U a
    · exact cut_forest_switch_meas r hn V u v
    · exact hs a
  · intro a
    unfold W uncurry
    cases U a
    · exact measurable_const.mul ((cut_forest_speed_meas r N V).comp
        (measurable_fst.sub measurable_snd))
    · exact measurable_const
  · intro a u v
    unfold W
    cases U a
    · exact cut_forest_switch_integral hr hn V u v
    · exact hb a
  · intro a u
    unfold W
    cases U a
    · have hm : Measurable (fun v => cut_forest_speed r N V (u-v)) :=
        (cut_forest_speed_meas r N V).comp (measurable_const.sub measurable_id)
      change (∫⁻ v, q * cut_forest_speed r N V (u-v) ∂ν) ≤ _
      rw [lintegral_const_mul _ hm]
      exact mul_le_mul' le_rfl (cut_forest_speed_integral hr hn ν hν hv u)
    · exact (lintegral_const (B a)).le

/-- Actual simultaneous chart for edge-dependent radial tests and switched
visits on a measurable part of the one-row good law. -/
theorem cut_tree_chart_tests (D : CutTrial) (hf : BaseProfile D.α D.T D.g) (m : ℕ) :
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
  filter_upwards [cut_forest_restricted D hf m,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn ι _ T U hu V hv ν _ c hμ hν G hg hG L hL S hm hdom
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    D.prob N hN s (profileTimeInterval_subset hs)
  exact cut_tree_mixed_tests T U D.hrow hN hv hμ hν hL hG
    (cut_forest_output_meas D n N s T U)
    (fun Z v => H s hs n hn ι T Z v U hu G hg) S hm _ (fun _ => le_rfl) hdom

end RieszChaos.ProofsB

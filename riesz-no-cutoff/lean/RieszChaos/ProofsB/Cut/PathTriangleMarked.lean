module
public import RieszChaos.ProofsB.Cut.PathTriangle

public import RieszChaos.ProofsB.Cut.TriOrdinaryChart
public import RieszChaos.ProofsB.Cut.TriMarked

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

/-- The mark truncation further restricts the two actual ordinary charts,
with no change in their domination measures. -/
theorem cut_path_tri_marked_chart (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (δ : ℝ) :
    ∃ C ≥ 0,
      let ν := (volume : Measure Pos).withDensity (cut_chart_weight C)
      IsFiniteMeasure ν ∧ ν ≤ ENNReal.ofReal C • (volume : Measure Pos) ∧
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      let μ := (productLaw (D.F N) s N).restrict (cut_tri_good_marks D s N δ)
      let root := (vlasovMeasure (D.F N) s).prod (ν.prod ν)
      let vol := (volume : Measure Pos).prod volume
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N), ∀ k ∈ predictionIndexSet i j,
      let R := fun Z : Config N => (Z i,velocity (Z j),velocity (Z k))
      let Y := cut_tree_position D n N s i j u
      μ.map (fun Z => (R Z, Y Z, position (Z k))) ≤ (64 : ℝ≥0∞) • root.prod vol ∧
        ∀ t ∈ Icc 0 (signH D.row N),
          μ.map (fun Z => (R Z, Y Z, cut_tree_position D n N s i k t Z)) ≤
            (4096 : ℝ≥0∞) • root.prod vol := by
  obtain ⟨C,hC,hν,hv,hchart⟩ := cut_path_tri_ordinary_chart D hm
  refine ⟨C,hC,hν,hv,?_⟩
  filter_upwards [hchart] with N hN
  intro s hs n hn μ root vol i j hij u hu k hk R Y
  obtain ⟨h₀,h₁⟩ := hN s hs n hn i j hij u hu k hk
  have hsub : cut_tri_good_marks D s N δ ⊆ cut_chart_good D s N := fun _ h => h.1
  have hm := Measure.restrict_mono hsub (le_refl (productLaw (D.F N) s N))
  have hR : Measurable R := (measurable_pi_apply i).prodMk
    ((measurable_snd.comp (measurable_pi_apply j)).prodMk (measurable_snd.comp (measurable_pi_apply k)))
  have hY := cut_chart_Y_meas D n N s i j u
  have hPos : Measurable (fun Z : Config N => position (Z k)) :=
    measurable_fst.comp (measurable_pi_apply k)
  refine ⟨(Measure.map_mono hm (hR.prodMk (hY.prodMk hPos))).trans h₀, ?_⟩
  intro t ht
  exact (Measure.map_mono hm (hR.prodMk (hY.prodMk (cut_chart_Y_meas D n N s i k t)))).trans (h₁ t ht)

end RieszChaos.ProofsB

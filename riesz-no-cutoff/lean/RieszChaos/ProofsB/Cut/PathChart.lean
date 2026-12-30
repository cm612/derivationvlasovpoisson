module
public import RieszChaos.ProofsB.Cut.PathMixed
public import RieszChaos.ProofsB.Cut.PathStar

public import RieszChaos.ProofsB.Cut.ChartLaw
public import RieszChaos.ProofsB.Cut.ChartJointLaw
public import RieszChaos.ProofsB.Cut.TreeStarDensity

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The one- and two-prediction charts have the same retained law. The
velocity envelope bounds the sampling law, independently of the field. -/
theorem cut_path_chart_trial (D : CutTrial) (hf : SgcPath D.α D.T D.g) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ W : Pos → ℝ≥0∞, Measurable W → ∀ [SFinite (volume.withDensity W)],
    (∀ z, ENNReal.ofReal (D.F N s z) ≤ W (velocity z)) →
    let μ := (productLaw (D.F N) s N).restrict (cut_chart_good D s N)
    let ν := volume.withDensity W
    let root := (vlasovMeasure (D.F N) s).prod (ν.prod ν)
    let vol := (volume : Measure Pos).prod volume
    ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N),
    let Y := cut_tree_position D n N s i j u
    μ.map Y ≤ (ν univ * 64) • (volume : Measure Pos) ∧
    ∀ k ∈ predictionIndexSet i j,
    let R := fun Z : Config N => (Z i,velocity (Z j),velocity (Z k))
    μ.map (fun Z => (R Z,Y Z,position (Z k))) ≤ (64:ℝ≥0∞) • root.prod vol ∧
    ∀ t ∈ Icc 0 (signH D.row N),
    μ.map (fun Z => (R Z,Y Z,cut_tree_position D n N s i k t Z)) ≤
      (4096:ℝ≥0∞) • root.prod vol := by
  filter_upwards [cut_path_spatial D hf,cut_path_mixed D hf,cut_path_star D hf,
    eventually_ge_atTop (1:ℕ)] with N H1 H2 H3 hN
  intro s hs n hn W hw hν hW μ ν root vol i j hij u hu Y
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  let : IsProbabilityMeasure (oneParticleMeasure (D.F N s)) := D.prob N hN s hs'
  have hm := D.meas N hN s hs'
  have hG : MeasurableSet (cut_chart_good D s N) :=
    cut_path_good_meas D.hα hf D.hχ D.hrow D.flow hs N
  have hY : Measurable Y := cut_chart_Y_meas D n N s i j u
  refine ⟨cut_chart_law hm hw hW j hG hY (H1 s hs n hn i j hij u hu),?_⟩
  intro k hk R
  obtain ⟨hki,hkj⟩ := mem_predictionIndexSet.mp hk
  have hp : Measurable (fun Z : Config N => position (Z k)) :=
    measurable_fst.comp (measurable_pi_apply k)
  refine ⟨cut_chart_joint_law hm hw hW hij hki.symm hkj.symm hG (hY.prodMk hp)
    (H2 s hs n hn i j k hij hkj.symm u hu),?_⟩
  intro t ht
  exact cut_chart_joint_law hm hw hW hij hki.symm hkj.symm hG
    (hY.prodMk (cut_chart_Y_meas D n N s i k t))
    (H3 s hs n hn i j k hij hki.symm hkj.symm u hu t ht)

end RieszChaos.ProofsB

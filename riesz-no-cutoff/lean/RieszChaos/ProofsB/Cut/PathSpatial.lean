module
public import RieszChaos.ProofsB.Cut.ChartSpatial
public import RieszChaos.ProofsB.Cut.PathInverse
public import RieszChaos.ProofsB.Cut.PathGood

public import RieszChaos.ProofsB.Cut.ChartInverse
public import RieszChaos.ProofsB.Cut.TreePair
public import RieszChaos.ProofsB.Cut.TreeChart

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function
open S7
open scoped Topology ENNReal

theorem cut_path_spatial (D : CutTrial) (hf : SgcPath D.α D.T D.g) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N), ∀ Z : Config N, ∀ v : Pos,
    let A := fun x : Pos => update Z j (x,v)
    let F := fun x => cut_tree_position D n N s i j u (A x)
    Measure.map F (volume.restrict (A ⁻¹' cut_chart_good D s N)) ≤
      (64:ℝ≥0∞) • (volume : Measure Pos) := by
  filter_upwards [cut_path_inverse D.flow D.hα hf D.hχ D.hrow D.hd] with N H
  intro s hs n hn i j hij u hu Z v A F
  have hA : Measurable A := (measurable_update Z).comp (measurable_id.prodMk measurable_const)
  have hG : MeasurableSet (cut_chart_good D s N) :=
    cut_path_good_meas D.hα hf D.hχ D.hrow D.flow hs N
  refine cut_chart_spatial_volume ((cut_chart_Y_meas D n N s i j u).comp hA)
    (hG.preimage hA) ?_
  intro x hx y hy
  have he (k) (hk : k ∈ predictionIndexSet i j) : A x k = A y k := by
    simp only [A,update_of_ne (mem_predictionIndexSet.mp hk).2]
  have hv : velocity (A x j) = velocity (A y j) := by simp [velocity,A]
  have h := H s hs n hn i j _ _ hij hx hy he hv u hu
  have ht (p : Pos) : position (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u (A p)) =
      fiberTarget D.α D.χ D.row D.flow n s N i j u Z := fiberTarget_eq hij u Z _
  rw [dist_eq_norm,dist_eq_norm]
  unfold F cut_tree_position
  rw [ht,ht,sub_sub_sub_cancel_left,norm_sub_rev (position _) (position _)]
  simpa only [A,update_self,position] using h

end RieszChaos.ProofsB

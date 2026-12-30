module

public import RieszChaos.ProofsB.Cut.ChartInverse
public import RieszChaos.ProofsB.Cut.TreePair
public import RieszChaos.ProofsB.Cut.TreeChart

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function S7
open scoped ENNReal NNReal

theorem cut_chart_spatial_volume {F : Pos → Pos} {G : Set Pos}
    (hF : Measurable F) (hG : MeasurableSet G)
    (hl : ∀ x ∈ G, ∀ y ∈ G, dist x y ≤ 4 * dist (F x) (F y)) :
    Measure.map F (volume.restrict G) ≤ (64:ℝ≥0∞) • (volume : Measure Pos) := by
  have h := cut_chart_map_le_of_coercive (volume : Measure Pos) hG hF
    (K := 4) (by simpa using hl) (g := fun _ => 1) (M := 1) (fun _ _ => le_rfl)
  rw [show Module.finrank ℝ Pos = 3 by simp [Pos],
      ENNReal.rpow_natCast] at h
  norm_num [withDensity_const] at h
  exact h

def cut_chart_good (D : CutTrial) (s : ℝ) (N : ℕ) : Set (Config N) :=
  {Z | PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z}

theorem cut_chart_Y_meas (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N) (u : ℝ) :
    Measurable (cut_tree_position D n N s i j u) := by
  have hmap : Measurable (fun Z : Config N => (u,(s,Z))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hm (k : Fin N) :
      Measurable (fun Z => predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z) :=
    (cut_meas_predictedPath (α := D.α) D.hχ D.row D.flow.measurable n N i j k).comp hmap
  exact (measurable_fst.comp (hm i)).sub (measurable_fst.comp (hm j))

theorem cut_chart_spatial (D : CutTrial) (hf : BaseProfile D.α D.T D.g) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N), ∀ Z : Config N, ∀ v : Pos,
    let A := fun x : Pos => update Z j (x,v)
    let F := fun x => cut_tree_position D n N s i j u (A x)
    Measure.map F (volume.restrict (A ⁻¹' cut_chart_good D s N)) ≤
      (64:ℝ≥0∞) • (volume : Measure Pos) := by
  filter_upwards [cut_chart_inverse D.flow D.hα hf D.hχ D.hrow D.hd] with N H
  intro s hs n hn i j hij u hu Z v A F
  have hA : Measurable A := (measurable_update Z).comp (measurable_id.prodMk measurable_const)
  have hG : MeasurableSet (cut_chart_good D s N) :=
    cut_repeat_good_meas D.hα hf.toC2 D.hχ D.hrow D.flow hs N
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

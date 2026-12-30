module

public import RieszChaos.ProofsB.Cut.ChartSpatial
public import RieszChaos.ProofsB.SoftReverse.RvsLindSwap

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function
open scoped ENNReal

/-- Insert the retained mark first, then vary the tested spatial coordinate. -/
noncomputable def cut_chart_section {N : ℕ} (Z : Config N) (j k : Fin N)
    (v w : Pos) (p : Pos × Pos) := update (update Z k (p.1,w)) j (p.2,v)

theorem cut_chart_section_meas {N : ℕ} (Z : Config N) (j k : Fin N) (v w : Pos) :
    Measurable (cut_chart_section Z j k v w) := by
  have h : Measurable (fun p : Pos × Pos => update Z k (p.1,w)) :=
    (measurable_update Z).comp (measurable_fst.prodMk measurable_const)
  exact (rvs_measurable_update j).comp (h.prodMk (measurable_snd.prodMk measurable_const))

/-- Fixed-velocity mixed chart. Fubini retains the second mark exactly
while the first prediction depends on that mark through the background. -/
theorem cut_chart_mixed (D : CutTrial) (hf : BaseProfile D.α D.T D.g) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j k : Fin N, i ≠ j → j ≠ k →
    ∀ u ∈ Icc 0 (signH D.row N), ∀ Z : Config N, ∀ v w : Pos,
    let A := cut_chart_section Z j k v w
    let F := fun p => (cut_tree_position D n N s i j u (A p),position (A p k))
    let vol := (volume : Measure Pos).prod volume
    Measure.map F (vol.restrict (A ⁻¹' cut_chart_good D s N)) ≤ (64:ℝ≥0∞) • vol := by
  filter_upwards [cut_chart_spatial D hf] with N H
  intro s hs n hn i j k hij hjk u hu Z v w A F vol
  have hA := cut_chart_section_meas Z j k v w
  have hG : MeasurableSet (cut_chart_good D s N) :=
    cut_repeat_good_meas D.hα hf.toC2 D.hχ D.hrow D.flow hs N
  let Y := fun p => cut_tree_position D n N s i j u (A p)
  have hY : Measurable Y := (cut_chart_Y_meas D n N s i j u).comp hA
  have hpair := cut_chart_prod_le_of_fibers (volume : Measure Pos) (volume : Measure Pos)
    (volume : Measure Pos) (hG.preimage hA) hY (C := 64)
    (fun x => H s hs n hn i j hij u hu (update Z k (x,w)) v)
  have h := Measure.map_mono hpair measurable_swap
  rw [Measure.map_map measurable_swap (measurable_fst.prodMk hY),
    Measure.map_smul _ measurable_swap.aemeasurable,
    Measure.measurePreserving_swap.map_eq] at h
  have he : F = Prod.swap ∘ (fun p : Pos × Pos => (p.1,Y p)) := by
    funext p
    exact Prod.ext rfl (by simp only [F,A,cut_chart_section,update_of_ne hjk.symm,
      update_self,position,comp_apply,Prod.snd_swap])
  rw [he]
  exact h

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.Cut.TubeVelocity

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function
open scoped ENNReal

/-- Simultaneous spatial comparison followed by integration of the leaves
and finally the disjoint velocity triangles. The retained constraint may
depend on every fixed root and every satellite velocity. -/
theorem cut_tube_joint {N m : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : CutForest (N := N) ι m)
    {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure Pos} [IsFiniteMeasure ν]
    (h : μ ≤ volume.prod ν) {L : Config N → ℝ≥0∞} (hL : Measurable L)
    {G : Set (Config N)} (hG : MeasurableSet G)
    {Y : Config N → (ι → Pos)} (hY : Measurable Y) {C : ℝ≥0∞}
    (hchart : ∀ Z v, let A := cut_forest_section T Z v
      Measure.map (Y ∘ A) (volume.restrict (A ⁻¹' G)) ≤
        C • (volume : Measure (ι → Pos)))
    (e : κ × Bool ↪ ι) (J : Config N → (ι → Pos) → ℝ≥0∞)
    (w : Config N → (ι → Pos) → ι → Pos → ℝ≥0∞)
    (hw : ∀ Z v a, Measurable (w Z v a))
    (hdom : ∀ Z v x, let z := cut_forest_section T Z v x
      z ∈ G → L z ≤ J Z v * ∏ a, w Z v a (Y z a))
    (B : Config N → κ → Pos × Pos → ℝ≥0∞) (hB : ∀ Z a, Measurable (B Z a))
    (K : κ → ℝ≥0∞) (hK : ∀ Z a, (∫⁻ p, B Z a p ∂ν.prod ν) ≤ K a)
    (W : ι → Pos → Pos → ℝ≥0∞) (hW : ∀ a, Measurable (uncurry (W a)))
    (P : ι → ℝ≥0∞) (hP : ∀ a ∈ cut_tube_leaves e, ∀ u, (∫⁻ v, W a u v ∂ν) ≤ P a)
    (hmass : ∀ Z v, J Z v * (∏ a, ∫⁻ y, w Z v a y) ≤
      (∏ a, B Z a (v (e (a,false)),v (e (a,true)))) *
        ∏ b ∈ cut_tube_leaves e, W b (cut_forest_v T Z v (T.parent (T.child b))) (v b)) :
    (∫⁻ Z in G, L Z ∂productMeasure μ N) ≤
      C * ((∏ b ∈ cut_tube_leaves e, P b) * ∏ a, K a) := by
  let D := fun Z v (y : ι → Pos) => J Z v * ∏ a, w Z v a (y a)
  have hd (Z v) : Measurable (D Z v) :=
    measurable_const.mul (Finset.measurable_fun_prod _ fun a _ =>
      (hw Z v a).comp (measurable_pi_apply a))
  have hprob : IsProbabilityMeasure (productMeasure μ N) := by unfold productMeasure; infer_instance
  refine (cut_forest_law T h hL hG hY hchart D hd hdom).trans ?_
  have houter (Z) : (∫⁻ v, C * (∫⁻ y, D Z v y) ∂Measure.pi fun _ => ν) ≤
      C * ((∏ b ∈ cut_tube_leaves e, P b) * ∏ a, K a) := by
    let F := fun b (v : ι → Pos) => W b (cut_forest_v T Z v (T.parent (T.child b))) (v b)
    have hF (b) : Measurable (F b) := (hW b).comp
      ((cut_forest_v_meas T Z (T.parent (T.child b))).prodMk (measurable_pi_apply b))
    let Q := fun v : ι → Pos => (∏ a, B Z a (v (e (a,false)),v (e (a,true)))) *
      ∏ b ∈ cut_tube_leaves e, F b v
    have hQ : Measurable Q := by
      unfold Q
      apply Measurable.mul
      · exact Finset.measurable_fun_prod _ fun a _ =>
          (hB Z a).comp ((measurable_pi_apply (e (a,false))).prodMk
            (measurable_pi_apply (e (a,true))))
      · exact Finset.measurable_fun_prod _ fun b _ => hF b
    have hb (v) : C * (∫⁻ y, D Z v y) ≤ C * Q v := by
      have hm : Measurable (fun y : ι → Pos => ∏ a, w Z v a (y a)) :=
        Finset.measurable_fun_prod _ fun a _ => (hw Z v a).comp (measurable_pi_apply a)
      unfold D
      rw [lintegral_const_mul _ hm]
      exact mul_le_mul' le_rfl ((mul_le_mul' le_rfl (cut_lintegral_pi_prod (fun _ => volume)
        (w Z v) (hw Z v)).le).trans (hmass Z v))
    refine (lintegral_mono hb).trans ?_
    rw [lintegral_const_mul _ hQ]
    refine mul_le_mul' le_rfl (cut_tube_velocity ν (fun a => T.depth (T.child a))
      F hF ?_ e (B Z) (hB Z) K (hK Z) P ?_)
    · intro a b hne hba x v
      unfold F
      rw [cut_forest_v_update T Z x a b hba,update_of_ne hne.symm]
    · intro a ha x
      simp only [F,cut_forest_v_update T Z x a a le_rfl,update_self]
      exact hP a ha _
  exact (lintegral_mono houter).trans_eq (by simp)

end RieszChaos.ProofsB

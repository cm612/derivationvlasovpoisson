module

public import RieszChaos.ProofsB.Cut.ForestParent
public import RieszChaos.ProofsB.Cut.ForestVelocity
public import RieszChaos.ProofsB.Cut.ForestLaw

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Function
open scoped ENNReal

/-- Integrate the spatial chart jointly and remove leaf velocities conditionally. -/
theorem cut_forest_joint {N m : ℕ} {ι : Type} [Fintype ι] (T : CutForest (N := N) ι m)
    {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure Pos} [IsFiniteMeasure ν]
    (h : μ ≤ volume.prod ν) {L : Config N → ℝ≥0∞} (hL : Measurable L)
    {G : Set (Config N)} (hG : MeasurableSet G)
    {Y : Config N → (ι → Pos)} (hY : Measurable Y) {C : ℝ≥0∞}
    (hchart : ∀ Z v, let A := cut_forest_section T Z v
      Measure.map (Y ∘ A) (volume.restrict (A ⁻¹' G)) ≤
        C • (volume : Measure (ι → Pos)))
    (w : ι → Pos → Pos → Pos → ℝ≥0∞)
    (hm : ∀ a u v, Measurable (w a u v))
    (hdom : ∀ z ∈ G, L z ≤ ∏ a,
      w a (velocity (z (T.parent (T.child a)))) (velocity (z (T.child a))) (Y z a))
    (W : ι → Pos → Pos → ℝ≥0∞) (hw : ∀ a, Measurable (uncurry (W a)))
    (hle : ∀ a u v, (∫⁻ y, w a u v y) ≤ W a u v)
    (K : ι → ℝ≥0∞) (hK : ∀ a u, (∫⁻ v, W a u v ∂ν) ≤ K a) :
    (∫⁻ Z in G, L Z ∂productMeasure μ N) ≤ C * ∏ a, K a := by
  classical
  let A := fun Z v a => cut_forest_v T Z v (T.parent (T.child a))
  let B := fun Z (v : ι → Pos) a => w a (A Z v a) (v a)
  let D := fun Z v (y : ι → Pos) => ∏ a, B Z v a (y a)
  have hd (Z v) : Measurable (D Z v) :=
    Finset.measurable_fun_prod _ fun i _ => (hm i _ _).comp (measurable_pi_apply i)
  have hdom' (Z v x) : let z := cut_forest_section T Z v x
      z ∈ G → L z ≤ D Z v (Y z) := by
    intro z hz
    have hv (k) : velocity (z k) = cut_forest_v T Z v k :=
      cut_forest_section_velocity T Z v x 0 k
    simpa only [hv,cut_forest_v_child] using hdom z hz
  have hprob : IsProbabilityMeasure (productMeasure μ N) := by unfold productMeasure; infer_instance
  refine (cut_forest_law T h hL hG hY hchart D hd hdom').trans ?_
  have houter (Z) : (∫⁻ v, C * (∫⁻ y, D Z v y) ∂Measure.pi fun _ => ν) ≤ C * ∏ a, K a := by
    let F := fun a (v : ι → Pos) => W a (A Z v a) (v a)
    have hmF (a) : Measurable (F a) := (hw a).comp
      ((cut_forest_v_meas T Z (T.parent (T.child a))).prodMk (measurable_pi_apply a))
    have hb (v) : C * (∫⁻ y, D Z v y) ≤ C * ∏ a, F a v := by
      refine mul_le_mul' le_rfl ?_
      refine (cut_lintegral_pi_prod (fun _ => volume) (B Z v) (fun a => hm a _ _)).trans_le ?_
      exact Finset.prod_le_prod fun a _ => hle a _ _
    refine (lintegral_mono hb).trans ?_
    have hprod : Measurable (fun v => ∏ a, F a v) :=
      Finset.measurable_fun_prod _ fun a _ => hmF a
    rw [lintegral_const_mul _ hprod]
    refine mul_le_mul' le_rfl (cut_forest_velocity ν (fun a => T.depth (T.child a)) F hmF ?_ K ?_)
    · intro a b hne hba x v
      unfold F A
      rw [cut_forest_v_update T Z x a b hba,update_of_ne hne.symm]
    · intro a x
      simp only [F,A,cut_forest_v_update T Z x a a le_rfl,update_self]
      exact hK a _
  exact (lintegral_mono houter).trans_eq (by simp)

end RieszChaos.ProofsB

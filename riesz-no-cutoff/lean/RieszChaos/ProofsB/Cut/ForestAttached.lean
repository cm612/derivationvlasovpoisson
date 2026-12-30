module

public import RieszChaos.ProofsB.Cut.ForestSeed

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- Product test with a retained seed and any number of attached leaves.
Each leaf pays its velocity integral only after the joint spatial bound. -/
theorem cut_forest_attached {N m : ℕ} {κ : Type} [Fintype κ]
    (T : CutForest (N := N) (Option κ) m)
    {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure Pos} [IsFiniteMeasure ν]
    (h : μ ≤ volume.prod ν) {L : Config N → ℝ≥0∞} (hL : Measurable L)
    {G : Set (Config N)} (hG : MeasurableSet G)
    {Y : Config N → (Option κ → Pos)} (hY : Measurable Y) {C : ℝ≥0∞}
    (hchart : ∀ Z v, let A := cut_forest_section T Z v
      Measure.map (Y ∘ A) (volume.restrict (A ⁻¹' G)) ≤
        C • (volume : Measure (Option κ → Pos)))
    (w : Config N → (Option κ → Pos) → Option κ → Pos → ℝ≥0∞)
    (hm : ∀ Z v a, Measurable (w Z v a))
    (hdom : ∀ Z v x, let z := cut_forest_section T Z v x
      z ∈ G → L z ≤ ∏ a, w Z v a (Y z a))
    (B : ℝ≥0∞) (hb : ∀ Z v, (∫⁻ y, w Z v none y) ≤ B)
    (W : Config N → Pos → κ → Pos → ℝ≥0∞)
    (hw : ∀ Z a, Measurable (fun p : Pos × Pos => W Z p.1 a p.2))
    (hle : ∀ Z v a, (∫⁻ y, w Z v (some a) y) ≤ W Z (v none) a (v (some a)))
    (K : κ → ℝ≥0∞) (hK : ∀ Z v a, (∫⁻ y, W Z v a y ∂ν) ≤ K a) :
    (∫⁻ Z in G, L Z ∂productMeasure μ N) ≤ C * B * ((∏ a, K a) * ν univ) := by
  let D := fun Z v (y : Option κ → Pos) => ∏ a, w Z v a (y a)
  have hd (Z v) : Measurable (D Z v) :=
    Finset.measurable_fun_prod _ fun i _ => (hm Z v i).comp (measurable_pi_apply i)
  have hprob : IsProbabilityMeasure (productMeasure μ N) := by unfold productMeasure; infer_instance
  refine (cut_forest_law T h hL hG hY hchart D hd hdom).trans ?_
  let H := fun Z (v : Option κ → Pos) => ∏ a, W Z (v none) a (v (some a))
  have hbound (Z v) : C * (∫⁻ y, D Z v y) ≤ C * B * H Z v := by
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    refine (cut_lintegral_pi_prod (fun _ => volume) (w Z v) (hm Z v)).trans_le ?_
    rw [Fintype.prod_option]
    exact mul_le_mul' (hb Z v) (Finset.prod_le_prod fun a _ => hle Z v a)
  have houter (Z) : (∫⁻ v, C * (∫⁻ y, D Z v y) ∂Measure.pi fun _ => ν) ≤
      C * B * ((∏ a, K a) * ν univ) := by
    refine (lintegral_mono (hbound Z)).trans ?_
    have hmH : Measurable (H Z) := Finset.measurable_fun_prod _ fun a _ =>
      (hw Z a).comp (f := fun v : Option κ → Pos => (v none,v (some a))) ((measurable_pi_apply none).prodMk (measurable_pi_apply (some a)))
    rw [lintegral_const_mul _ hmH]
    exact mul_le_mul' le_rfl (cut_forest_seed_integral (W Z) (hw Z) K (hK Z))
  exact (lintegral_mono houter).trans_eq (by simp)

end RieszChaos.ProofsB

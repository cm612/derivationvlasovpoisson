module

public import RieszChaos.ProofsB.Cut.ForestLaw
public import RieszChaos.ProofsB.Cut.TreeJoint

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- Each edge may use the full velocity tuple. Its spatial integral pays a
single mass, uniformly in that tuple (e.g. after velocity truncation). -/
theorem cut_forest_moment {N m : ℕ} {ι : Type} [Fintype ι] (T : CutForest (N := N) ι m)
    {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure Pos} [IsFiniteMeasure ν]
    (h : μ ≤ volume.prod ν) {L : Config N → ℝ≥0∞} (hL : Measurable L)
    {G : Set (Config N)} (hG : MeasurableSet G)
    {Y : Config N → (ι → Pos)} (hY : Measurable Y) {C : ℝ≥0∞}
    (hchart : ∀ Z v, let A := cut_forest_section T Z v
      Measure.map (Y ∘ A) (volume.restrict (A ⁻¹' G)) ≤
        C • (volume : Measure (ι → Pos)))
    (w : Config N → (ι → Pos) → ι → Pos → ℝ≥0∞)
    (hm : ∀ Z v a, Measurable (w Z v a))
    (hdom : ∀ Z v x, let z := cut_forest_section T Z v x
      z ∈ G → L z ≤ ∏ a, w Z v a (Y z a))
    (K : ι → ℝ≥0∞) (hK : ∀ Z v a, (∫⁻ y, w Z v a y) ≤ K a) :
    (∫⁻ Z in G, L Z ∂productMeasure μ N) ≤ C * (∏ a, K a) * ν univ ^ Fintype.card ι := by
  let B := fun Z v (y : ι → Pos) => ∏ a, w Z v a (y a)
  have hb (Z v) : Measurable (B Z v) :=
    Finset.measurable_fun_prod _ fun i _ => (hm Z v i).comp (measurable_pi_apply i)
  have hprob : IsProbabilityMeasure (productMeasure μ N) := by unfold productMeasure; infer_instance
  refine (cut_forest_law T h hL hG hY hchart B hb hdom).trans ?_
  have hbound (Z v) : (∫⁻ y, B Z v y) ≤ ∏ a, K a := by
    unfold B
    refine (cut_lintegral_pi_prod (fun _ => volume) (w Z v) (hm Z v)).trans_le ?_
    exact Finset.prod_le_prod fun a _ => hK Z v a
  calc
    _ ≤ ∫⁻ _Z, ∫⁻ _v, C * (∏ a, K a)
        ∂(Measure.pi fun _ : ι => ν) ∂productMeasure μ N :=
      lintegral_mono fun Z => lintegral_mono fun v => mul_le_mul' le_rfl (hbound Z v)
    _ = _ := by simp [lintegral_const,Measure.pi_univ]

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.Cut.ForestIntegral

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- Conditional forest integration. The test may depend on all roots and
satellite velocities. The only restriction is that the spatial dependence
of the moving labels be through the simultaneous chart on the good set. -/
theorem cut_forest_law {N m : ℕ} {ι : Type} [Fintype ι] (T : CutForest (N := N) ι m)
    {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure Pos} [SigmaFinite ν]
    (h : μ ≤ volume.prod ν) {L : Config N → ℝ≥0∞} (hL : Measurable L)
    {G : Set (Config N)} (hG : MeasurableSet G)
    {Y : Config N → (ι → Pos)} (hY : Measurable Y) {C : ℝ≥0∞}
    (hchart : ∀ Z v, let A := cut_forest_section T Z v
      Measure.map (Y ∘ A) (volume.restrict (A ⁻¹' G)) ≤
        C • (volume : Measure (ι → Pos)))
    (B : Config N → (ι → Pos) → (ι → Pos) → ℝ≥0∞)
    (hm : ∀ Z v, Measurable (B Z v))
    (hdom : ∀ Z v x, let z := cut_forest_section T Z v x
      z ∈ G → L z ≤ B Z v (Y z)) :
    (∫⁻ Z in G, L Z ∂productMeasure μ N) ≤
      ∫⁻ Z, ∫⁻ v, C * ∫⁻ y, B Z v y ∂volume
        ∂(Measure.pi fun _ => ν) ∂productMeasure μ N := by
  rw [← lintegral_indicator hG]
  refine (cut_forest_integral T h (hL.indicator hG)).trans
    (lintegral_mono fun Z => lintegral_mono fun v => ?_)
  let A := cut_forest_section T Z v
  have hA : Measurable A := cut_forest_section_meas T Z v
  have he : (fun x => G.indicator L (A x)) = (A ⁻¹' G).indicator (L ∘ A) := by
    funext x
    by_cases hx : A x ∈ G
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ A ⁻¹' G from hx)]; rfl
    · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ A ⁻¹' G from hx)]
  have hb := lintegral_mono' (hchart Z v) (le_refl (B Z v))
  rw [lintegral_map (hm Z v) (hY.comp hA), lintegral_smul_measure] at hb
  change (∫⁻ x, G.indicator L (A x) ∂volume) ≤ _
  rw [he,lintegral_indicator (hG.preimage hA)]
  refine le_trans ?_ hb
  exact lintegral_mono_ae ((ae_restrict_mem (hG.preimage hA)).mono
    fun x hx => hdom Z v x hx)

end RieszChaos.ProofsB

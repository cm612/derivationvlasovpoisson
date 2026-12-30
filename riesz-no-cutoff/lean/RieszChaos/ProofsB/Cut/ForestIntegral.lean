module

public import RieszChaos.ProofsB.Cut.ForestProduct
public import RieszChaos.ProofsB.Cut.ForestResample

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

theorem cut_forest_integral {N m : ℕ} {ι : Type} [Fintype ι] (T : CutForest (N := N) ι m)
    {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure Pos} [SigmaFinite ν]
    (h : μ ≤ volume.prod ν) {L : Config N → ℝ≥0∞} (hL : Measurable L) :
    (∫⁻ Z, L Z ∂productMeasure μ N) ≤
      ∫⁻ Z, ∫⁻ v, ∫⁻ x, L (cut_forest_section T Z v x)
        ∂volume ∂(Measure.pi fun _ => ν) ∂productMeasure μ N := by
  let law := productMeasure μ N
  let U := fun p : Config N × (ι → Phase) => cut_forest_replace T p.1 p.2
  have hU : Measurable U := cut_forest_replace_meas T
  let V := fun p : (ι → Pos) × (ι → Pos) => fun a => (p.1 a,p.2 a)
  have hV : Measurable V := Measurable.of_eval fun a =>
    ((measurable_pi_apply a).comp measurable_fst).prodMk
      ((measurable_pi_apply a).comp measurable_snd)
  have he : (∫⁻ Z, L Z ∂law) = ∫⁻ Z, ∫⁻ p, L (cut_forest_replace T Z p)
      ∂(Measure.pi fun _ => μ) ∂law := by
    calc
      _ = ∫⁻ Z, L Z ∂Measure.map U (law.prod (Measure.pi fun _ => μ)) := by
        rw [cut_forest_resample T μ]
      _ = _ := by
        rw [lintegral_map hL hU]
        exact lintegral_prod (L ∘ U) (hL.comp hU).aemeasurable
  refine he.trans_le (lintegral_mono fun Z => ?_)
  let f := fun p => L (cut_forest_replace T Z p)
  have hf : Measurable f := (hL.comp hU).comp (measurable_const.prodMk measurable_id)
  refine (lintegral_mono' (cut_forest_law_le (ι := ι) h) (le_refl f)).trans ?_
  rw [lintegral_map hf hV]
  exact (lintegral_prod_symm (f ∘ V) (hf.comp hV).aemeasurable).le

end RieszChaos.ProofsB

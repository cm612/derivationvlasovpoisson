module

public import RieszChaos.ProofsB.Cut.ForestMoment

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- Integrate independent leaves conditionally on the one retained mark.
The leaf mass may be singular in its relative speed before integration. -/
theorem cut_forest_seed_integral {κ : Type} [Fintype κ] {ν : Measure Pos} [SigmaFinite ν]
    (w : Pos → κ → Pos → ℝ≥0∞) (hw : ∀ a, Measurable (fun p : Pos × Pos => w p.1 a p.2))
    (K : κ → ℝ≥0∞) (hK : ∀ v a, (∫⁻ y, w v a y ∂ν) ≤ K a) :
    (∫⁻ v : Option κ → Pos, ∏ a, w (v none) a (v (some a)) ∂Measure.pi fun _ => ν) ≤
      (∏ a, K a) * ν univ := by
  let F := fun v : Option κ → Pos => ∏ a, w (v none) a (v (some a))
  have hF : Measurable F := Finset.measurable_fun_prod _ fun a _ =>
    (hw a).comp (f := fun v : Option κ → Pos => (v none,v (some a))) ((measurable_pi_apply none).prodMk (measurable_pi_apply (some a)))
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option κ => Pos)).symm
  have he : Measure.map e ((Measure.pi fun _ : κ => ν).prod ν) =
      Measure.pi (fun _ : Option κ => ν) :=
    Measure.pi_map_piOptionEquivProd (fun _ => ν)
  change (∫⁻ v, F v ∂Measure.pi fun _ : Option κ => ν) ≤ _
  rw [← he,lintegral_map hF e.measurable]
  refine (lintegral_prod_symm (F ∘ e) (hF.comp e.measurable).aemeasurable).trans_le ?_
  rw [← lintegral_const]
  refine lintegral_mono fun v => ?_
  have hm (a : κ) : Measurable (w v a) := (hw a).comp (measurable_const.prodMk measurable_id)
  refine (cut_lintegral_pi_prod (fun _ => ν) (w v) hm).trans_le ?_
  exact Finset.prod_le_prod fun a _ => hK v a

end RieszChaos.ProofsB

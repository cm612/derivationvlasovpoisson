module
public import ChaosF.Section7.Proofs.SignedIntegrateLeaf

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

/-- Relabel independent identically distributed marks. -/
theorem signed_lintegral_pi_permute {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (e : ι ≃ ι)
    (f : (ι → α) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z,f z ∂(Measure.pi fun _ : ι => μ)) =
      ∫⁻ z,f (z ∘ e) ∂(Measure.pi fun _ : ι => μ) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι => α) e.symm
  have hE : MeasurePreserving E (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) :=
    measurePreserving_piCongrLeft (fun _ : ι => μ) e.symm
  rw [←hE.lintegral_comp hf]
  apply lintegral_congr
  intro z
  congr 1
  funext i
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : ι => α) e.symm z (e i)
  simpa [E] using h

/-- Average an ordinary last leaf whose anchor is fixed, while leaving
an arbitrary test of all other marks unchanged. -/
theorem signed_peel_last_ordinary {α : Type*} [MeasurableSpace α] {m : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ]
    (f : (Fin m → α) → ℝ≥0∞) (hf : Measurable f)
    (H : α → α → ℝ≥0∞) (hH : Measurable (Function.uncurry H)) (a : Fin m)
    (C : ℝ≥0∞) (hC : ∀ x, ∫⁻ y,H x y ∂μ ≤ C) :
    (∫⁻ z : Fin (m+1)→α, f (fun i => z i.castSucc)*H (z a.castSucc) (z (Fin.last m))
      ∂(Measure.pi fun _ : Fin (m+1) => μ)) ≤ C*(∫⁻ z,f z ∂(Measure.pi fun _ : Fin m => μ)) := by
  let g := fun z : Fin (m+1) → α => f (fun i => z i.castSucc)*H (z a.castSucc) (z (Fin.last m))
  have hf' : Measurable (fun z : Fin (m+1) → α => f (fun i => z i.castSucc)) :=
    hf.comp (measurable_pi_iff.mpr (fun (i : Fin m) => measurable_pi_apply i.castSucc))
  have hH' : Measurable (fun z : Fin (m+1) → α => H (z a.castSucc) (z (Fin.last m))) := by
    change Measurable (Function.uncurry H ∘ fun z : Fin (m+1) → α => (z a.castSucc,z (Fin.last m)))
    exact hH.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hg : Measurable g := hf'.mul hH'
  refine signed_integrate_weighted_leaf μ (Fin.last m) g hg f hf (fun z => H (z a))
    (fun z => hH.comp (measurable_const.prodMk measurable_id)) C ?_ (fun z => hC (z a))
  intro y z
  have he (i : Fin m) : Fin.insertNth (α:=fun _ : Fin (m+1) => α) (Fin.last m) y z i.castSucc=z i := by
    rw [←Fin.succAbove_last_apply,Fin.insertNth_apply_succAbove]
  simp only [g,he,Fin.insertNth_apply_same,le_refl]
 
end ChaosF.S7

module
public import ThermalChaos.Paths.Force.EfronStein

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem integral_update_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N : ℕ) (f : (Fin N→α)→ℝ) (hf : Measurable f)
    (B : ℝ) (hb : ∀ X,|f X|≤B) (i : Fin N) :
    (∫ X,∫ y,f (Function.update X i y) ∂μ ∂(Measure.pi fun _ : Fin N=>μ)) =
      ∫ X,f X ∂(Measure.pi fun _ : Fin N=>μ) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let ν := Measure.pi (fun _ : Fin n=>μ)
    let πN := Measure.pi (fun _ : Fin (n+1)=>μ)
    letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n=>μ)))
    letI : IsProbabilityMeasure πN := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin (n+1)=>μ)))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>α) i
    have hmp : MeasurePreserving e πN (μ.prod ν) := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>μ) i
    let F := fun z : α×(Fin n→α)=>f (e.symm z)
    have hFm : Measurable F := hf.comp e.symm.measurable
    have hFb (z : α×(Fin n→α)) : |F z|≤B := hb _
    let R := fun X : Fin (n+1)→α=>∫ y,f (Function.update X i y) ∂μ
    have hfm : Measurable (fun z : (Fin (n+1)→α)×α=>f (Function.update z.1 i z.2)) :=
      hf.comp (update_meas (n+1) i)
    have hRm : Measurable R := hfm.stronglyMeasurable.integral_prod_right'.measurable
    have hRb (X : Fin (n+1)→α) : |R X|≤B :=
      bounded_integral μ _ (bounded_section_meas _ hfm X) _ (fun y=>hb _)
    have hRI := (bounded_memLp_two πN R hRm _ hRb).integrable (by norm_num)
    have hRc : Integrable (fun z=>R (e.symm z)) (μ.prod ν) := (hmp.symm e).integrable_comp_of_integrable hRI
    have hFI := (bounded_memLp_two (μ.prod ν) F hFm B hFb).integrable (by norm_num)
    change (∫ X,R X ∂πN)=∫ X,f X ∂πN
    rw [←(hmp.symm e).integral_comp e.symm.measurableEmbedding R,
      ←(hmp.symm e).integral_comp e.symm.measurableEmbedding f,
      integral_prod_symm _ hRc]
    change (∫ Y,∫ x,R (e.symm (x,Y)) ∂μ ∂ν)=∫ z,F z ∂μ.prod ν
    rw [integral_prod_symm _ hFI]
    have he (x : α) (Y : Fin n→α) : R (e.symm (x,Y))=∫ y,F (y,Y) ∂μ := by
      unfold R F e
      simp_rw [succAbove_update_symm]
    simp_rw [he]
    simp [integral_const,Measure.real]

end ThermalChaos.PathsProofs

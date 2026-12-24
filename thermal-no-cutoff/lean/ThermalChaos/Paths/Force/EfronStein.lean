module
public import ThermalChaos.Paths.Force.VarianceTensor

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem replacement_sq_meas {α : Type*} [MeasurableSpace α] (N : ℕ)
    (f : (Fin N→α)→ℝ) (hf : Measurable f) (i : Fin N) :
    Measurable (fun z : (Fin N→α)×α=>(f z.1-f (Function.update z.1 i z.2))^2) :=
  ((hf.comp measurable_fst).sub (hf.comp (update_meas N i))).pow_const 2

theorem replacement_sq_bound {α : Type*} [MeasurableSpace α] (N : ℕ)
    (f : (Fin N→α)→ℝ) (B : ℝ) (hb : ∀ X,|f X|≤B) (i : Fin N) (X : Fin N→α) (y : α) :
    |(f X-f (Function.update X i y))^2|≤(2*B)^2 := by
  have h := (abs_sub (f X) (f (Function.update X i y))).trans (by linarith [hb X,hb (Function.update X i y)] : |f X|+|f (Function.update X i y)|≤2*B)
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [abs_nonneg (f X-f (Function.update X i y)),sq_abs (f X-f (Function.update X i y))]

theorem variance_update_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N : ℕ) (f : (Fin N→α)→ℝ) (hf : Measurable f)
    (B : ℝ) (hb : ∀ X,|f X|≤B) (i : Fin N) :
    (∫ X,variance (fun y=>f (Function.update X i y)) μ ∂(Measure.pi fun _ : Fin N=>μ)) =
      (1/2)*(∫ X,∫ y,(f X-f (Function.update X i y))^2 ∂μ ∂(Measure.pi fun _ : Fin N=>μ)) := by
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
    let U := fun X=>variance (fun y=>f (Function.update X i y)) μ
    let R := fun X : Fin (n+1)→α=>∫ y,(f X-f (Function.update X i y))^2 ∂μ
    have hUI := variance_update_integrable μ (n+1) f hf B hb i
    have hRm : Measurable R := (replacement_sq_meas (n+1) f hf i).stronglyMeasurable.integral_prod_right'.measurable
    have hRb (X : Fin (n+1)→α) : |R X|≤(2*B)^2 :=
      bounded_integral μ _ (bounded_section_meas _ (replacement_sq_meas (n+1) f hf i) X) _ (replacement_sq_bound (n+1) f B hb i X)
    have hRI := (bounded_memLp_two πN R hRm _ hRb).integrable (by norm_num)
    change (∫ X,U X ∂πN)= (1/2)*(∫ X,R X ∂πN)
    have hUc : Integrable (fun z=>U (e.symm z)) (μ.prod ν) := (hmp.symm e).integrable_comp_of_integrable hUI
    have hRc : Integrable (fun z=>R (e.symm z)) (μ.prod ν) := (hmp.symm e).integrable_comp_of_integrable hRI
    rw [←(hmp.symm e).integral_comp e.symm.measurableEmbedding U,
      ←(hmp.symm e).integral_comp e.symm.measurableEmbedding R,
      integral_prod_symm _ hUc,
      integral_prod_symm _ hRc]
    have hU (x : α) (Y : Fin n→α) : U (e.symm (x,Y))=variance (fun y=>F (y,Y)) μ := by
      unfold U F e
      simp_rw [succAbove_update_symm]
    have hR (x : α) (Y : Fin n→α) : R (e.symm (x,Y))=∫ y,(F (x,Y)-F (y,Y))^2 ∂μ := by
      unfold R F e
      simp_rw [succAbove_update_symm]
    simp_rw [hU,hR]
    simp [integral_const,Measure.real]
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun Y=>by simpa [div_eq_mul_inv] using variance_pair_difference μ _ (bounded_section_meas_left F hFm Y) B (fun x=>hFb (x,Y))

theorem efron_stein {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    (f : (Fin N → α) → ℝ) (hf : Measurable f) (hb : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    evariance f (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal ((1/2) * ∑ i : Fin N, ∫ x, ∫ y, (f x - f (Function.update x i y))^2 ∂μ
        ∂(Measure.pi fun _ : Fin N => μ)) := by
  obtain ⟨B,hB⟩ := hb
  let πN := Measure.pi (fun _ : Fin N=>μ)
  letI : IsProbabilityMeasure πN := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N=>μ)))
  have hM := bounded_memLp_two πN f hf (max 0 B) (fun x=>(hB x).trans (le_max_right _ _))
  rw [←ofReal_variance hM]
  apply ENNReal.ofReal_le_ofReal
  have ht := variance_tensor μ N f hf (max 0 B) (le_max_left _ _) (fun x=>(hB x).trans (le_max_right _ _))
  simp_rw [variance_update_eq μ N f hf B hB] at ht
  rwa [←Finset.mul_sum] at ht

end ThermalChaos.PathsProofs

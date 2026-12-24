module
public import ThermalChaos.Paths.Force.Radial
public import Mathlib.Probability.Moments.Variance

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set ProbabilityTheory
open scoped ENNReal

theorem row_condition {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [AddCommMonoid E] [MeasurableAdd₂ E] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) (i : Fin (n+1)) (F : α→α→E) (hF : Measurable (Function.uncurry F))
    (φ : α→E→ℝ≥0∞) (hφ : Measurable (Function.uncurry φ)) :
    ∫⁻ X,φ (X i) (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j))
        ∂Measure.pi (fun _ : Fin (n+1)=>μ) =
      ∫⁻ x,∫⁻ Y,φ x (∑ j : Fin n,F x (Y j)) ∂Measure.pi (fun _=>μ) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>α) i
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>μ) i
  let f := fun X : Fin (n+1)→α=>φ (X i) (∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j))
  have hpair (j : Fin (n+1)) : Measurable (fun X : Fin (n+1)→α=>F (X i) (X j)) := by
    have h : Measurable (fun X : Fin (n+1)→α=>(X i,X j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hF.comp h
  have hsum : Measurable (fun X : Fin (n+1)→α=>∑ j∈Finset.univ.filter (fun j=>j≠i),F (X i) (X j)) :=
    Finset.measurable_sum _ fun j _=>hpair j
  have hf : Measurable f := hφ.comp ((measurable_pi_apply i).prodMk hsum)
  have he (x : α) (Y : Fin n→α) : f (e.symm (x,Y))=φ x (∑ j : Fin n,F x (Y j)) := by
    have h0 : e.symm (x,Y) i=x := by simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hj (j : Fin n) : e.symm (x,Y) (i.succAbove j)=Y j := by simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
    unfold f
    rw [h0,Finset.sum_filter,Fin.sum_univ_succAbove _ i]
    simp only [ne_eq,not_true_eq_false,if_false,Fin.succAbove_ne,not_false_eq_true,if_true,hj]
    simp
  change ∫⁻ X,f X ∂Measure.pi (fun _ : Fin (n+1)=>μ)=_
  rw [←(hmp.symm e).lintegral_comp' hf.aemeasurable]
  have hh := lintegral_prod (fun z : α×(Fin n→α)=>f (e.symm z)) ((hf.comp e.symm.measurable).aemeasurable)
    (μ:=μ) (ν:=Measure.pi fun _ : Fin n=>μ)
  rw [hh]
  simp_rw [he]

theorem iid_scalar_second {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) (F : α→ℝ) (hF : Measurable F) (B : ℝ) (hB : ∀ x, |F x|≤B) :
    ∫ X : Fin n→α, (∑ j,F (X j))^2 ∂Measure.pi (fun _=>μ) ≤
      n*(∫ x,(F x)^2 ∂μ)+(n:ℝ)^2*(∫ x,F x ∂μ)^2 := by
  let ν := Measure.pi (fun _ : Fin n=>μ)
  let f := fun X : Fin n→α=>∑ j,F (X j)
  have hmem : MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable B (ae_of_all _ fun x=>by simpa only [Real.norm_eq_abs] using hB x)
  have hf : Measurable f := Finset.measurable_sum _ fun j _=>hF.comp (measurable_pi_apply j)
  have hfb (X : Fin n→α) : ‖f X‖≤(n:ℝ)*B := by
    unfold f
    calc
      _≤∑ j,‖F (X j)‖ := norm_sum_le _ _
      _≤∑ _j : Fin n,B := Finset.sum_le_sum fun j _=>by simpa only [Real.norm_eq_abs] using hB (X j)
      _=_ := by simp
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n=>μ)))
  have hfmem : MemLp f 2 ν := MemLp.of_bound hf.aestronglyMeasurable _ (ae_of_all _ hfb)
  have hm (j : Fin n) : MeasurePreserving (fun X : Fin n→α=>X j) ν μ := measurePreserving_eval _ j
  have hmean : ∫ X,f X ∂ν=(n:ℝ)*(∫ x,F x ∂μ) := by
    unfold f
    rw [integral_finsetSum]
    · have he (j : Fin n) : (∫ X,F (X j) ∂ν)=∫ x,F x ∂μ := by
        have hh := integral_map (μ:=ν) (φ:=fun X : Fin n→α=>X j) (f:=F)
          (hm j).measurable.aemeasurable (by rw [(hm j).map_eq];exact hF.aestronglyMeasurable)
        rw [(hm j).map_eq] at hh
        exact hh.symm
      simp_rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    · intro j hj
      exact (hm j).integrable_comp_of_integrable (hmem.integrable (by norm_num))
  have hvar : variance f ν=n*variance F μ := by
    have h := variance_sum_pi (μ:=fun _ : Fin n=>μ) (X:=fun _=>F) (fun _=>hmem)
    have he : (∑ i : Fin n,fun X : Fin n→α=>F (X i))=f := by funext X;simp [f,Finset.sum_apply]
    rw [he] at h
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  rw [variance_eq_sub hfmem,hmean] at hvar
  have hle := variance_le_expectation_sq hmem.aestronglyMeasurable
  change (∫ X,f X^2 ∂ν)-((n:ℝ)*(∫ x,F x ∂μ))^2=(n:ℝ)*variance F μ at hvar
  change variance F μ≤∫ x,F x^2 ∂μ at hle
  change ∫ X,f X^2 ∂ν≤_
  nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n : 0≤(n:ℝ))]

end ThermalChaos.PathsProofs

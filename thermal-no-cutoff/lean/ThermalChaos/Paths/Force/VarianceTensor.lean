module
public import ThermalChaos.Paths.Force.VarianceProduct

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem bounded_variance_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] (f : α×β→ℝ) (hf : Measurable f)
    (B : ℝ) (hB : ∀ z,|f z|≤B) :
    Measurable (fun x=>variance (fun y=>f (x,y)) ν) := by
  have he (x : α) : variance (fun y=>f (x,y)) ν =
      (∫ y,f (x,y)^2 ∂ν)-(∫ y,f (x,y) ∂ν)^2 := by
    rw [variance_eq_sub (bounded_memLp_two ν _ (bounded_section_meas f hf x) B (fun y=>hB (x,y)))]
    rfl
  simp_rw [he]
  exact ((hf.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable).sub
    (hf.stronglyMeasurable.integral_prod_right'.measurable.pow_const 2)

theorem bounded_variance_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α→ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x,|f x|≤B) :
    |variance f μ|≤B^2 := by
  have hmem := bounded_memLp_two μ f hf B hB
  have hI : Integrable (fun x=>f x^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  rw [abs_of_nonneg (variance_nonneg _ _)]
  calc
    _≤∫ x,f x^2 ∂μ := variance_le_expectation_sq hf.aestronglyMeasurable
    _≤∫ _x : α,B^2 ∂μ := integral_mono hI (integrable_const _) fun x=>by
      nlinarith [abs_nonneg (f x),hB x,sq_abs (f x)]
    _=_ := by simp

theorem update_meas {α : Type*} [MeasurableSpace α] (N : ℕ) (i : Fin N) :
    Measurable (fun z : (Fin N→α)×α=>Function.update z.1 i z.2) :=
  measurable_update'

theorem variance_update_meas {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N : ℕ) (f : (Fin N→α)→ℝ) (hf : Measurable f)
    (B : ℝ) (hb : ∀ X,|f X|≤B) (i : Fin N) :
    Measurable (fun X=>variance (fun y=>f (Function.update X i y)) μ) := by
  let F := fun z : (Fin N→α)×α=>f (Function.update z.1 i z.2)
  have hF : Measurable F := hf.comp (update_meas N i)
  have hFb (z : (Fin N→α)×α) : |F z|≤B := hb _
  exact bounded_variance_meas μ F hF B hFb

theorem variance_update_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N : ℕ) (f : (Fin N→α)→ℝ) (hf : Measurable f)
    (B : ℝ) (hb : ∀ X,|f X|≤B) (i : Fin N) (X : Fin N→α) :
    |variance (fun y=>f (Function.update X i y)) μ|≤B^2 :=
  bounded_variance_le μ _ (bounded_section_meas _ (hf.comp (update_meas N i)) X) B (fun y=>hb _)

theorem variance_update_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N : ℕ) (f : (Fin N→α)→ℝ) (hf : Measurable f)
    (B : ℝ) (hb : ∀ X,|f X|≤B) (i : Fin N) :
    Integrable (fun X=>variance (fun y=>f (Function.update X i y)) μ) (Measure.pi fun _ : Fin N=>μ) :=
  (bounded_memLp_two _ _ (variance_update_meas μ N f hf B hb i) _ (variance_update_bdd μ N f hf B hb i)).integrable (by norm_num)

theorem succAbove_update_symm {α : Type*} [MeasurableSpace α] (n : ℕ)
    (i : Fin (n+1)) (x y : α) (X : Fin n→α) :
    Function.update ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>α) i).symm (x,X)) i y =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>α) i).symm (y,X) := by
  funext j
  by_cases hj : j=i
  · subst j; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    simp [Function.update_of_ne (Fin.succAbove_ne i l),MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem succAbove_update_other {α : Type*} [MeasurableSpace α] (n : ℕ)
    (i : Fin (n+1)) (j : Fin n) (x y : α) (X : Fin n→α) :
    Function.update ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>α) i).symm (x,X)) (i.succAbove j) y =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>α) i).symm (x,Function.update X j y) := by
  funext k
  by_cases hk : k=i
  · subst k
    rw [Function.update_of_ne (Fin.succAbove_ne i j).symm]
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
    by_cases hl : l=j
    · subst l
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    · rw [Function.update_of_ne (fun h=>hl (Fin.succAbove_right_injective h))]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Function.update_of_ne hl]

theorem variance_tensor {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N : ℕ) (f : (Fin N→α)→ℝ) (hf : Measurable f)
    (B : ℝ) (hB : 0≤B) (hb : ∀ X,|f X|≤B) :
    variance f (Measure.pi fun _ : Fin N=>μ) ≤
      ∑ i : Fin N, ∫ X,variance (fun y=>f (Function.update X i y)) μ ∂(Measure.pi fun _ : Fin N=>μ) := by
  induction N with
  | zero =>
    have hconst : f=fun _=>f (fun i=>Fin.elim0 i) := by
      funext X
      congr
      funext i
      exact Fin.elim0 i
    rw [hconst,variance_eq_integral measurable_const.aemeasurable]
    simp
  | succ n ih =>
    let ν := Measure.pi (fun _ : Fin n=>μ)
    let πN := Measure.pi (fun _ : Fin (n+1)=>μ)
    letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n=>μ)))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>α) 0
    have hmp : MeasurePreserving e πN (μ.prod ν) := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>μ) 0
    let F := fun z : α×(Fin n→α)=> f (e.symm z)
    have hF : Measurable F := hf.comp e.symm.measurable
    have hFb (z : α×(Fin n→α)) : |F z|≤B := hb _
    have hv : variance F (μ.prod ν)=variance f πN := (hmp.symm e).variance_fun_comp hf.aemeasurable
    let V := fun X : Fin (n+1)→α=>fun i : Fin (n+1)=>variance (fun y=>f (Function.update X i y)) μ
    have hVI (i : Fin (n+1)) : Integrable (fun X=>V X i) πN := variance_update_integrable μ _ f hf B hb i
    have hmap (i : Fin (n+1)) : ∫ X,V X i ∂πN=∫ z,V (e.symm z) i ∂μ.prod ν :=
      ((hmp.symm e).integral_comp e.symm.measurableEmbedding (fun X=>V X i)).symm
    have hComp (i : Fin (n+1)) : Integrable (fun z=>V (e.symm z) i) (μ.prod ν) :=
      (hmp.symm e).integrable_comp_of_integrable (hVI i)
    have hzero : (∫ X,V X 0 ∂πN) = ∫ Y,variance (fun x=>F (x,Y)) μ ∂ν := by
      rw [hmap,integral_prod_symm _ (hComp 0)]
      have he (x : α) (Y : Fin n→α) : V (e.symm (x,Y)) 0=variance (fun y=>F (y,Y)) μ := by
        unfold V F e
        simp_rw [succAbove_update_symm]
      simp_rw [he]
      simp
    let U := fun x : α=>fun Y : Fin n→α=>F (x,Y)
    have hUm (x : α) : Measurable (U x) := bounded_section_meas F hF x
    have hUb (x : α) (Y : Fin n→α) : |U x Y|≤B := hFb _
    have hpt (x : α) : variance (U x) ν ≤∑ j : Fin n,∫ Y,variance (fun y=>U x (Function.update Y j y)) μ ∂ν :=
      ih (U x) (hUm x) (hUb x)
    have hvarI : Integrable (fun x=>variance (U x) ν) μ :=
      (bounded_memLp_two μ _ (bounded_variance_meas ν F hF B hFb) _ (fun x=>bounded_variance_le ν _ (hUm x) B (hUb x))).integrable (by norm_num)
    have he (j : Fin n) (x : α) (Y : Fin n→α) : V (e.symm (x,Y)) j.succ=variance (fun y=>U x (Function.update Y j y)) μ := by
      unfold V U F e
      have hh (y : α) := succAbove_update_other n 0 j x y Y
      simp only [Fin.zero_succAbove] at hh
      simp_rw [hh]
    have hJ (j : Fin n) : Integrable (fun x=>∫ Y,variance (fun y=>U x (Function.update Y j y)) μ ∂ν) μ := by
      have h := (hComp j.succ).integral_prod_left
      simpa only [he] using h
    have hsumI : Integrable (fun x=>∑ j : Fin n,∫ Y,variance (fun y=>U x (Function.update Y j y)) μ ∂ν) μ :=
      integrable_finsetSum _ fun j _=>hJ j
    have hstep : (∫ x,variance (U x) ν ∂μ)≤∑ j : Fin n,∫ X,V X j.succ ∂πN := by
      calc
        _≤∫ x,∑ j : Fin n,∫ Y,variance (fun y=>U x (Function.update Y j y)) μ ∂ν ∂μ := integral_mono hvarI hsumI hpt
        _=∑ j : Fin n,∫ X,V X j.succ ∂πN := by
          rw [integral_finsetSum _ (fun j _=>hJ j)]
          apply Finset.sum_congr rfl
          intro j hj
          rw [hmap,integral_prod _ (hComp j.succ)]
          simp_rw [he]
    rw [←hv]
    apply (variance_prod_le μ ν F hF B hB hFb).trans
    rw [Fin.sum_univ_succ,hzero]
    exact (add_le_add hstep le_rfl).trans_eq (add_comm _ _)

end ThermalChaos.PathsProofs

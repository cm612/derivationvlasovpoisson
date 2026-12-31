module
public import RieszChaos.ProofsB.Cut.NineOuter
@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

set_option maxHeartbeats 700000 in
theorem cut_sym_p_rows {μ : Measure Phase} [IsProbabilityMeasure μ]
    (p : Phase → Phase → ℝ)
    (hd : ∀ x : Pos,∀ j : Phase,Differentiable ℝ (fun v : Pos=>p (x,v) j))
    (hm : Measurable (Function.uncurry p)) (hgm : Measurable (Function.uncurry (midPrimitiveG p)))
    {B : ℝ} (hB : 0 ≤ B) (HB : ∀ i j, |p i j| ≤ B ∧ ‖midPrimitiveG p i j‖ ≤ B)
    (hc : IsSeparatelyCentred μ p) :
    cut_nine_primitive μ p B B := by
  refine ⟨hd,hm,hgm,⟨B,hB,fun i j=>(HB i j).1,fun i j=>(HB i j).2⟩,?_,?_,?_⟩
  · intro i a
    let F (v : Pos) (z : Phase) := p (i.1,v) z
    let G (v : Pos) (z : Phase) := fderiv ℝ (fun w => F w z) v
    have hFm (v : Pos) : Measurable (F v) := hm.comp (measurable_const.prodMk measurable_id)
    have hGm (v : Pos) : Measurable (G v) := by
      change Measurable (fun z : Phase => midPrimitiveG p (i.1,v) z)
      exact hgm.comp (measurable_prodMk_left (x := (i.1,v)))
    have hFb (v : Pos) (z : Phase) : ‖F v z‖ ≤ B := by
      simpa only [F,Real.norm_eq_abs] using (HB (i.1,v) z).1
    have hGb (v : Pos) (z : Phase) : ‖G v z‖ ≤ B := (HB (i.1,v) z).2
    have hInt : Integrable (G i.2) μ :=
      (integrable_const B).mono' (hGm i.2).aestronglyMeasurable (ae_of_all _ (hGb i.2))
    have hdM : HasFDerivAt (fun v => ∫ z,F v z ∂μ) (∫ z,G i.2 z ∂μ) i.2 := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := G)
        (s := univ) (bound := fun _ => B) (μ := μ) univ_mem
        (Filter.Eventually.of_forall fun v => (hFm v).aestronglyMeasurable) ?_
        (hGm i.2).aestronglyMeasurable (ae_of_all _ fun z v _ => hGb v z)
        (integrable_const _) (ae_of_all _ fun z v _ => (hd i.1 z v).hasFDerivAt)
      exact (integrable_const B).mono' (hFm i.2).aestronglyMeasurable (ae_of_all _ (hFb i.2))
    have he : (fun v => ∫ z,F v z ∂μ) = fun _ => 0 := funext fun v => hc.1 (i.1,v)
    rw [he] at hdM
    have hf : (∫ z,G i.2 z ∂μ) = 0 := by
      rw [← hdM.fderiv]
      exact (hasFDerivAt_const (0:ℝ) i.2).fderiv
    change (∫ z,G i.2 z a ∂μ)=0
    rw [← ContinuousLinearMap.integral_apply hInt, hf]
    rfl
  · intro i
    have hbound (j : Phase) : p i j^2 ≤ B^2 := by
      rw [← sq_abs (p i j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (HB i j).1 2
    simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun j => sq_nonneg (p i j))
      (integrable_const _) (ae_of_all _ hbound)
  · intro i
    have hbound (j : Phase) : ‖midPrimitiveG p i j‖^2 ≤ B^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (HB i j).2 2
    simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun j => sq_nonneg ‖midPrimitiveG p i j‖)
      (integrable_const _) (ae_of_all _ hbound)

end RieszChaos.ProofsB

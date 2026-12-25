module

public import ChaosF.Section6.Proofs.ProbeCondition

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- A one-edge conditional law is a product with Dirac factors at
all fixed coordinates. -/
theorem signed_restore_update_law {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] (ω : ι → X) (e : ι) (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (Function.update ω e) μ
      (Measure.pi fun d => if d=e then μ else Measure.dirac (ω d)) := by
  classical
  have hm : Measurable (Function.update ω e) := by
    apply measurable_pi_iff.mpr
    intro d
    by_cases hd : d=e
    · subst d
      simpa only [Function.update_self] using (show Measurable (fun x : X => x) from measurable_id)
    · simpa only [Function.update_of_ne hd] using
        (measurable_const : Measurable (fun _ : X => ω d))
  refine ⟨hm,(Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  by_cases h : ∀ d, d≠e → ω d ∈ S d
  · have hpre : (Function.update ω e) ⁻¹' Set.univ.pi S = S e := by
      ext x
      simp only [mem_preimage,mem_univ_pi]
      constructor
      · intro hx
        exact (Function.update_self e x ω) ▸ hx e
      · intro hx d
        by_cases hd : d=e
        · subst d
          simpa only [Function.update_self] using hx
        · simpa only [Function.update_of_ne hd] using h d hd
    rw [hpre,←Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
    have hprod : (∏ d ∈ Finset.univ.erase e, (if d=e then μ else Measure.dirac (ω d)) (S d)) = 1 := by
      apply Finset.prod_eq_one
      intro d hd
      have hde := Finset.ne_of_mem_erase hd
      simp [hde,Measure.dirac_apply' _ (hS d),h d hde]
    rw [hprod,if_pos rfl,one_mul]
  · push Not at h
    obtain ⟨d,hde,hd⟩ := h
    have hpre : (Function.update ω e) ⁻¹' Set.univ.pi S = ∅ := by
      ext x
      simp only [mem_preimage,mem_univ_pi,notMem_empty,iff_false]
      intro hx
      exact hd (by simpa only [Function.update_of_ne hde] using hx d)
    rw [hpre,measure_empty]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ d) (by simp [hde,Measure.dirac_apply' _ (hS d),hd])

end ChaosF.S7

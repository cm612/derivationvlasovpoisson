module
public import ChaosF.Section7.Proofs.CurShiftJointProduct

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Transport a bounded nonnegative row kernel through a marginal.
The row mean is preserved and multiplication by a scalar is exact. -/
theorem cur_shift_transport_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    (p : α→β) (hp : Measurable p) (hmap : μ.map p=ν)
    (g : β→β→ℝ) (hg : Measurable (Function.uncurry g))
    (B M C : ℝ) (hM : 0≤M) (hC : 0≤C)
    (hB : ∀ x y,0≤g x y ∧ g x y≤B) (hmean : ∀ x,∫ y,g x y ∂ν≤M) :
    let K := fun x y=>C*g (p x) (p y)
    Measurable (Function.uncurry K) ∧ (∀ x y,0≤K x y) ∧ 0≤C*M ∧
      ∀ x,∫⁻ y,ENNReal.ofReal (K x y) ∂μ≤ENNReal.ofReal (C*M) := by
  intro K
  have hpair : Measurable (fun z : α×α=>(p z.1,p z.2)) := (hp.comp measurable_fst).prodMk (hp.comp measurable_snd)
  refine ⟨?_,fun x y=>mul_nonneg hC (hB _ _).1,mul_nonneg hC hM,?_⟩
  · change Measurable (fun z : α×α=>C*(Function.uncurry g ∘ (fun z : α×α=>(p z.1,p z.2))) z)
    exact measurable_const.mul (hg.comp hpair)
  intro x
  have hpair' : Measurable (fun y : β=>(p x,y)) := measurable_const.prodMk measurable_id
  have hgm : Measurable (fun y=>g (p x) y) := hg.comp hpair'
  have hgb : Integrable (fun y=>g (p x) y) ν := Integrable.of_bound hgm.aestronglyMeasurable B
    (ae_of_all _ fun y=>by rw [Real.norm_of_nonneg (hB _ _).1]; exact (hB _ _).2)
  let f := fun y=>ENNReal.ofReal (g (p x) y)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp hgm
  have H := lintegral_map hf hp (μ:=μ)
  rw [hmap] at H
  change lintegral ν f = lintegral μ (f ∘ p) at H
  change (∫⁻ y,ENNReal.ofReal (C*g (p x) (p y)) ∂μ)≤_
  simp_rw [ENNReal.ofReal_mul hC]
  change (∫⁻ y,ENNReal.ofReal C*(f ∘ p) y ∂μ)≤_
  rw [lintegral_const_mul _ (hf.comp hp)]
  change ENNReal.ofReal C*lintegral μ (f ∘ p)≤_
  rw [←H]
  change ENNReal.ofReal C*(∫⁻ y,ENNReal.ofReal (g (p x) y) ∂ν)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal hgb (ae_of_all _ fun y=>(hB _ _).1)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hmean _)) _

/-- A local bad-edge indicator is controlled by its probability under
the exact physical marginal. -/
theorem cur_shift_transport_indicator {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (p : α→β) (hp : Measurable p) (hmap : μ.map p=ν)
    (g : β→β→Prop) (hg : MeasurableSet {p : β×β | g p.1 p.2}) (C M : ℝ) (hC : 0≤C) (hM : 0≤M)
    (hmean : ∀ x,ν {y | g x y}≤ENNReal.ofReal M) :
    let K := fun x y=>if g (p x) (p y) then C else 0
    Measurable (Function.uncurry K) ∧ (∀ x y,0≤K x y) ∧ 0≤C*M ∧
      ∀ x,∫⁻ y,ENNReal.ofReal (K x y) ∂μ≤ENNReal.ofReal (C*M) := by
  classical
  intro K
  have hpair : Measurable (fun z : α×α=>(p z.1,p z.2)) := (hp.comp measurable_fst).prodMk (hp.comp measurable_snd)
  refine ⟨?_,fun x y=>by unfold K; split_ifs <;> first | exact hC | exact le_rfl,mul_nonneg hC hM,?_⟩
  · change Measurable (fun z : α×α=>if z∈(fun z : α×α=>(p z.1,p z.2)) ⁻¹' {p : β×β | g p.1 p.2} then C else 0)
    exact Measurable.ite (hg.preimage hpair) measurable_const measurable_const
  intro x
  let E := {y : β | g (p x) y}
  have hpair' : Measurable (fun y : β=>(p x,y)) := measurable_const.prodMk measurable_id
  have hE : MeasurableSet E := hg.preimage hpair'
  let f := E.indicator (fun _=>ENNReal.ofReal C)
  have hf : Measurable f := measurable_const.indicator hE
  have H := lintegral_map hf hp (μ:=μ)
  rw [hmap] at H
  change lintegral ν f = lintegral μ (f ∘ p) at H
  have he : (fun y=>ENNReal.ofReal (K x y))=f ∘ p := by
    funext y
    by_cases hy : g (p x) (p y)
    · simp [K,f,E,hy]
    · simp [K,f,E,hy]
  rw [he,←H]
  unfold f
  rw [lintegral_indicator hE,lintegral_const,Measure.restrict_apply_univ,ENNReal.ofReal_mul hC]
  exact mul_le_mul_right (hmean _) _
end ChaosF.Proofs

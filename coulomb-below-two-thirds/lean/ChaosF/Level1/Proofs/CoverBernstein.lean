module
public import CoulombCutoff.Infra.Probability.Bernstein
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory ProbabilityTheory Set CoulombCutoff
open scoped ENNReal

/-- One-sided Bernstein for a finite (not necessarily Fin-indexed) iid family. -/
theorem cover_iid_tail {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α→ℝ) (hf : Measurable f)
    (b v t : ℝ) (hb : 0<b) (hv : 0≤v) (ht : 0<t)
    (hcent : ∫ z,f z ∂μ=0) (hcap : ∀ z,|f z|≤b)
    (hvar : (Fintype.card ι:ℝ)*∫ z,(f z)^2 ∂μ≤v) :
    (Measure.pi fun _ : ι=>μ)
      {ω|Real.sqrt (2*v*t)+2/3*b*t≤∑ i,f (ω i)}≤ENNReal.ofReal (Real.exp (-t)) := by
  classical
  let P := Measure.pi (fun _ : ι=>μ)
  let e := (Fintype.equivFin ι).symm
  let X (i : Fin (Fintype.card ι)) (ω : ι→α) := f (ω (e i))
  have hXm (i) : Measurable (X i) := hf.comp (measurable_pi_apply (e i))
  have hi : iIndepFun (fun i (ω : ι→α)=>f (ω i)) P :=
    iIndepFun_pi (μ:=fun _ : ι=>μ) (fun _=>hf.aemeasurable)
  have hind : iIndepFun X P := hi.precomp e.injective
  have hInt (i : ι) (g : α→ℝ) (hg : Measurable g) : ∫ ω,g (ω i) ∂P=∫ z,g z ∂μ := by
    have hm := measurePreserving_eval (fun _ : ι=>μ) i
    have he := integral_map (μ:=P) (φ:=Function.eval i) hm.measurable.aemeasurable (f:=g)
      (by rw [show P.map (Function.eval i)=μ from hm.map_eq];exact hg.aestronglyMeasurable)
    rw [show P.map (Function.eval i)=μ from hm.map_eq] at he
    exact he.symm
  have hXc (i) : ∫ ω,X i ω ∂P=0 := (hInt (e i) f hf).trans hcent
  have hXb (i) : ∀ᵐ ω ∂P,|X i ω|≤b := Filter.Eventually.of_forall fun ω=>hcap _
  have hXv : ∑ i,∫ ω,(X i ω)^2 ∂P≤v := by
    calc _=∑ _i : Fin (Fintype.card ι),∫ z,(f z)^2 ∂μ :=
          Finset.sum_congr rfl fun i _=>hInt (e i) _ (hf.pow_const 2)
      _=_ := by simp
      _≤_ := hvar
  have htail := bernstein_one_sided P X b v hb hv hXm hind hXc hXb hXv t ht
  have he (ω : ι→α) : ∑ i,X i ω=∑ i,f (ω i) := by
    simp only [X]
    exact Fintype.sum_equiv e _ _ fun _=>rfl
  simpa only [P,he] using htail

/-- Conditional Fubini tail: freeze all coordinates outside J. The scalar
summand may depend on the frozen marks; its cap, mean and total variance bound
must hold for every frozen fibre. -/
theorem cover_conditional_tail {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ} (J : Finset (Fin N))
    (f : (Fin N→α)→α→ℝ) (hf : Measurable (Function.uncurry f))
    (hdep : ∀ Z Z' : Fin N→α,(∀ i,i∉J→Z i=Z' i)→f Z=f Z')
    (b v t : ℝ) (hb : 0<b) (hv : 0≤v) (ht : 0<t)
    (hc : ∀ Z,∫ z,f Z z ∂μ=0) (hcap : ∀ Z z,|f Z z|≤b)
    (hvar : ∀ Z,(J.card:ℝ)*∫ z,(f Z z)^2 ∂μ≤v) :
    (Measure.pi fun _ : Fin N=>μ)
      {Z|Real.sqrt (2*v*t)+2/3*b*t≤∑ j∈J,f Z (Z j)}≤ENNReal.ofReal (Real.exp (-t)) := by
  classical
  obtain ⟨a⟩ : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have he : μ univ=1 := measure_univ
    rw [Set.univ_eq_empty_iff.2 h,measure_empty] at he
    exact zero_ne_one he
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>α) (fun j=>j∈J)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N=>μ) (fun j=>j∈J)
  have hmps : MeasurePreserving e.symm
      ((Measure.pi fun _ : {j // j∈J}=>μ).prod (Measure.pi fun _ : {j // ¬j∈J}=>μ))
      (Measure.pi fun _ : Fin N=>μ) := by convert hmp.symm e
  let R := Real.sqrt (2*v*t)+2/3*b*t
  let A : Set (Fin N→α) := {Z| R≤∑ j∈J,f Z (Z j)}
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (Finset.measurable_sum _ fun j _=>hf.comp (measurable_id.prodMk (measurable_pi_apply j)))
  let C := e.symm ⁻¹' A
  have hC : MeasurableSet C := e.symm.measurable hA
  have he : (Measure.pi fun _ : Fin N=>μ) A=
      ((Measure.pi fun _ : {j // j∈J}=>μ).prod (Measure.pi fun _ : {j // ¬j∈J}=>μ)) C :=
    (hmps.measure_preimage hA.nullMeasurableSet).symm
  change (Measure.pi fun _ : Fin N=>μ) A≤_
  rw [he,Measure.prod_apply_symm hC]
  calc _≤∫⁻ _y : {j // ¬j∈J}→α,ENNReal.ofReal (Real.exp (-t)) ∂(Measure.pi fun _ : {j // ¬j∈J}=>μ) := by
        apply lintegral_mono
        intro y
        let Z0 := e.symm ((fun _=>a),y)
        have hZ (x : {j // j∈J}→α) : f (e.symm (x,y))=f Z0 := by
          apply hdep
          intro i hi
          simp [Z0,e,MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,hi]
        have hs : (fun x : {j // j∈J}→α=>(x,y)) ⁻¹' C⊆
            {x | R≤∑ j : {j // j∈J},f Z0 (x j)} := by
          intro x hx
          change R≤∑ j∈J,f (e.symm (x,y)) (e.symm (x,y) j) at hx
          rw [hZ x,←Finset.sum_coe_sort J] at hx
          have hin (j : {j // j∈J}) : e.symm (x,y) j=x j := by
            simp [e,MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,j.2]
          simp_rw [hin] at hx
          exact hx
        refine (measure_mono hs).trans ?_
        apply cover_iid_tail μ (f Z0) (hf.comp (measurable_const.prodMk measurable_id))
          b v t hb hv ht (hc Z0) (hcap Z0)
        simpa using hvar Z0
    _=_ := by simp

end ChaosF.Proofs

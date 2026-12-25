module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal

/-- Conditional integration over one set of coordinates, retaining
an arbitrary nonnegative factor which depends only on the frozen
coordinates. This is the weighted version of the offset probe.
No independence hypothesis is imposed on the event being probed. -/
theorem cur_conditional_moment {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι→Measure α) [∀ i,IsProbabilityMeasure (μ i)]
    (p : ι→Prop) [DecidablePred p]
    (A K : (ι→α)→ℝ≥0∞) (hA : Measurable A) (hK : Measurable K)
    (hKdep : ∀ x y : ι→α,(∀ i,¬p i→x i=y i)→K x=K y)
    (B : ℝ≥0∞)
    (hprob : ∀ u : {i // ¬p i}→α,
      ∫⁻ v : {i // p i}→α,A ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι=>α) p).symm (v,u))
        ∂(Measure.pi fun i : {i // p i}=>μ i)≤B) :
    ∫⁻ x,A x*K x ∂(Measure.pi μ)≤B*(∫⁻ x,K x ∂(Measure.pi μ)) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι=>α) p
  let ν := Measure.pi fun i : {i // p i}=>μ i
  let τ := Measure.pi fun i : {i // ¬p i}=>μ i
  have he : MeasurePreserving e.symm (ν.prod τ) (Measure.pi μ) :=
    (measurePreserving_piEquivPiSubtypeProd (α:=fun _ : ι=>α) μ p).symm e
  have hKc (v v' : {i // p i}→α) (u : {i // ¬p i}→α) :
      K (e.symm (v,u))=K (e.symm (v',u)) := by
    apply hKdep
    intro i hi
    simp [e,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,hi]
  have hf (u : {i // ¬p i}→α) :
      (∫⁻ v,A (e.symm (v,u))*K (e.symm (v,u)) ∂ν)≤ B*(∫⁻ v,K (e.symm (v,u)) ∂ν) := by
    -- A nonempty coordinate space is not required: when ν is a
    -- probability measure its whole underlying type is nonempty.
    have hne : Nonempty ({i // p i}→α) := MeasureTheory.nonempty_of_isProbabilityMeasure ν
    let v₀ := Classical.choice hne
    have hAm : Measurable (fun v : {i // p i}→α=>A (e.symm (v,u))) :=
      hA.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
    have hg (v : {i // p i}→α) : K (e.symm (v,u))=K (e.symm (v₀,u)) := hKc v v₀ u
    simp_rw [hg]
    rw [lintegral_mul_const _ hAm,lintegral_const,measure_univ,mul_one]
    exact mul_le_mul_left (hprob u) _
  calc
    _ = ∫⁻ q,(A*K) (e.symm q) ∂(ν.prod τ) := (he.lintegral_comp (hA.mul hK)).symm
    _ = ∫⁻ u,∫⁻ v,A (e.symm (v,u))*K (e.symm (v,u)) ∂ν ∂τ :=
      lintegral_prod_symm' _ ((hA.mul hK).comp e.symm.measurable)
    _ ≤ ∫⁻ u,B*(∫⁻ v,K (e.symm (v,u)) ∂ν) ∂τ := lintegral_mono hf
    _ = B*(∫⁻ x,K x ∂(Measure.pi μ)) := by
      have hKm : Measurable (fun u : {i // ¬p i}→α=>∫⁻ v,K (e.symm (v,u)) ∂ν) :=
        (hK.comp e.symm.measurable).lintegral_prod_left'
      rw [lintegral_const_mul _ hKm]
      have H := lintegral_prod_symm' _ (hK.comp e.symm.measurable) (μ:=ν) (ν:=τ)
      change (∫⁻ q,K (e.symm q) ∂ν.prod τ)=∫⁻ u,∫⁻ v,K (e.symm (v,u)) ∂ν ∂τ at H
      rw [←H]
      exact congrArg (B*·) (he.lintegral_comp hK)

end ChaosF.Proofs

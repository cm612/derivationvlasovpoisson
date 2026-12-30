module

public import RieszChaos.ProofsB.Mid.MidProjectionOrthogonal

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Remove an arbitrary unused mark from a bounded measurable kernel.
The exact squared norm is preserved, as is centering in every other mark. -/
theorem mid_remove_mark {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {n : ℕ} (a : Fin (n+1)) (V : (Fin (n+1)→X)→ℝ) (hV : Measurable V)
    (hc : ∀ z x, V (Function.update z a x)=V z)
    (x₀ : X) :
    ∃ W : (Fin n→X)→ℝ, Measurable W ∧
      (∀ z,V z=W (fun b=>z (a.succAbove b))) ∧
      (∫ z,V z^2 ∂(Measure.pi fun _ : Fin (n+1)=>μ))=
        (∫ z,W z^2 ∂(Measure.pi fun _ : Fin n=>μ)) ∧
      (∀ b : Fin n, (∀ z,midP μ (a.succAbove b) V z=0) →
        ∀ z,midP μ b W z=0) := by
  let W : (Fin n→X)→ℝ := fun z=>V ((beSplit a).symm (x₀,z))
  have hWm : Measurable W := hV.comp ((beSplit a).symm.measurable.comp (measurable_const.prodMk measurable_id))
  have he (z : Fin (n+1)→X) : V z=W (fun b=>z (a.succAbove b)) := by
    have hupd : (beSplit a).symm (x₀,fun b=>z (a.succAbove b))=Function.update z a x₀ := by
      funext j
      refine Fin.succAboveCases a ?_ (fun k=>?_) j
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    unfold W
    rw [hupd,hc]
  refine ⟨W,hWm,he,?_,?_⟩
  · simp_rw [he]
    exact be_integral_tuple (Fin.succAbove_right_injective (p := a)) (fun z=>W z^2) (hWm.pow_const 2)
  · intro b hb z
    unfold midP W
    have hupd (x : X) : (beSplit a).symm (x₀,Function.update z b x)=
          Function.update ((beSplit a).symm (x₀,z)) (a.succAbove b) x := by
      funext j
      refine Fin.succAboveCases a ?_ (fun k=>?_) j
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      · by_cases hk : k=b
        · subst k
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
        · have hkb : a.succAbove k≠a.succAbove b := fun h=>hk ((Fin.succAbove_right_injective (p := a)) h)
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Function.update_of_ne hk,Function.update_of_ne hkb]
    simp_rw [hupd]
    exact hb _
end RieszChaos.ProofsB

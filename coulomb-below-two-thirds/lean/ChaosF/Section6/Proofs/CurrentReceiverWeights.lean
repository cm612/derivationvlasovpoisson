module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- Enumerate an adaptive directed list into the fixed receiver family
expected by the weighted impulse estimate. Repeated receivers keep
their multiplicity, which is exactly the ball count. -/
theorem current_receiver_weights {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (B : ℝ) (Q : ι→Prop) :
    let e := A.equivFin.symm
    (∑ _r : Fin A.card,B)=(A.card:ℝ)*B ∧
    (∑ r∈Finset.univ.filter (fun r : Fin A.card=>Q (e r).val),B)=
      ((A.filter Q).card:ℝ)*B := by
  intro e
  refine ⟨by simp [nsmul_eq_mul],?_⟩
  have hcard : (Finset.univ.filter (fun r : Fin A.card=>Q (e r).val)).card=(A.filter Q).card := by
    apply Finset.card_bij (fun r _=>(e r).val)
    · intro r hr
      exact mem_filter.mpr ⟨(e r).property,(mem_filter.mp hr).2⟩
    · intro r _ r' _ h
      exact e.injective (Subtype.ext h)
    · intro a ha
      obtain ⟨ha,hQ⟩ := mem_filter.mp ha
      refine ⟨e.symm ⟨a,ha⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simpa using hQ
      · simp
  rw [sum_const,nsmul_eq_mul,hcard]

/-- Reindex a sum over the same ordered edge list. -/
theorem current_receiver_reindex {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (f : ι→ℝ) :
    ∑ r : Fin A.card,f ((A.equivFin.symm r).val)=∑ a∈A,f a := by
  apply Finset.sum_nbij (fun r : Fin A.card=>(A.equivFin.symm r).val)
  · intro r _
    exact (A.equivFin.symm r).property
  · intro r _ s _ h
    exact A.equivFin.symm.injective (Subtype.ext h)
  · intro a ha
    exact ⟨A.equivFin ⟨a,ha⟩,mem_univ _,by simp⟩
  · simp

end ChaosF.Proofs

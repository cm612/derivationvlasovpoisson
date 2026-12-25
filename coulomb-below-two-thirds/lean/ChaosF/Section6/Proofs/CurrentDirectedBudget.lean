module
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- The two directed displacement prices of each ordered edge occur
at most once in the full directed receiver budget. -/
theorem current_directed_upper_bound {ι : Type*} [LinearOrder ι] [DecidableEq ι]
    (E A : Finset (ι×ι)) (hE : ∀ a∈E,a.1<a.2)
    (hA : ∀ a∈E,a∈A ∧ (a.2,a.1)∈A)
    (w : ι×ι→ℝ) (hw : ∀ a∈A,0≤w a) :
    ∑ a∈E,(w a+w (a.2,a.1))≤∑ a∈A,w a := by
  let F := E.image Prod.swap
  have hdis : Disjoint E F := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha'
    exact (not_lt_of_ge (hE b hb).le) (hE _ ha)
  have hsub : E∪F⊆A := by
    intro a ha
    rcases mem_union.mp ha with he|hf
    · exact (hA a he).1
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
      exact (hA b hb).2
  have he : ∑ a∈F,w a=∑ a∈E,w (a.2,a.1) := by
    unfold F
    rw [sum_image (fun a _ b _ h=>Prod.swap_injective h)]
    rfl
  rw [sum_add_distrib,←he,←sum_union hdis]
  exact sum_le_sum_of_subset_of_nonneg hsub fun a ha _=>hw a ha

end ChaosF.Proofs

module

public import RieszChaos.ProofsB.Cut.TwoVisitSwitch

@[expose] public section
namespace RieszChaos.ProofsB

open scoped BigOperators

theorem cut_twoVisit_group {N : ℕ} {A : Type*} [AddCommMonoid A]
    (i j : Fin N) (F : (Fin N × Bool) → (Fin N × Bool) → A) :
    (∑ e ∈ cut_twoVisitFactors i j, ∑ e' ∈ (cut_twoVisitFactors i j).erase e, F e e') =
      ∑ k ∈ predictionIndexSet i j, ∑ l ∈ predictionIndexSet i j,
        ∑ b : Bool, ∑ c : Bool, if (l,c) = (k,b) then 0 else F (k,b) (l,c) := by
  have hinner (e : Fin N × Bool) :
      (∑ e' ∈ (cut_twoVisitFactors i j).erase e, F e e') =
        ∑ e' ∈ cut_twoVisitFactors i j, if e' = e then 0 else F e e' := by
    calc
      _ = ∑ e' ∈ (cut_twoVisitFactors i j).erase e, if e' = e then 0 else F e e' := by
        refine Finset.sum_congr rfl fun e' h => ?_
        rw [if_neg (Finset.ne_of_mem_erase h)]
      _ = _ := Finset.sum_subset (Finset.erase_subset _ _) (by
        intro e' hA he'
        have heq : e' = e := by
          by_contra h
          exact he' (Finset.mem_erase.mpr ⟨h, hA⟩)
        simp [heq])
  simp_rw [hinner, cut_twoVisitFactors, Finset.sum_product]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

end RieszChaos.ProofsB

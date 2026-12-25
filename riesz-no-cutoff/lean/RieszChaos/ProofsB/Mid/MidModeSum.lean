module

public import RieszChaos.ProofsB.Mid.MidModeContraction
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X : Type} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- The mode only depends on its selected flags along the given list. -/
theorem midMode_congr (s t : Finset (Fin n)) (V : (Fin n→X)→ℝ)
    (l : List (Fin n)) (h : ∀ a∈l,a∈s ↔ a∈t) :
    midMode μ s V l=midMode μ t V l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [midMode,midOp]
    rw [ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))]
    by_cases ha:a∈s
    · simp [ha,(h a List.mem_cons_self).mp ha]
    · have ht : a∉t := fun ht=>ha ((h a List.mem_cons_self).mpr ht)
      simp [ha,ht]

/-- Exact decomposition into the subset-indexed Hoeffding modes. -/
theorem midMode_sum (V : (Fin n→X)→ℝ) (l : List (Fin n)) (hl : l.Nodup) :
    ∀ z, (∑ s ∈ l.toFinset.powerset,midMode μ s V l z)=V z := by
  induction l with
  | nil => simp [midMode]
  | cons a l ih =>
    have ha : a∉l := (List.nodup_cons.mp hl).1
    have ha' : a∉l.toFinset := by simpa
    intro z
    rw [List.toFinset_cons, Finset.sum_powerset_insert ha']
    have he (s : Finset (Fin n)) (hs : s∈l.toFinset.powerset) :
        midMode μ s V (a::l) z+midMode μ (insert a s) V (a::l) z=midMode μ s V l z := by
      have hsub := Finset.mem_powerset.mp hs
      have has : a∉s := fun h=>ha' (hsub h)
      simp only [midMode,midOp,if_neg has,Finset.mem_insert_self,if_true]
      have hcongr : midMode μ (insert a s) V l=midMode μ s V l := by
        apply midMode_congr
        intro b hb
        have hba : b≠a := fun h=>ha (h ▸ hb)
        simp [hba]
      rw [hcongr]
      simp [midC]
    rw [←Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl he).trans (ih (List.nodup_cons.mp hl).2 z)

end RieszChaos.ProofsB

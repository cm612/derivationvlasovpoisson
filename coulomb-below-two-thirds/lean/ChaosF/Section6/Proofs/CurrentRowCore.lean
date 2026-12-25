module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- A capped weight supported on at most m nonzero partners per row
has the corresponding row cap. The deletion price counts the deleted
labels, not all partners. -/
theorem current_row_from_degree {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w : ι→ι→ℝ) (m : ℕ) (K : ℝ) (hK : 0≤K)
    (hdegree : ∀ i∈S,((S.erase i).filter (fun j=>w i j≠0)).card≤m)
    (hcap : ∀ i∈S,∀ j∈S.erase i,|w i j|≤K) :
    ∀ i∈S,∑ j∈S.erase i,|w i j|≤(m:ℝ)*K := by
  classical
  intro i hi
  have he : ∑ j∈S.erase i,|w i j|=∑ j∈(S.erase i).filter (fun j=>w i j≠0),|w i j| := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hz : w i j=0 <;> simp [hz]
  rw [he]
  calc
    _ ≤ ∑ _j∈(S.erase i).filter (fun j=>w i j≠0),K :=
      Finset.sum_le_sum fun j hj=>hcap i hi j (Finset.mem_filter.mp hj).1
    _ = (((S.erase i).filter (fun j=>w i j≠0)).card:ℝ)*K := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hdegree i hi) hK


end ChaosF.Proofs

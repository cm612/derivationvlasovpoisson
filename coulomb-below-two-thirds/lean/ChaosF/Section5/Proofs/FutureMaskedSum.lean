module
public import ChaosF.Section5.Proofs.FutureEnergyCS

@[expose] public section
namespace ChaosF.Proofs
open Finset

/-- The row of a masked matrix is the erased finite sum on its list
and is zero outside that list. -/
theorem future_masked_row {N : ℕ} (S : Finset (Fin N)) (K : Fin N→Fin N→ℝ) (i : Fin N) :
    (∑ j,futureMasked S K i j)=if i∈S then ∑ j∈S.erase i,K i j else 0 := by
  classical
  by_cases hi : i∈S
  · rw [if_pos hi,show S.erase i=univ.filter (fun j=>j∈S ∧ i≠j) by ext j; simp [ne_comm,and_comm],sum_filter]
    apply sum_congr rfl
    intro j _
    simp only [futureMasked,hi,true_and]
  · simp [futureMasked,hi]

/-- The nonconstant exterior term in the paper is exactly the
weighted masked-array sum, not an estimate that changes S₀. -/
theorem future_masked_exterior {N : ℕ} (S S₀ : Finset (Fin N)) (hS : S⊆S₀)
    (J B : Fin N→Fin N→ℝ) (s : Fin N→ℝ) :
    let s' := fun i=>if i∈S₀ then s i else 0
    (∑ i : Fin N,(∑ j,futureMasked S J i j)*∑ l,futureMasked S₀ B i l*(s' i+s' l))=
      ∑ i∈S,∑ j∈S.erase i,J i j*(∑ l∈S₀.erase i,B i l*(s i+s l)) := by
  classical
  intro s'
  have hrow (i : Fin N) (hi : i∈S₀) :
      (∑ l,futureMasked S₀ B i l*(s' i+s' l))=∑ l∈S₀.erase i,B i l*(s i+s l) := by
    rw [show S₀.erase i=univ.filter (fun l=>l∈S₀ ∧ i≠l) by ext l; simp [ne_comm,and_comm],sum_filter]
    apply sum_congr rfl
    intro l _
    by_cases hl : l∈S₀ <;> by_cases hne : i≠l <;> simp [futureMasked,hi,hl,hne,s']
  simp_rw [future_masked_row]
  rw [show S=univ.filter (fun i=>i∈S) by ext i; simp,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i∈S
  · simp only [hi,if_pos,mem_filter,mem_univ,true_and]
    rw [hrow i (hS hi),sum_mul]
  · simp [hi]
end ChaosF.Proofs

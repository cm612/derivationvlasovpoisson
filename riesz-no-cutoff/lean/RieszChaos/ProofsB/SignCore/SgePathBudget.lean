module

public import RieszChaos.ProofsB.SignCore.SgeStepWeight

@[expose] public section

open Finset

namespace RieszChaos.ProofsB

/-- Successive uniform edge budgets for derivatives of order at most `J`. -/
def sgePathBudget (J : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => J * sgePathBudget J t + (J * sgePathBudget J t + 1)

theorem sge_path_budget_step {j J t : ℕ} (hj : j ≤ J) :
    j * sgePathBudget J t + (j * sgePathBudget J t + 1) ≤ sgePathBudget J (t+1) := by
  change _ ≤ J * sgePathBudget J t + (J * sgePathBudget J t + 1)
  have hm := Nat.mul_le_mul_right (sgePathBudget J t) hj
  omega

theorem sge_path_budget_mono (J : ℕ) (hJ : 1 ≤ J) : Monotone (sgePathBudget J) := by
  apply monotone_nat_of_le_succ
  intro t
  have hm := Nat.mul_le_mul_right (sgePathBudget J t) hJ
  simp only [one_mul] at hm
  exact hm.trans (Nat.le_add_right _ _)

#print axioms sge_path_budget_step
#print axioms sge_path_budget_mono

end RieszChaos.ProofsB

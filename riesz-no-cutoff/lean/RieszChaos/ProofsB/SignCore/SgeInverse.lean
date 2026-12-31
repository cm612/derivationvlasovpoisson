module

public import RieszChaos.ProofsB.SignCore.SgeDiagonal

/-! # Uniform inversion threshold for a family of block Jacobians -/
@[expose] public section

namespace RieszChaos.ProofsB

/-- Q6 of PLAN-SIGN-CORE. -/
def SgeInverseBound (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ K : ℝ, 0 ≤ K →
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (v : Finset ι → ℝ) (A : Matrix (ι × κ) (ι × κ) ℝ),
      (∀ E, 0 ≤ v E) → (∀ e, v {e} = 1) → (∀ k k', 0 < v {k, k'}) →
      (∀ k m k', v {k, m} * v {m, k'} ≤ K * v {k, k'}) →
      (∀ e, IsUnit (sgqDiag A e).det) → (∀ e a a', |(sgqDiag A e)⁻¹ a a'| ≤ K) →
      (∀ i j : ι × κ, i.1 ≠ j.1 → |A i j| ≤ ε * v {i.1, j.1}) →
      IsUnit A.det ∧ ∀ i j, |A⁻¹ i j| ≤ C * v {i.1, j.1}

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sge_inverse_threshold (hQ : SgeInverseBound ι κ)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
      ∀ (v : Finset ι → ℝ) (A : Matrix (ι × κ) (ι × κ) ℝ),
      (∀ E, 0 ≤ v E) → (∀ e, v {e} = 1) → (∀ k k', 0 < v {k, k'}) →
      (∀ k m k', v {k, m} * v {m, k'} ≤ K * v {k, k'}) →
      (∀ e, |(sgqDiag A e).det - 1| ≤ 1/2) →
      (∀ e a b, |sgqDiag A e a b| ≤ K) →
      (∀ i j : ι × κ, i.1 ≠ j.1 → |A i j| ≤ ε * v {i.1, j.1}) →
      IsUnit A.det ∧ (∀ i j, |A⁻¹ i j| ≤ C * v {i.1, j.1}) ∧
      (∀ e, IsUnit (sgqDiag A e).det) ∧ (∀ e a b, |(sgqDiag A e)⁻¹ a b| ≤ C) := by
  obtain ⟨B,hB,hb⟩ := sge_inverse_entries κ hK
  obtain ⟨ε,C,hε,hC,hc⟩ := hQ (max K B) (le_max_of_le_left hK)
  refine ⟨ε,max C B,hε,le_max_of_le_left hC,?_⟩
  intro v A h0 h1 hp hm hd ha ho
  have hdiag e := hb (sgqDiag A e) (ha e) (hd e)
  obtain ⟨hu,hi⟩ := hc v A h0 h1 hp
    (fun k m j => (hm k m j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 _)))
    (fun e => (hdiag e).1)
    (fun e a b => le_max_of_le_right ((hdiag e).2 a b)) ho
  exact ⟨hu,fun i j => (hi i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 _)),
    fun e => (hdiag e).1,fun e a b => le_max_of_le_right ((hdiag e).2 a b)⟩

#print axioms sge_inverse_threshold

end RieszChaos.ProofsB

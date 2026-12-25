module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic

/-! # Maximizing subsets of a prescribed cardinality -/

@[expose] public section

namespace ChaosF.Proofs

open Finset

/-- A maximizing subset of size `k` contains only values at least as large as
every value outside the subset. -/
theorem out_affine_top {n k : ℕ} (hk : k ≤ n) (p : Fin n → ℝ) :
    ∃ A : Finset (Fin n), A.card = k ∧
      (∀ B : Finset (Fin n), B.card = k → ∑ i ∈ B, p i ≤ ∑ i ∈ A, p i) ∧
      ∀ i ∈ A, ∀ j ∉ A, p j ≤ p i := by
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  have hS : S.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨A, hAS, hmax⟩ := Finset.exists_max_image S (fun B => ∑ i ∈ B, p i) hS
  have hA : A.card = k := (Finset.mem_powersetCard.mp hAS).2
  have hbound (B : Finset (Fin n)) (hB : B.card = k) :
      ∑ i ∈ B, p i ≤ ∑ i ∈ A, p i :=
    hmax B (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hB⟩)
  refine ⟨A, hA, hbound, ?_⟩
  intro i hi j hj
  have hj' : j ∉ A.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  let B := insert j (A.erase i)
  have hcard : B.card = k := by
    dsimp only [B]
    rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hi,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩), hA]
  have h := hbound B hcard
  dsimp only [B] at h
  rw [Finset.sum_insert hj', ← Finset.sum_erase_add A p hi, add_comm (p j)] at h
  exact (add_le_add_iff_left _).mp h

end ChaosF.Proofs

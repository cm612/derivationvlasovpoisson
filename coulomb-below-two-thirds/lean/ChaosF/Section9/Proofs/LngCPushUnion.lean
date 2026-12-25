module

public import ChaosF.Section9.LongDefs

/-! # Summing the bounds for a family of lists with possible overlaps -/

@[expose] public section

namespace ChaosF.Proofs

open Classical

theorem lngC_push_union {ι α : Type} [DecidableEq α] (S : Finset ι) (L : ι → Finset α)
    (F : α → ℝ) (hp : ∀ i ∈ S, ∀ x ∈ L i, 0 ≤ F x) :
    (∑ x ∈ S.biUnion L, F x) ≤ ∑ i ∈ S, ∑ x ∈ L i, F x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_nonneg (s := L i ∩ S.biUnion L) (f := F) fun x hx =>
      hp i (Finset.mem_insert_self _ _) x (Finset.mem_inter.mp hx).1
    refine (le_add_of_nonneg_right h).trans ?_
    rw [Finset.sum_union_inter]
    exact add_le_add le_rfl (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

theorem lngC_push_sum {ι : Type} {N : ℕ} (hN : 2 ≤ N) (κ A : ℝ) (hA : 0 ≤ A)
    (S : Finset ι) (hs : (S.card : ℝ) ≤ (N : ℝ) ^ κ)
    (F : ι → ℝ) (hF : ∀ i ∈ S, F i ≤ (N : ℝ) ^ (-(3 * κ)) * A) :
    (∑ i ∈ S, F i) ≤ (N : ℝ) ^ (-(2 * κ)) * A := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    _ ≤ ∑ _i ∈ S, (N : ℝ) ^ (-(3 * κ)) * A := Finset.sum_le_sum hF
    _ = (S.card : ℝ) * ((N : ℝ) ^ (-(3 * κ)) * A) := by simp
    _ ≤ (N : ℝ) ^ κ * ((N : ℝ) ^ (-(3 * κ)) * A) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add hn, show κ + -(3 * κ) = -(2 * κ) by ring]

end ChaosF.Proofs

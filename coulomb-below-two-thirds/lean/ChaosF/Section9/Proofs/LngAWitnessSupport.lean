module

public import ChaosF.Section9.Proofs.LngALocal

/-! # Witness supports formed from launch groups and slow graph components -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open S9 Classical

noncomputable def lngA_support {N : ℕ} (G : SimpleGraph (Fin N)) (D : Block N)
    (j : Fin N) : Finset (Fin N) :=
  (grp D j).biUnion (fun k => Finset.univ.filter (fun i => G.Reachable k i))

lemma lngA_support_card {N m : ℕ} (G : SimpleGraph (Fin N)) (D : Block N)
    (hcl : Closed D D.O) (hs : ∀ j, j ∉ D.O → (grp D j).card ≤ m)
    (hr : ∀ j, j ∉ D.O → ((Finset.univ.filter fun i => G.Reachable j i).card : ℝ) ≤ m)
    (j : Fin N) (hj : j ∉ D.O) : (lngA_support G D j).card ≤ m * m := by
  calc
    _ ≤ ∑ k ∈ grp D j, (Finset.univ.filter fun i => G.Reachable k i).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ grp D j, m := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ∉ D.O := fun hmem => hj (hcl k hmem (lngA_mem_grp_symm D hk))
      exact_mod_cast hr k hk'
    _ = (grp D j).card * m := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (hs j hj)

lemma lngA_support_mem {N : ℕ} (G : SimpleGraph (Fin N)) (D : Block N)
    {i j k : Fin N} (hr : G.Reachable i k) (hg : j ∈ grp D k) :
    i ∈ lngA_support G D j := by
  unfold lngA_support
  exact Finset.mem_biUnion.mpr
    ⟨k, lngA_mem_grp_symm D hg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.symm⟩⟩

lemma lngA_support_all {N m : ℕ} (G : SimpleGraph (Fin N)) (D : Block N)
    (hcl : Closed D D.O) (hs : ∀ j, j ∉ D.O → (grp D j).card ≤ m)
    (hr : ∀ j, j ∉ D.O → ((Finset.univ.filter fun i => G.Reachable j i).card : ℝ) ≤ m)
    (j : Fin N) : (if j ∉ D.O then lngA_support G D j else ∅).card ≤ m * m := by
  split
  · exact lngA_support_card G D hcl hs hr j ‹j ∉ D.O›
  · simp

end ChaosF.Proofs

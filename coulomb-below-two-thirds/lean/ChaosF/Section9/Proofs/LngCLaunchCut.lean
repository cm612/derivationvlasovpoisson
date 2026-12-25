module

public import ChaosF.Section9.Proofs.LngCLaunchReach

/-! A launch omission determined by the initial marks alone cuts every oversized group. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open S9 Set Classical
open scoped BigOperators

/-- Enlarge the exceptional labels by their launch boxes to cover all oversized groups. -/
theorem lngC_launch_cut {N d : ℕ} (Z : Config N) (U : Finset (Fin N))
    (hU : ∀ i : Fin N, (Finset.univ.filter fun j => j ∉ U ∧ (Z i, Z j) ∈ lngA_B d N).card ≤ d) :
    ∃ O : Finset (Fin N), O.card ≤ U.card * (d + 1) ∧
      ∀ D : Block N, D.γ 0 = Z → ∀ i, i ∉ O → (grp D i).card ≤ d := by
  let near (i : Fin N) := Finset.univ.filter fun j => j ∉ U ∧ (Z i, Z j) ∈ lngA_B d N
  let O := U ∪ U.biUnion near
  refine ⟨O, ?_, ?_⟩
  · have hnear : (U.biUnion near).card ≤ U.card * d := by
      calc
        _ ≤ ∑ j ∈ U, (near j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ U, d := Finset.sum_le_sum fun j _ => hU j
        _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    calc
      O.card ≤ U.card + (U.biUnion near).card := Finset.card_union_le _ _
      _ ≤ U.card + U.card * d := add_le_add le_rfl hnear
      _ = U.card * (d + 1) := by rw [Nat.mul_add, Nat.mul_one, add_comm]
  · intro D hZ i hi
    have hiU : i ∉ U := fun hiU => hi (Finset.mem_union_left _ hiU)
    by_contra! hbig
    obtain ⟨A, hA, _, hbox⟩ := lngC_launch_reach D i hbig
    have hnear (j : Fin N) (hj : j ∈ A) : (Z i, Z j) ∈ lngA_B d N := by
      simpa only [hZ] using hbox j hj
    have hex : ∃ j ∈ A, j ∈ U := by
      by_contra! hnone
      have hsub : A ⊆ near i := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone j hj, hnear j hj⟩
      have hle := (Finset.card_le_card hsub).trans (hU i)
      omega
    obtain ⟨j, hj, hjU⟩ := hex
    have hrev : (Z j, Z i) ∈ lngA_B d N := by
      simpa only [lngA_B, mem_ofPred_eq, norm_sub_rev (Z i).1 (Z j).1,
        norm_sub_rev (Z i).2 (Z j).2] using hnear j hj
    exact hi (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j, hjU, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiU, hrev⟩⟩))

end ChaosF.Proofs

module

public import ChaosF.Section9.Proofs.LngALocal

/-! A maximal family of group-disjoint pairs gives a closed cover of the eligible edges. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open S9 Classical
open scoped BigOperators

/-- The endpoints of a maximal matching cover every edge after closing under the launch groups. -/
theorem lngC_push_match {N : ℕ} (P : Pm) (D : Block N) (hO : Closed D D.O)
    (hsize : ∀ i, i ∉ D.O → (grp D i).card ≤ P.m₀) (E : Finset (Fin N × Fin N))
    (he : ∀ e ∈ E, e.1 ∉ D.O ∧ e.2 ∉ D.O ∧ e.1 ≠ e.2) :
    ∃ M ⊆ E, Apart D M ∧ ∃ W : Finset (Fin N), Closed D W ∧ Disjoint W D.O ∧
      W.card ≤ 2 * P.m₀ * M.card ∧ ∀ e ∈ E, e.1 ∈ W ∨ e.2 ∈ W := by
  let G (e : Fin N × Fin N) := grp D e.1 ∪ grp D e.2
  let C := E.powerset.filter (fun M => Apart D M)
  have hC : C.Nonempty := ⟨∅, by simp [C, Apart]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image C Finset.card hC
  have hMa : M ⊆ E ∧ Apart D M := by simpa only [C, Finset.mem_filter, Finset.mem_powerset] using hM
  let W := M.biUnion G
  have hW {e : Fin N × Fin N} (heM : e ∈ M) : G e ⊆ W :=
    fun _ h => Finset.mem_biUnion.2 ⟨e, heM, h⟩
  have hclosed : Closed D W := by
    intro i hi j hj
    obtain ⟨e, heM, hiE⟩ := Finset.mem_biUnion.1 hi
    rcases Finset.mem_union.1 hiE with h | h
    · exact hW heM (Finset.mem_union_left _ (lngA_mem_grp_trans D h hj))
    · exact hW heM (Finset.mem_union_right _ (lngA_mem_grp_trans D h hj))
  refine ⟨M, hMa.1, hMa.2, W, hclosed, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.2 fun i hi hio => ?_
    obtain ⟨e, heM, hiE⟩ := Finset.mem_biUnion.1 hi
    obtain ⟨h₁, h₂, _⟩ := he e (hMa.1 heM)
    rcases Finset.mem_union.1 hiE with h | h
    · exact h₁ (hO i hio (lngA_mem_grp_symm D h))
    · exact h₂ (hO i hio (lngA_mem_grp_symm D h))
  · calc
      W.card ≤ ∑ e ∈ M, (G e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ M, 2 * P.m₀ := by
        refine Finset.sum_le_sum fun e h => ?_
        obtain ⟨h₁, h₂, _⟩ := he e (hMa.1 h)
        have hb := (Finset.card_union_le (grp D e.1) (grp D e.2)).trans
          (Nat.add_le_add (hsize e.1 h₁) (hsize e.2 h₂))
        rwa [two_mul]
      _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
  · intro e heE
    by_contra! hmiss
    have heM : e ∉ M := fun h => hmiss.1 (hW h (Finset.mem_union_left _ (lngA_grp_self D e.1)))
    have heW : Disjoint (G e) W := by
      refine Finset.disjoint_left.2 fun i hi hiW => ?_
      rcases Finset.mem_union.1 hi with h | h
      · exact hmiss.1 (hclosed i hiW (lngA_mem_grp_symm D h))
      · exact hmiss.2 (hclosed i hiW (lngA_mem_grp_symm D h))
    have hcross {x : Fin N × Fin N} (hx : x ∈ M) : Disjoint (G e) (G x) :=
      Finset.disjoint_left.2 fun _ hi hj => Finset.disjoint_left.1 heW hi (hW hx hj)
    have hins : insert e M ∈ C := by
      simp only [C, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset heE hMa.1, ?_⟩
      refine ⟨fun x hx => he x (Finset.insert_subset heE hMa.1 hx), ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with hxe | hxM
      · rcases Finset.mem_insert.1 hy with hye | hyM
        · exact (hxy (hxe.trans hye.symm)).elim
        · rw [hxe]
          exact hcross hyM
      · rcases Finset.mem_insert.1 hy with hye | hyM
        · rw [hye]
          exact (hcross hxM).symm
        · exact hMa.2.2 x hxM y hyM hxy
    have h := hmax (insert e M) hins
    rw [Finset.card_insert_of_notMem heM] at h
    omega

end ChaosF.Proofs

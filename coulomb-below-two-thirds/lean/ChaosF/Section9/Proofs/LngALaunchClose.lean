module

public import ChaosF.Section9.Proofs.LngALocal

/-! # Part F, Section 9: closing a launch omission set under the long groups -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open S9 Classical

lemma lngA_grp_eq_of_launch_eq {N : ℕ} (D D' : Block N) (h : D.γ 0 = D'.γ 0) (i : Fin N) :
    grp D i = grp D' i := by
  have hG : linkG D = linkG D' := by unfold linkG; rw [h]
  unfold grp
  rw [hG]

lemma lngA_closed_iff_of_launch_eq {N : ℕ} (D D' : Block N) (h : D.γ 0 = D'.γ 0)
    (O : Finset (Fin N)) : Closed D O ↔ Closed D' O := by
  unfold Closed
  simp only [lngA_grp_eq_of_launch_eq D D' h]

theorem lngA_launch_close {N m₀ : ℕ} (D : Block N) (O₀ : Finset (Fin N))
    (hsize : ∀ i, i ∉ O₀ → (grp D i).card ≤ m₀) :
    ∃ O : Finset (Fin N), O₀ ⊆ O ∧ Closed D O ∧ O.card ≤ (m₀ + 1) * O₀.card := by
  let O := O₀.biUnion (grp D)
  have hsub : O₀ ⊆ O := fun i hi => Finset.mem_biUnion.mpr ⟨i, hi, lngA_grp_self D i⟩
  have hclosed : Closed D O := by
    intro i hi j hj
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨k, hk, lngA_mem_grp_trans D hik hj⟩
  have hdiff : O \ O₀ ⊆ O₀.biUnion (fun i => grp D i \ O₀) := by
    intro j hj
    obtain ⟨hjO, hjO₀⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.mp hjO
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_sdiff.mpr ⟨hji, hjO₀⟩⟩
  have hgroup (i : Fin N) : (grp D i \ O₀).card ≤ m₀ := by
    rcases (grp D i \ O₀).eq_empty_or_nonempty with he | ⟨j, hj⟩
    · simp [he]
    · obtain ⟨hji, hjO₀⟩ := Finset.mem_sdiff.mp hj
      have he := lngA_grp_eq D hji
      exact (Finset.card_le_card Finset.sdiff_subset).trans (he ▸ hsize j hjO₀)
  have hcard : (O \ O₀).card ≤ O₀.card * m₀ := by
    calc
      _ ≤ (O₀.biUnion (fun i => grp D i \ O₀)).card := Finset.card_le_card hdiff
      _ ≤ ∑ i ∈ O₀, (grp D i \ O₀).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ O₀, m₀ := Finset.sum_le_sum fun i _ => hgroup i
      _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
  refine ⟨O, hsub, hclosed, ?_⟩
  calc
    O.card = (O \ O₀).card + O₀.card := (Finset.card_sdiff_add_card_eq_card hsub).symm
    _ ≤ O₀.card * m₀ + O₀.card := Nat.add_le_add_right hcard _
    _ = _ := by ring

end ChaosF.Proofs

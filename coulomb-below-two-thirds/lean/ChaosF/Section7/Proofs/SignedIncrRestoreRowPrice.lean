module

public import ChaosF.Section7.Proofs.SignedIncrRestoreChangedSum
public import ChaosF.Section6.Proofs.PriceSelected

@[expose] public section
namespace ChaosF.S7
open Set S6

/-- If the two full coarse rows are small, the changed-label row is
uncapped and its mixed price is the sum of the two-endpoint edge prices. -/
theorem signed_restore_row_price {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (e : Fin n)
    (C₁ C₂ : Finset (Fin n))
    (h₁ : (∑ k ∈ (Finset.univ.erase (M e).1).erase (M e).2,
      F.Bw s Zh (Icc F.α F.θ) (M e).1 k) ≤ 1)
    (h₂ : (∑ k ∈ (Finset.univ.erase (M e).2).erase (M e).1,
      F.Bw s Zh (Icc F.α F.θ) (M e).2 k) ≤ 1) :
    let U := signedRestoreChanged M C₁ C₂ e
    let B := fun i k => F.Bw s Zh (Icc F.α F.θ) i k
    (∑ k ∈ U,(B (M e).1 k+B (M e).2 k)) =
      (∑ d ∈ (C₂ \ C₁).erase e,bpair F s Zh M e d) ∧
    (∑ d ∈ (C₂ \ C₁).erase e,bpair F s Zh M e d) ≤ 2 := by
  let U := signedRestoreChanged M C₁ C₂ e
  let B := fun i k => F.Bw s Zh (Icc F.α F.θ) i k
  have hn (i k : Fin N) : 0 ≤ B i k := matching_Bw_nonneg F s Zh _ i k
  have hsub₁ : U ⊆ (Finset.univ.erase (M e).1).erase (M e).2 :=
    signed_restore_changed_subset M hM C₁ C₂ e
  have hsub₂ : U ⊆ (Finset.univ.erase (M e).2).erase (M e).1 := by
    intro k hk
    simpa only [Finset.mem_erase,and_left_comm] using hsub₁ hk
  change (∑ k ∈ U,(B (M e).1 k+B (M e).2 k)) = _ ∧ _
  have hlim (k : Fin N) (hk : k ∈ U) : B (M e).1 k ≤ 1 ∧ B (M e).2 k ≤ 1 :=
    ⟨(Finset.single_le_sum (fun y _ => hn _ y) (hsub₁ hk)).trans h₁,
      (Finset.single_le_sum (fun y _ => hn _ y) (hsub₂ hk)).trans h₂⟩
  have he := signed_restore_changed_coarse_price_eq s Zh M hM C₁ C₂ e hlim
  refine ⟨he,?_⟩
  rw [←he,Finset.sum_add_distrib]
  exact ((add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub₁ (fun k _ _ => hn _ k))
    (Finset.sum_le_sum_of_subset_of_nonneg hsub₂ (fun k _ _ => hn _ k))).trans (add_le_add h₁ h₂)).trans_eq
    (by norm_num)

end ChaosF.S7

module

public import ChaosF.Section7.Proofs.SignedWeights
public import ChaosF.Section7.Proofs.SignedDisjointCover
public import ChaosF.Section6.Proofs.PriceSelected

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

/-- The price of restoring a class can be charged edge by edge. Each
individual changed source contribution can be removed from the mixed
term, since it is included in the total changed contribution. -/
theorem signed_incr_restore_split_price {ι : Type*} (I : Finset ι) (b c : ι → ℝ)
    (A H D : ℝ) (hH : 0 ≤ H)
    (hb : ∀ k ∈ I, 0 ≤ b k) (hc : ∀ k ∈ I, 0 ≤ c k) :
    A*(∑ k ∈ I,c k)+H*((D-∑ k ∈ I,c k)*(∑ k ∈ I,b k)) ≤
      ∑ k ∈ I, (A*c k+H*((D-c k)*b k)) := by
  rw [Finset.sum_add_distrib, ←Finset.mul_sum, ←Finset.mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hH)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (Finset.single_le_sum hc hk) D) (hb k hk)

/-- Multiplier variation has a factor equal to the size of the changed label
set. Its contribution from unchanged sources is paid by the mixed-price
scale; its contribution from changed sources pays the direct-price scale. -/
theorem signed_incr_restore_multiplier_price (A H B D Δ : ℝ)
    (hA : 0 ≤ A) (hAH : A ≤ H) (hB : 0 ≤ B) (hB₁ : B ≤ 1)
    (hΔ : 0 ≤ Δ) (hD : Δ ≤ D) :
    A*B*D ≤ A*Δ+H*((D-Δ)*B) := by
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hΔ hB₁) hA
  have h₂ := mul_le_mul_of_nonneg_right hAH
    (mul_nonneg (sub_nonneg.mpr hD) hB)
  nlinarith only [h₁,h₂]

/-- The displacement price of distinct changed pairs counts each particle
at most once, and excludes the two endpoints of the tested edge. -/
theorem signed_incr_cpair_sum_le {N n : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ → ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (e : Fin n) (I : Finset (Fin n)) (he : e ∉ I) :
    (∑ k ∈ I, cpair F L χ Zh M e k) ≤ dpair F L χ Zh M e := by
  classical
  let p (d : Fin n) : Finset (Fin N) := {(M d).1,(M d).2}
  let a (i k : Fin N) := Hw F L Zh i k * (‖Jhat F L χ Zh i‖ + ‖Jhat F L χ Zh k‖)
  have hd (f g : Fin n) (hfg : f ≠ g) : Disjoint (p f) (p g) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := signed_matching_disjoint M hM hfg
    rw [Finset.disjoint_left]
    intro k hk hk'
    have hf : k=(M f).1 ∨ k=(M f).2 := by simpa [p] using hk
    have hg : k=(M g).1 ∨ k=(M g).2 := by simpa [p] using hk'
    rcases hf with h|h <;> rcases hg with g|g
    · exact h₁ (h.symm.trans g)
    · exact h₂ (h.symm.trans g)
    · exact h₃ (h.symm.trans g)
    · exact h₄ (h.symm.trans g)
  have hI : (I : Set (Fin n)).PairwiseDisjoint p := fun f _ g _ hg => hd f g hg
  have hsub₁ : I.biUnion p ⊆ (Finset.univ.erase (M e).1).erase (M e).2 := by
    intro k hk
    obtain ⟨d,hdI,hkd⟩ := Finset.mem_biUnion.mp hk
    have hde : d ≠ e := fun h => he (h ▸ hdI)
    have hke := Finset.disjoint_left.mp (hd d e hde) hkd
    exact Finset.mem_erase.mpr ⟨(fun h => hke (by simp [p,h])),
      Finset.mem_erase.mpr ⟨(fun h => hke (by simp [p,h])),Finset.mem_univ _⟩⟩
  have hsub₂ : I.biUnion p ⊆ (Finset.univ.erase (M e).2).erase (M e).1 := by
    intro k hk
    have hh := hsub₁ hk
    rcases Finset.mem_erase.mp hh with ⟨h₂,hh⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hh).1,
      Finset.mem_erase.mpr ⟨h₂, Finset.mem_univ _⟩⟩
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have ha (i k : Fin N) : 0 ≤ a i k :=
    mul_nonneg (le_min zero_le_one (matching_Bw_nonneg _ _ _ _ _ _)) (by positivity)
  change (∑ d ∈ I, scTau N*(∑ k ∈ p d, (a (M e).1 k+a (M e).2 k))) ≤
    scTau N*(∑ k ∈ (Finset.univ.erase (M e).1).erase (M e).2, a (M e).1 k)+
    scTau N*(∑ k ∈ (Finset.univ.erase (M e).2).erase (M e).1, a (M e).2 k)
  rw [←Finset.mul_sum, ←Finset.sum_biUnion hI, Finset.sum_add_distrib,mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub₁ (fun k _ _ => ha _ k)) hτ)
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub₂ (fun k _ _ => ha _ k)) hτ)

end ChaosF.S7

module

public import ChaosF.Section7.Proofs.SignedIncrRestoreOffsets
public import ChaosF.Section7.Proofs.SignedIncrRestoreSuffixSplit

@[expose] public section
namespace ChaosF.S7
open Set S6

private theorem restore_endpoint_sets_disjoint {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) {i j : Fin n} (hij : i ≠ j) :
    Disjoint ({(M i).1,(M i).2}:Finset (Fin N)) {(M j).1,(M j).2} := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := signed_matching_disjoint M hM hij
  rw [Finset.disjoint_left]
  intro k hk hk'
  have ha : k=(M i).1 ∨ k=(M i).2 := by simpa using hk
  have hb : k=(M j).1 ∨ k=(M j).2 := by simpa using hk'
  rcases ha with a|a <;> rcases hb with b|b
  · exact h₁ (a.symm.trans b)
  · exact h₂ (a.symm.trans b)
  · exact h₃ (a.symm.trans b)
  · exact h₄ (a.symm.trans b)

theorem signed_restore_changed_sum {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (C₁ C₂ : Finset (Fin n)) (e : Fin n)
    {E : Type*} [AddCommMonoid E] (f : Fin N → E) :
    (∑ k ∈ signedRestoreChanged M C₁ C₂ e,f k) =
      ∑ d ∈ (C₂ \ C₁).erase e, ∑ k ∈ ({(M d).1,(M d).2}:Finset (Fin N)),f k := by
  unfold signedRestoreChanged
  exact Finset.sum_biUnion (fun _ _ _ _ h => restore_endpoint_sets_disjoint M hM h)

theorem signed_restore_changed_subset {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (C₁ C₂ : Finset (Fin n)) (e : Fin n) :
    signedRestoreChanged M C₁ C₂ e ⊆ (Finset.univ.erase (M e).1).erase (M e).2 := by
  intro k hk
  obtain ⟨d,hd,hkd⟩ := Finset.mem_biUnion.mp hk
  have hke := Finset.disjoint_left.mp
    (restore_endpoint_sets_disjoint M hM (Finset.ne_of_mem_erase hd)) hkd
  exact Finset.mem_erase.mpr ⟨(fun h => hke (by simp [h])),
    Finset.mem_erase.mpr ⟨(fun h => hke (by simp [h])),Finset.mem_univ _⟩⟩

/-- The two retained source prices sum exactly to the pair prices on
the edges that can change during the restoration. -/
theorem signed_restore_changed_suffix_price {F : Pred} {N n : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (C₁ C₂ : Finset (Fin n)) (e : Fin n) :
    (∑ k ∈ signedRestoreChanged M C₁ C₂ e,
      (signedRestoreSuffixPrice (F:=F) L χ Zh (M e).1 k+
       signedRestoreSuffixPrice (F:=F) L χ Zh (M e).2 k)) =
      ∑ d ∈ (C₂ \ C₁).erase e, cpair F L χ Zh M e d := by
  rw [signed_restore_changed_sum M hM]
  apply Finset.sum_congr rfl
  intro d hd
  unfold cpair
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by unfold signedRestoreSuffixPrice; ring)

/-- After a positive gate has made the coarse rows smaller than one,
the full row over changed particles agrees with the defined edge price. -/
theorem signed_restore_changed_coarse_price_eq {F : Pred} {N n : ℕ}
    (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (C₁ C₂ : Finset (Fin n)) (e : Fin n)
    (hcap : ∀ k ∈ signedRestoreChanged M C₁ C₂ e,
      F.Bw s Zh (Icc F.α F.θ) (M e).1 k ≤ 1 ∧ F.Bw s Zh (Icc F.α F.θ) (M e).2 k ≤ 1) :
    (∑ k ∈ signedRestoreChanged M C₁ C₂ e,
      (F.Bw s Zh (Icc F.α F.θ) (M e).1 k+F.Bw s Zh (Icc F.α F.θ) (M e).2 k)) =
      ∑ d ∈ (C₂ \ C₁).erase e, bpair F s Zh M e d := by
  rw [signed_restore_changed_sum M hM]
  refine Finset.sum_congr rfl fun d hd => ?_
  unfold bpair
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := hcap k (Finset.mem_biUnion.mpr ⟨d,hd,hk⟩)
  rw [min_eq_right h.1,min_eq_right h.2]

end ChaosF.S7

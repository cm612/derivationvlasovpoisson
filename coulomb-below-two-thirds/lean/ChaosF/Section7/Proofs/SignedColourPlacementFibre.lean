module

public import ChaosF.Section7.Proofs.SignedGroupedColour

@[expose] public section
namespace ChaosF.S7

/-- Receiver placements after fixing a colour and a prescribed tuple
weight. The mask for a prescribed list and prescribed tube cuts is part
of the tuple weight; this is independent of the outside sources. -/
noncomputable def signedColourPlacement {Ω : Type*} {N m : ℕ}
    (c : Fin N → Bool) (w : (Fin (m+1) → Fin N) → (Fin (m+1) → Ω) → ℝ)
    (Z : Fin N → Ω) (i : Fin N) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t),
    if t 0=i ∧ (∀ j∈Finset.univ.image t, c j=true) then w t (Z ∘ t) else 0

theorem signed_colour_placement_congr {Ω : Type*} {N m : ℕ}
    (c : Fin N → Bool) (w : (Fin (m+1) → Fin N) → (Fin (m+1) → Ω) → ℝ)
    (Z Z' : Fin N → Ω) (h : ∀ j, c j=true → Z j = Z' j) (i : Fin N) :
    signedColourPlacement c w Z i = signedColourPlacement c w Z' i := by
  classical
  unfold signedColourPlacement
  apply Finset.sum_congr rfl
  intro t _
  split_ifs with ht
  · congr 1
    funext j
    exact h (t j) (ht.2 _ (Finset.mem_image_of_mem t (Finset.mem_univ j)))
  · rfl

/-- Colour restriction and the prescribed cut can only lower a
nonnegative receiver weight. It does not change the product law of
the outside marks. -/
theorem signed_colour_placement_le {Ω : Type*} {N m : ℕ}
    (c : Fin N → Bool) (w : (Fin (m+1) → Fin N) → (Fin (m+1) → Ω) → ℝ)
    (Z : Fin N → Ω) (hw : ∀ t, 0 ≤ w t (Z ∘ t)) (i : Fin N) :
    signedColourPlacement c w Z i ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t),
        if t 0=i then w t (Z ∘ t) else 0 := by
  classical
  unfold signedColourPlacement
  apply Finset.sum_le_sum
  intro t _
  split_ifs with hp h
  · exact le_rfl
  · exact False.elim (h hp.1)
  · exact hw t
  · exact le_rfl

end ChaosF.S7

module

public import RieszChaos.ProofsB.Cut.PairSizeCount

@[expose] public section

namespace RieszChaos.ProofsB

/-- Orient two intersecting strict pairs at their common vertex. Because
the pairs are distinct, their two satellites are distinct. -/
theorem cut_tree_incident_labels {ι : Type*} [LinearOrder ι]
    (P : ι → ι → ι → ι → Prop)
    (hflip₀ : ∀ i j k l, P i j k l → P j i k l)
    (hflip₁ : ∀ i j k l, P i j k l → P i j l k)
    (hstar : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → P i j i k)
    {i j k l : ι} (hij : i < j) (hkl : k < l) (hneq : (i,j) ≠ (k,l))
    (hnd : ¬cut_pair_disjoint (i,j) (k,l)) : P i j k l := by
  classical
  have h : i = k ∨ i = l ∨ j = k ∨ j = l := by
    simpa only [cut_pair_disjoint, not_and_or, not_not] using hnd
  rcases h with h | h | h | h
  · subst k
    exact hstar i j l hij.ne hkl.ne (fun e => hneq (by rw [e]))
  · subst l
    exact hflip₁ _ _ _ _ (hstar i j k hij.ne hkl.ne.symm (ne_of_gt (hkl.trans hij)))
  · subst k
    exact hflip₀ _ _ _ _ (hstar j i l hij.ne.symm hkl.ne (ne_of_lt (hij.trans hkl)))
  · subst l
    exact hflip₀ _ _ _ _ (hflip₁ _ _ _ _ (hstar j i k hij.ne.symm hkl.ne.symm
      (fun e => hneq (by rw [e]))))

end RieszChaos.ProofsB

module

public import ChaosF.Section7.Proofs.ArrProbeGlue

@[expose] public section

namespace ChaosF.Proofs

open S6

/-- In each disjoint tuple the selected offsets change exactly slot `1`. -/
theorem arr_probe_tuple {N k n : ℕ} (M : Fin k → Fin (n + 2) → Fin N)
    (hM : Function.Injective (Function.uncurry M)) (j : Fin k ↪ Fin N)
    (hj : ∀ e, j e = M e 1) (R : ℝ) (Z : Config N) (ξ : Fin N → Pos) (e : Fin k) :
    (fun r => (Z + arrShift (Finset.univ.image j) R ξ) (M e r)) =
      Function.update (fun r => Z (M e r)) 1
        ((Z (M e 1)).1 + R • ξ (M e 1), (Z (M e 1)).2) := by
  funext r
  by_cases hr : r = 1
  · subst r
    have he : M e 1 ∈ Finset.univ.image j :=
      Finset.mem_image.mpr ⟨e, Finset.mem_univ e, hj e⟩
    simp [Function.update_self, Pi.add_apply, arrShift, he, Prod.ext_iff]
  · have he : M e r ∉ Finset.univ.image j := by
      intro hm
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
      have hslot : (a, (1 : Fin (n + 2))) = (e, r) := hM ((hj a).symm.trans ha)
      exact hr (congrArg Prod.snd hslot).symm
    simp [Function.update_of_ne hr, Pi.add_apply, arrShift, he]

/-- The predictor shift cancels the positive increment at exactly the selected labels. -/
theorem arr_probe_shift_undo {N : ℕ} (S : Finset (Fin N)) (Z : Config N) (ξ : Fin N → Pos) :
    shift (Z + arrShift S (scRf N) ξ) (fun i => if i ∈ S then ξ i else 0) = Z := by
  funext i
  by_cases hi : i ∈ S <;> simp [shift, Pi.add_apply, arrShift, hi]

end ChaosF.Proofs

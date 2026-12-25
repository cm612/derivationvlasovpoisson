module

public import ChaosF.Section7.Proofs.ArrProbeShift
public import ChaosF.Section6.PredDefs

@[expose] public section

namespace ChaosF.Proofs

open S6

/-- The selected coordinate is the first endpoint after reversing each probe pair. -/
theorem arr_probe_matching {N k n : ℕ} (M : Fin k → Fin (n + 2) → Fin N)
    (hM : Function.Injective (Function.uncurry M)) :
    IsMatching (fun e => (M e 1, M e 0)) := by
  have h10 : (1 : Fin (n + 2)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  intro a b hab
  rcases a with a | a <;> rcases b with b | b
  · have h : (a, (1 : Fin (n + 2))) = (b, 1) := hM hab
    exact congrArg Sum.inl (congrArg Prod.fst h)
  · have h : (a, (1 : Fin (n + 2))) = (b, 0) := hM hab
    exact (h10 (congrArg Prod.snd h)).elim
  · have h : (a, (0 : Fin (n + 2))) = (b, 1) := hM hab
    exact (h10 (congrArg Prod.snd h).symm).elim
  · have h : (a, (0 : Fin (n + 2))) = (b, 0) := hM hab
    exact congrArg Sum.inr (congrArg Prod.fst h)

/-- Subtracting the selected offsets equals the predictor shift with only the
first endpoint of each matching pair active. -/
theorem arr_probe_glue {N k : ℕ} (M : Fin k → Fin N × Fin N) (hM : IsMatching M)
    (j : Fin k ↪ Fin N) (hj : ∀ e, j e = (M e).1) (Z : Config N) (x : Fin k → Pos)
    (hx : ∀ e, ‖x e‖ ≤ 1) :
    Z - arrShift (Finset.univ.image j) (scRf N) (Function.extend j x 0) =
      shift Z (glue M 0 (fun e => (x e, 0))) := by
  classical
  funext i
  by_cases hi : i ∈ Finset.univ.image j
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hi
    have hfirst : ∃ d, j e = (M d).1 := ⟨e, hj e⟩
    have hchoose : hfirst.choose = e := by
      have he : Sum.inl e = (Sum.inl hfirst.choose : Fin k ⊕ Fin k) :=
        hM ((hj e).symm.trans hfirst.choose_spec)
      exact (Sum.inl.inj he).symm
    have hglue : glue M 0 (fun e => (x e, 0)) (j e) = x e := by
      unfold glue
      rw [dite_eq_left hfirst]
      change clip (x hfirst.choose) = x e
      simp only [hchoose, clip, ite_eq_left (hx e)]
    simp [Pi.sub_apply, arrShift, hi, j.injective.extend_apply, shift, hglue, Prod.ext_iff]
  · have hfirst : ¬ ∃ d, i = (M d).1 := by
      rintro ⟨e, he⟩
      exact hi (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, (hj e).trans he.symm⟩)
    have hglue : glue M 0 (fun e => (x e, 0)) i = 0 := by
      unfold glue
      rw [dite_eq_right hfirst]
      split <;> simp [clip]
    simp [Pi.sub_apply, arrShift, hi, shift, hglue]

end ChaosF.Proofs

module
public import ChaosF.Section7.Proofs.SignedCutColourTubes

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory

/-- Extend just the prescribed receiver marks, using zero at every
source-colour coordinate. All nonzero receiver weights are invariant
under this extension. -/
noncomputable def signedColourMarks {N : ℕ} (c : Fin N → Bool)
    (v : {i // c i=true} → Phase) (i : Fin N) : Phase :=
  if hi : c i=true then v ⟨i,hi⟩ else 0

theorem signed_prescribed_colour_measurable {Ω : Type*} [MeasurableSpace Ω]
    {N m : ℕ} (c : Fin N → Bool)
    (w : (Fin (m+1) → Fin N) → (Fin (m+1) → Ω) → ℝ) (hw : ∀ t, Measurable (w t))
    (i : Fin N) : Measurable (fun Z => signedColourPlacement c w Z i) := by
  classical
  unfold signedColourPlacement
  apply Finset.measurable_sum
  intro t _
  by_cases h : t 0=i ∧ (∀ j∈Finset.univ.image t, c j=true)
  · simp only [if_pos h]
    exact (hw t).comp (measurable_pi_lambda (fun j => measurable_pi_apply (t j)))
  · simp only [if_neg h]
    exact measurable_const

/-- The receiver weights in a prescribed fibre are dominated by the
uncut weights at any completion satisfying the first-colour equations.
This is the weight comparison for the actual trimmed tube transfer. -/
theorem signed_prescribed_colour_bounds {N m : ℕ} (c : Fin N → Bool)
    (v : {i // c i=true} → Phase) (Z : Fin N → Phase) (hv : ∀ i, v i = Z i.val)
    (exc : Finset (Fin N))
    (w w' : (Fin (m+1) → Fin N) → (Fin (m+1) → Phase) → ℝ)
    (hw : ∀ t, 0 ≤ w t (Z ∘ t)) (hw' : ∀ t, 0 ≤ w' t (Z ∘ t) ∧ w' t (Z ∘ t) ≤ w t (Z ∘ t))
    (hzero : ∀ t, t 0∈exc → w' t (Z ∘ t) = 0) :
    open Classical in
    let π := fun i => ∑ t∈Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t),
      if t 0=i then w t (Z ∘ t) else 0
    let π' := signedColourPlacement c w' (signedColourMarks c v)
    (∀ i, 0 ≤ π i) ∧ (∀ i, 0 ≤ π' i ∧ π' i≤π i) ∧
      (∀ i, ¬ (c i=true ∧ i∉exc) → π' i=0) := by
  classical
  dsimp only
  have hAgree (i) (hi : c i=true) : signedColourMarks c v i = Z i := by
    simp only [signedColourMarks,dif_pos hi]
    exact hv ⟨i,hi⟩
  simp_rw [signed_colour_placement_congr c w' _ Z hAgree]
  refine ⟨fun i => Finset.sum_nonneg (fun t _ => by split_ifs <;> simp [hw]),?_,?_⟩
  · intro i
    constructor
    · apply Finset.sum_nonneg
      intro t _
      split_ifs <;> simp [(hw' t).1]
    · refine (signed_colour_placement_le c w' Z (fun t => (hw' t).1) i).trans ?_
      apply Finset.sum_le_sum
      intro t _
      split_ifs <;> simp [(hw' t).2]
  · intro i hi
    unfold signedColourPlacement
    apply Finset.sum_eq_zero
    intro t _
    split_ifs with h
    · have hc : c i=true := by
        rw [←h.1]
        exact h.2 _ (Finset.mem_image_of_mem t (Finset.mem_univ 0))
      have hexc : i∈exc := by by_contra hh; exact hi ⟨hc,hh⟩
      exact hzero t (h.1.symm ▸ hexc)
    · rfl

end ChaosF.S7

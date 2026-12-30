module

public import RieszChaos.ProofsB.Cut.SwcMarginal

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- Restrict an independent sample to a finite subset of its marks. -/
theorem cut_swc_preserving_restrict {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    (S : Finset (Fin N)) :
    MeasurePreserving S.restrict (Measure.pi fun _ : Fin N => μ)
      (Measure.pi fun _ : ↥S => μ) := by
  classical
  let p (k : Fin N) := k ∈ S
  let e : Config N ≃ᵐ ((↥S → Phase) × ({k // ¬ p k} → Phase)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Phase) p
  letI : Fintype {k // ¬ p k} := Subtype.fintype _
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) p
  have hF : Subtype.fintype p = Finset.Subtype.fintype S := Subsingleton.elim _ _
  rw [hF] at he
  exact (measurePreserving_fst (ν := Measure.pi fun _ : {k // ¬ p k} => μ)).comp he

set_option maxHeartbeats 400000 in
/-- Conditional integration over the complement of the frozen marks. The
conditional expectation is expressed using a full independent configuration
because only its complement coordinates enter after the update. -/
theorem cut_swc_freeze_lintegral {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    (S : Finset (Fin N)) {A G B : Config N → ℝ≥0∞}
    (hA : Measurable A) (hG : Measurable G) (hB : Measurable B)
    (hGfix : ∀ (Z : Config N) (w : ↥S → Phase), G (Function.updateFinset Z S w) = G Z)
    (hBfix : ∀ (Z : Config N) (w : ↥S → Phase), B (Function.updateFinset Z S w) = B Z)
    (hrow : ∀ Z,
      (∫⁻ W : Config N, A (Function.updateFinset Z S (S.restrict W))
        ∂(Measure.pi fun _ : Fin N => μ)) ≤ B Z) :
    (∫⁻ Z, G Z * A Z ∂(Measure.pi fun _ : Fin N => μ)) ≤
      ∫⁻ Z, G Z * B Z ∂(Measure.pi fun _ : Fin N => μ) := by
  classical
  refine lintegral_le_of_lmarginal_le (μ := fun _ : Fin N => μ) S (hG.mul hA) (hG.mul hB) ?_
  intro Z
  unfold lmarginal
  simp only [hGfix, hBfix]
  have hm : Measurable (fun w : ↥S → Phase => A (Function.updateFinset Z S w)) :=
    hA.comp measurable_updateFinset
  rw [lintegral_const_mul _ hm, lintegral_const, measure_univ, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  exact ((cut_swc_preserving_restrict S).lintegral_comp hm).symm.le.trans (hrow Z)

end RieszChaos.ProofsB

module

public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set
open scoped ENNReal

/-- Put the paired coordinates and the complement back into the original
finite product. -/
noncomputable def pairSliceEquiv {I J Ω : Type*} [MeasurableSpace Ω]
    (f : J ⊕ J ↪ I) [DecidablePred (· ∈ range f)] :
    ((J → Ω × Ω) × ({i : I // i ∉ range f} → Ω)) ≃ᵐ (I → Ω) := by
  let e : J ⊕ J ≃ range f := Equiv.ofInjective f f.injective
  let E₁ := MeasurableEquiv.arrowProdEquivProdArrow Ω Ω J
  let E₂ := (MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ J => Ω)).symm
  let E₃ := MeasurableEquiv.piCongrLeft (fun _ : range f => Ω) e
  let E₄ := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => Ω) (· ∈ range f)).symm
  exact ((E₁.trans E₂ |>.trans E₃).prodCongr (MeasurableEquiv.refl _)).trans E₄

theorem pairSliceEquiv_apply_pair {I J Ω : Type*} [MeasurableSpace Ω]
    (f : J ⊕ J ↪ I) [DecidablePred (· ∈ range f)]
    (ω : J → Ω × Ω) (y : {i : I // i ∉ range f} → Ω) (j : J ⊕ J) :
    pairSliceEquiv f (ω,y) (f j) = Sum.elim (fun k => (ω k).1) (fun k => (ω k).2) j := by
  let e : J ⊕ J ≃ range f := Equiv.ofInjective f f.injective
  have hj : f j ∈ range f := ⟨j,rfl⟩
  simp only [pairSliceEquiv,MeasurableEquiv.trans_apply,
    MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,dif_pos hj]
  change MeasurableEquiv.piCongrLeft (fun _ : range f => Ω) e _ (e j) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases j <;> rfl

theorem pairSliceEquiv_apply_other {I J Ω : Type*} [MeasurableSpace Ω]
    (f : J ⊕ J ↪ I) [DecidablePred (· ∈ range f)]
    (ω : J → Ω × Ω) (y : {i : I // i ∉ range f} → Ω)
    (i : I) (hi : i ∉ range f) : pairSliceEquiv f (ω,y) i = y ⟨i,hi⟩ := by
  simp only [pairSliceEquiv,MeasurableEquiv.trans_apply,
    MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,dif_neg hi]
  rfl

theorem pairSliceEquiv_measure {I J Ω : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace Ω] (f : J ⊕ J ↪ I) [DecidablePred (· ∈ range f)] (μ : I → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (pairSliceEquiv (Ω := Ω) f)
      ((Measure.pi fun j => (μ (f (.inl j))).prod (μ (f (.inr j)))).prod
        (Measure.pi fun i : {i : I // i ∉ range f} => μ i)) (Measure.pi μ) := by
  classical
  let e : J ⊕ J ≃ range f := Equiv.ofInjective f f.injective
  have h₁ := measurePreserving_arrowProdEquivProdArrow Ω Ω J
    (fun j => μ (f (.inl j))) (fun j => μ (f (.inr j)))
  have h₂ := measurePreserving_sumPiEquivProdPi_symm (X := fun _ => Ω) (fun j => μ (f j))
  let _ : Fintype (range f) := Subtype.fintype _
  have h₃ := measurePreserving_piCongrLeft (α := fun _ => Ω) (fun j : range f => μ j.1) e
  have h₄ := (measurePreserving_piEquivPiSubtypeProd μ (· ∈ range f)).symm
  exact h₄.comp ((h₃.comp (h₂.comp h₁)).prod (MeasurePreserving.id _))

/-- Integrate a uniform exceptional-probability bound over the coordinates
not used by a matching. The event need only be measurable in the full array. -/
theorem pairSlice_bound {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    (f : J ⊕ J ↪ I) [DecidablePred (· ∈ range f)] (μ : I → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Set (I → Ω)) (hA : MeasurableSet A) (b : ℝ≥0∞)
    (h : ∀ y : {i : I // i ∉ range f} → Ω,
      (Measure.pi fun j => (μ (f (.inl j))).prod (μ (f (.inr j))))
        ((fun ω => pairSliceEquiv f (ω,y)) ⁻¹' A) ≤ b) :
    Measure.pi μ A ≤ b := by
  classical
  let E := pairSliceEquiv (Ω := Ω) f
  let μ₁ := Measure.pi fun j => (μ (f (.inl j))).prod (μ (f (.inr j)))
  let μ₂ := Measure.pi fun i : {i : I // i ∉ range f} => μ i
  have hE := pairSliceEquiv_measure f μ
  rw [← hE.measure_preimage hA.nullMeasurableSet]
  rw [Measure.prod_apply_symm (hA.preimage E.measurable)]
  refine (lintegral_mono h).trans_eq ?_
  simp

end ChaosF.S7

module

public import ChaosF.Section7.Proofs.SignedRootMean

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

/-- Integrate a chosen source coordinate while keeping every other
mark fixed. This also allows a modified leaf cost whose constants
depend on two distinct fixed centres. -/
theorem signed_integrate_leaf {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ} (j : Fin (m+1))
    (f : (Fin (m+1) → α) → ℝ≥0∞) (hf : Measurable f)
    (g : (Fin m → α) → ℝ≥0∞) (hg : Measurable g) (C : ℝ≥0∞)
    (h : ∀ Z : Fin m → α, (∫⁻ z, f (Fin.insertNth j z Z) ∂μ) ≤ C*g Z) :
    (∫⁻ Z, f Z ∂(Measure.pi fun _ : Fin (m+1) => μ)) ≤
      C*(∫⁻ Z, g Z ∂(Measure.pi fun _ : Fin m => μ)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => α) j).symm
  let ν := Measure.pi fun _ : Fin m => μ
  have hmp : MeasurePreserving e (μ.prod ν) (Measure.pi fun _ : Fin (m+1) => μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) j).symm _
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding f]
  change (∫⁻ p, (f ∘ e) p ∂μ.prod ν) ≤ _
  rw [lintegral_prod_symm _ (hf.comp e.measurable).aemeasurable]
  exact (lintegral_mono h).trans_eq (lintegral_const_mul _ hg)

/-- A pairwise cost kernel with a one-mark conditional integral bound
keeps that bound when multiplied by a nonnegative factor on the
remaining marks. -/
theorem signed_integrate_weighted_leaf {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ} (j : Fin (m+1))
    (f : (Fin (m+1) → α) → ℝ≥0∞) (hf : Measurable f)
    (g : (Fin m → α) → ℝ≥0∞) (hg : Measurable g)
    (H : (Fin m → α) → α → ℝ≥0∞) (hH : ∀ Z, Measurable (H Z)) (C : ℝ≥0∞)
    (hfactor : ∀ z Z, f (Fin.insertNth j z Z) ≤ g Z*H Z z)
    (hmean : ∀ Z, (∫⁻ z, H Z z ∂μ) ≤ C) :
    (∫⁻ Z, f Z ∂(Measure.pi fun _ : Fin (m+1) => μ)) ≤
      C*(∫⁻ Z, g Z ∂(Measure.pi fun _ : Fin m => μ)) := by
  apply signed_integrate_leaf μ j f hf g hg C
  intro Z
  refine (lintegral_mono (fun z => hfactor z Z)).trans ?_
  rw [lintegral_const_mul _ (hH Z),mul_comm C]
  gcongr
  exact hmean Z

end ChaosF.S7

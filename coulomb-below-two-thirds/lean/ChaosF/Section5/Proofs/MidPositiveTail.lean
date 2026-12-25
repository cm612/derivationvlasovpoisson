module
public import RepulsiveChaos.Infra.Product.P5

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- Relative-mean nonnegative fibre test. The mean need not be
small: sample-only capping permits a threshold 2 mean + extra.
This is the form needed on central shells. -/
theorem mid_positive_relative_tail {α : Type} [MeasurableSpace α] {N : ℕ}
    (μ : Fin N→Measure α) [∀ i,IsProbabilityMeasure (μ i)]
    (X : Fin N→α→ℝ) (v t : ℝ) (hv : 0<v) (hX : ∀ i,Integrable (X i) (μ i) ∧ ∀ x,0≤X i x) :
    (Measure.pi μ) {Z : Fin N→α | (∀ i,X i (Z i)≤v) ∧
      2*(∑ i,∫ x,X i x ∂(μ i))+t≤∑ i,X i (Z i)}≤ENNReal.ofReal (Real.exp (-t/v)) := by
  let ell := v⁻¹
  let L := 2*(∑ i,∫ x,X i x ∂(μ i))+t
  have hsub : {Z : Fin N→α | (∀ i,X i (Z i)≤v) ∧ L≤∑ i,X i (Z i)}⊆
      {Z : Fin N→α | (∀ i,ell*X i (Z i)≤1) ∧ L≤∑ i,X i (Z i)} := by
    intro Z hZ
    exact ⟨fun i=>(mul_le_mul_of_nonneg_left (hZ.1 i) (inv_nonneg.mpr hv.le)).trans_eq (inv_mul_cancel₀ hv.ne'),hZ.2⟩
  refine (measure_mono hsub).trans ((RepulsiveChaos.nonnegative_polynomial_test μ X ell L (inv_nonneg.mpr hv.le) hX).trans_eq ?_)
  dsimp [ell,L]
  congr 2
  ring

end ChaosF.Proofs

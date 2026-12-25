module
public import ChaosF.Section5.Proofs.MidFibre
public import ChaosF.Section5.Proofs.MidPositiveTail

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal

/-- Signed sample-capped two-sided polynomial estimate on a fixed
finite fibre, without truncating its centring or variance. -/
theorem mid_signed_tail {α : Type} [MeasurableSpace α] {N : ℕ}
    (μ : Fin N→Measure α) [∀ i,IsProbabilityMeasure (μ i)]
    (X : Fin N→α→ℝ) (ell L : ℝ) (hell : 0≤ell)
    (hX : ∀ i,Integrable (X i) (μ i) ∧ Integrable (fun x=>(X i x)^2) (μ i) ∧ (∫ x,X i x ∂(μ i))=0) :
    (Measure.pi μ) {Z | (∀ i,|ell*X i (Z i)|≤1) ∧ L≤|∑ i,X i (Z i)|}≤
      2*ENNReal.ofReal (Real.exp (2*ell^2*(∑ i,∫ x,(X i x)^2 ∂(μ i))-ell*L)) := by
  let Y := fun i x=>-X i x
  have hY (i : Fin N) : Integrable (Y i) (μ i) ∧ Integrable (fun x=>(Y i x)^2) (μ i) ∧
      (∫ x,Y i x ∂(μ i))=0 := by
    have he : (fun x=>(Y i x)^2)=(fun x=>(X i x)^2) := funext fun x=>by unfold Y; ring
    exact ⟨(hX i).1.neg,by rw [he]; exact (hX i).2.1,by unfold Y; rw [integral_neg,(hX i).2.2,neg_zero]⟩
  let E₁ := {Z : Fin N→α | (∀ i,|ell*X i (Z i)|≤1) ∧ L≤∑ i,X i (Z i)}
  let E₂ := {Z : Fin N→α | (∀ i,|ell*Y i (Z i)|≤1) ∧ L≤∑ i,Y i (Z i)}
  have hsub : {Z : Fin N→α | (∀ i,|ell*X i (Z i)|≤1) ∧ L≤|∑ i,X i (Z i)|}⊆E₁∪E₂ := by
    intro Z hZ
    by_cases hh : 0≤∑ i,X i (Z i)
    · exact Or.inl ⟨hZ.1,by simpa [abs_of_nonneg hh] using hZ.2⟩
    · exact Or.inr ⟨fun i=>by simpa [Y,mul_neg] using hZ.1 i,
        by simpa [Y,Finset.sum_neg_distrib,abs_of_nonpos (le_of_not_ge hh)] using hZ.2⟩
  have hp₁ := RepulsiveChaos.signed_polynomial_test μ X ell L hell hX
  have hp₂ := RepulsiveChaos.signed_polynomial_test μ Y ell L hell hY
  have he (i : Fin N) (x : α) : (Y i x)^2=(X i x)^2 := by unfold Y; ring
  simp_rw [he] at hp₂
  exact (measure_mono hsub).trans ((measure_union_le E₁ E₂).trans ((add_le_add hp₁ hp₂).trans_eq (two_mul _).symm))

end ChaosF.Proofs

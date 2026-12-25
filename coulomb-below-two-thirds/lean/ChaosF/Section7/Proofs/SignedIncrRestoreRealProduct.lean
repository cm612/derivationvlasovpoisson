module

public import ChaosF.Section7.Proofs.SignedIncrRestoreRealIntegral

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

theorem signed_restore_real_product {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset ι) (f : ι → Ω → ℝ) (B : ι → ℝ)
    (hf : ∀ i∈S, ∀ x, 0 ≤ f i x) (hB : ∀ i∈S, 0 ≤ B i)
    (h : (∫⁻ x, ∏ i : {i // i∈S}, ENNReal.ofReal (f i x) ∂μ) ≤
      ∏ i : {i // i∈S}, ENNReal.ofReal (B i)) :
    (∫ x, ∏ i∈S,f i x ∂μ) ≤ ∏ i∈S,B i := by
  apply restore_real_integral_bound μ _ (fun x => Finset.prod_nonneg fun i hi => hf i hi x)
    _ (Finset.prod_nonneg hB)
  simp_rw [restore_ofReal_prod S _ (fun i hi => hf i hi _),
    restore_ofReal_prod S B hB, Finset.prod_subtype S (fun i => Iff.rfl)]
  exact h

end ChaosF.S7

module

public import ChaosF.Section7.Proofs.SignedIncrRestoreSixProduct

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

theorem restore_real_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (B : ℝ) (hB : 0 ≤ B)
    (h : (∫⁻ x,ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B) :
    (∫ x,f x ∂μ) ≤ B := by
  by_cases hi : Integrable f μ
  · apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rwa [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)]
  · simpa [integral_undef hi] using hB

theorem restore_ofReal_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈S, 0 ≤ f i) :
    ENNReal.ofReal (∏ i ∈ S,f i) = ∏ i ∈ S, ENNReal.ofReal (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,ENNReal.ofReal_mul (hf a (Finset.mem_insert_self _ _))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

end ChaosF.S7

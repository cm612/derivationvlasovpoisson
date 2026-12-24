module
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Mixed moments survive finite sums of nonnegative majorants; no
independence assumption is made on the random functions. -/
theorem initial_mixed_sum {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (L : Finset κ) (f : ι → κ → Ω → ℝ≥0∞) (r : ι → κ → ℝ≥0∞)
    (hf : ∀ i j, Measurable (f i j))
    (hm : ∀ p : ∀ i ∈ S, κ, (∀ i hi, p i hi ∈ L) →
      ∫⁻ x, ∏ i ∈ S.attach, f i.val (p i.val i.property) x ∂μ ≤
        ∏ i ∈ S.attach, r i.val (p i.val i.property)) :
    ∫⁻ x, ∏ i ∈ S, ∑ j ∈ L, f i j x ∂μ ≤ ∏ i ∈ S, ∑ j ∈ L, r i j := by
  classical
  simp_rw [Finset.prod_sum]
  rw [lintegral_finsetSum _ (fun p _ => Finset.measurable_prod _ fun i _ => hf _ _)]
  exact Finset.sum_le_sum fun p hp => hm p (Finset.mem_pi.mp hp)

end ChaosF.Proofs

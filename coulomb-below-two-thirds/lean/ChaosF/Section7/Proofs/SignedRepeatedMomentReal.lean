module

public import ChaosF.Section6.Proofs.CoarseTupleTest

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Convert an extended nonnegative mixed-moment bound to the real
mean required by the finite disjoint-tuple concentration test. -/
theorem signed_repeated_moment_real {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f)
    (G : ℝ) (hG : 0 ≤ G) (hcap : ∀ x, 0 ≤ f x ∧ f x ≤ G)
    (B : ℝ≥0∞) (hB : B ≠ ∞)
    (hm : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ B) :
    (∫ x, f x ∂μ) ≤ B.toReal := by
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable G
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hcap x).1]; exact (hcap x).2)
  have hi (x) : 0 ≤ f x := (hcap x).1
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hi)] at hm
  exact (ENNReal.ofReal_le_iff_le_toReal hB).mp hm

end ChaosF.S7

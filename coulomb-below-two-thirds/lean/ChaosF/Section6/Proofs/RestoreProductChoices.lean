module
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace ChaosF.S6
open MeasureTheory
open scoped ENNReal

/-- Bounds for all choices of one of two tests in each coordinate
give a bound for the product of their sums. -/
theorem restore_product_choices {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (G : ι → Bool → Ω → ℝ≥0∞)
    (hG : ∀ i b, Measurable (G i b)) (B : ι → ℝ≥0∞)
    (hB : ∀ b : ι → Bool, (∫⁻ x, ∏ i, G i (b i) x ∂μ) ≤ ∏ i, B i) :
    (∫⁻ x, ∏ i, (G i false x + G i true x) ∂μ) ≤ ∏ i, 2*B i := by
  classical
  have hbool : (Finset.univ : Finset Bool) = {false,true} := by ext b; cases b <;> simp
  have he (x : Ω) : (∏ i, (G i false x+G i true x)) =
      ∑ b : ι → Bool, ∏ i, G i (b i) x := by
    rw [←Fintype.prod_sum (fun (i : ι) (b : Bool) => G i b x)]
    apply Finset.prod_congr rfl
    intro i _
    simp [hbool,add_comm]
  simp_rw [he]
  have hm (b : ι → Bool) : Measurable (fun x => ∏ i, G i (b i) x) :=
    Finset.measurable_prod _ fun i _ => hG i (b i)
  rw [lintegral_finsetSum _ (fun b _ => hm b)]
  refine (Finset.sum_le_sum fun b _ => hB b).trans_eq ?_
  rw [←Fintype.prod_sum (fun i (_ : Bool) => B i)]
  apply Finset.prod_congr rfl
  intro i _
  simp [hbool,two_mul]

end ChaosF.S6

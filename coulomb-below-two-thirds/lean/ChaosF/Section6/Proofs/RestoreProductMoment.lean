module
public import ChaosF.Section6.Proofs.RestoreProductTonelli
public import ChaosF.Section6.Proofs.RestoreProductChoices
public import ChaosF.Section6.Proofs.RestorePriceAssembly

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory
open scoped ENNReal

/-- Assemble the product of nonnegative work quantities from pointwise
window bounds and conditional spatial products for all binary choices. -/
theorem restore_product_moment {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] (J : ι → Set ℝ) (hJ : ∀ i, MeasurableSet (J i))
    (f : ι → Ω → ℝ) (hfm : ∀ i, Measurable (f i)) (hf₀ : ∀ i x, 0 ≤ f i x)
    (G : ι → Bool → Ω × ℝ → ℝ≥0∞) (hG : ∀ i b, Measurable (G i b))
    (B : ι → ℝ≥0∞) (D : ι → ℝ) (hD : ∀ i, 0 ≤ D i)
    (hf : ∀ x i, ENNReal.ofReal (f i x) ≤ ∫⁻ t in J i, (G i false (x,t)+G i true (x,t)))
    (hB : ∀ (t : ι → ℝ), (∀ i, t i ∈ J i) → ∀ b : ι → Bool,
      (∫⁻ x, ∏ i, G i (b i) (x,t i) ∂μ) ≤ ∏ i, B i)
    (htime : ∀ i, (2*B i)*volume (J i) ≤ ENNReal.ofReal (D i)) :
    (∫ x, ∏ i, f i x ∂μ) ≤ ∏ i, D i := by
  classical
  apply restore_integral_of_lintegral_le μ (fun x => ∏ i, f i x)
    (Finset.measurable_prod _ fun i _ => hfm i)
    (fun x => Finset.prod_nonneg fun i _ => hf₀ i x) (∏ i, D i)
    (Finset.prod_nonneg fun i _ => hD i)
  simp_rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hf₀ i _)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hD i)]
  refine (restore_product_tonelli μ J hJ (fun i x => ENNReal.ofReal (f i x))
    (fun i z => G i false z + G i true z) (fun i => (hG i false).add (hG i true))
    (fun i => 2*B i) hf ?_).trans (Finset.prod_le_prod fun i _ => htime i)
  intro t ht
  exact restore_product_choices μ (fun i b x => G i b (x,t i))
    (fun i b => (hG i b).comp (measurable_id.prodMk measurable_const)) B (hB t ht)

end ChaosF.S6

module

public import ChaosF.Section7.Proofs.SignedIncrRestoreProductParams

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Assemble the joint integral of six-test envelopes. The choice and
parameter integration remain independent of the offset measure. -/
theorem signed_restore_product_envelope {ι Ω T κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] [MeasurableSpace T] (ρ : Measure T) [SigmaFinite ρ]
    (μ : Measure Ω) [SigmaFinite μ] (J : ι → Set T) (hJ : ∀ i, MeasurableSet (J i))
    (f : ι → Ω → ℝ≥0∞) (G : ι → κ → Ω × T → ℝ≥0∞)
    (hG : ∀ i k, Measurable (G i k)) (B : ι → κ → ℝ≥0∞)
    (hf : ∀ (x : Ω) (i : ι), f i x ≤ ∑ k, ∫⁻ t in J i, G i k (x,t) ∂ρ)
    (hB : ∀ (b : ι → κ) (t : ι → T), (∀ i, t i ∈ J i) →
      (∫⁻ x, ∏ i, G i (b i) (x,t i) ∂μ) ≤ ∏ i, B i (b i)) :
    (∫⁻ x, ∏ i, f i x ∂μ) ≤ ∏ i, (∑ k, B i k) * ρ (J i) := by
  let Y (i : ι) (k : κ) (x : Ω) := ∫⁻ t in J i, G i k (x,t) ∂ρ
  have hY (i : ι) (k : κ) : Measurable (Y i k) :=
    (hG i k).lintegral_prod_right'
  have hf' : (∫⁻ x, ∏ i, f i x ∂μ) ≤ ∫⁻ x, ∏ i, ∑ k, Y i k x ∂μ :=
    lintegral_mono fun x => Finset.prod_le_prod (fun i _ => hf x i)
  refine hf'.trans ((signed_restore_product_choices μ Y hY (fun i k => B i k * ρ (J i)) ?_).trans_eq ?_)
  · intro b
    exact signed_restore_product_parameters ρ μ J hJ (fun i => Y i (b i)) (fun i => G i (b i))
      (fun i => hG i (b i)) (fun i => B i (b i)) (fun _ _ => le_rfl) (hB b)
  · simp only [Finset.sum_mul]

end ChaosF.S7

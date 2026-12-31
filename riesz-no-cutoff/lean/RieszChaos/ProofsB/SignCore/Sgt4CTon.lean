module

public import RieszChaos.ProofsB.Cut.TreeJoint

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- Exchange of the integral over a set of configurations with the integral over
offsets, when every offset gives the same bound. -/
theorem sgt4c_tonelli {X : Type*} [MeasurableSpace X] {ι : Type} [Fintype ι]
    (P : Measure X) [SigmaFinite P] {G : Set X} (hG : MeasurableSet G)
    (μ : ι → Measure ℝ) [∀ a, IsFiniteMeasure (μ a)]
    {Φ : X → (ι → ℝ) → ℝ≥0∞} (hΦ : Measurable (fun p : X × (ι → ℝ) => Φ p.1 p.2))
    {B : ℝ≥0∞} (hB : ∀ τ : ι → ℝ, (∫⁻ z in G, Φ z τ ∂P) ≤ B) :
    (∫⁻ z in G, ∫⁻ τ, Φ z τ ∂Measure.pi μ ∂P) ≤ Measure.pi μ univ * B := by
  have hswap : (∫⁻ z in G, ∫⁻ τ, Φ z τ ∂Measure.pi μ ∂P) =
      ∫⁻ τ, ∫⁻ z in G, Φ z τ ∂P ∂Measure.pi μ :=
    lintegral_lintegral_swap hΦ.aemeasurable
  rw [hswap]
  calc (∫⁻ τ, ∫⁻ z in G, Φ z τ ∂P ∂Measure.pi μ) ≤ ∫⁻ _τ, B ∂Measure.pi μ :=
        lintegral_mono fun τ => hB τ
    _ = Measure.pi μ univ * B := by rw [lintegral_const, mul_comm]

end RieszChaos.ProofsB

module
public import RepulsiveChaos.Restart.Variation.SignedBound

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical
open scoped ENNReal

/-- (VT5) Abstract conditional signed test (the P5 application of the paper). -/
theorem signed_colour_tail (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (g : Phase → Phase → Phase →L[ℝ] ℝ),
    Measurable (Function.uncurry g) → (∃ M : ℝ, ∀ z z', ‖g z z'‖ ≤ M) →
    (∀ z, (∫ z', g z z' ∂μ) = 0) →
    ∀ (I J S : Finset (Fin N)), Disjoint I J → ∀ (c : Config N → Fin N → Phase),
    (∀ Z Z' i, (∀ k ∈ I, Z k = Z' k) → c Z i = c Z' i) → Measurable (fun p : Config N × Fin N => c p.1 p.2) →
      (Measure.pi (fun _ : Fin N => μ))
        {Z | (∀ j ∈ J ∩ S, |∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)| ≤ spacingD N*(N:ℝ)^(-γ)) ∧
          (∑ i ∈ I ∩ S, ‖c Z i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (Z i) (Z i')) ≤
            (N:ℝ)^((1/6-δ/8)-γ)*(spacingD N)^2 ∧
          spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤
            |∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)|} ≤
        ENNReal.ofReal (Real.exp (-a*(N:ℝ)^((1/6-δ/8)+η))) := by
  obtain ⟨η, hη, N₀, hN₀⟩ := signed_fibre_bound δ hδ hδ' a γ ha hγ
  refine ⟨η, hη, N₀, fun N hN μ _ g hg hgb hcen I J S hdisj c hc hcm => ?_⟩
  exact fibre_principle μ I _
    (signed_event_measurable μ g hg hgb I J S c hcm (spacingD N*(N:ℝ)^(-γ))
      ((N:ℝ)^((1/6-δ/8)-γ)*(spacingD N)^2) (spacingD N*(N:ℝ)^((1/6-δ/8)-η)))
    _ (fun Y => hN₀ N hN μ g hg hgb hcen I J S hdisj c hc Y)

end RepulsiveChaos

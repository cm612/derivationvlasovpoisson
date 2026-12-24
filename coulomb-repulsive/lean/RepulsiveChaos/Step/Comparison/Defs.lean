module
public import RepulsiveChaos.Step.Virial.Defs

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

noncomputable def stepSignedWork {N : ℕ} (χ : ℝ → ℝ) (s : PhysicalStep N)
    (S : Finset (Fin N)) : ℝ :=
  charge N * ∫ t in Icc s.a s.b,
    pairSum S (centredScore s.f (nearForce χ s.δ s.σ N) t) (physical s t)

noncomputable def stepReferenceWork {N : ℕ} (χ : ℝ → ℝ) (s : PhysicalStep N)
    (S : Finset (Fin N)) (back : Bool) : ℝ :=
  charge N * ∫ t in Icc s.a s.b,
    pairSum S (centredScore s.f (nearForce χ s.δ s.σ N) t) (refStep s back t)

noncomputable def stepAbsoluteError {N : ℕ} (χ : ℝ → ℝ) (s : PhysicalStep N)
    (S : Finset (Fin N)) (back : Bool) : ℝ :=
  charge N * ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
    ∫ t in Icc s.a s.b,
      |centredScore s.f (nearForce χ s.δ s.σ N) t (physical s t i) (physical s t j) -
       centredScore s.f (nearForce χ s.δ s.σ N) t (refStep s back t i) (refStep s back t j)|

/-- C5/C6/C8 actual step output; every part is produced by product-law tests
then F5 transfer, projected_virial V1 and geometry. Parameters fixed before
initial labels, in particular c₀,c₁ and component threshold sizeC before B. -/
def GeometricStepOutput {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    (C : ℝ) (K : ℕ) : Prop :=
  ((largeLabels s.tuning (physical s) s.a s.b).card:ℝ) ≤ C*likelihoodScale s.δ N ∧
  ((N-S.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale s.δ N ∧
  SmallStepGeometry s S C K ∧
  (∀ back, EdgePrices s S back C K) ∧
  (∀ back, ∀ i ∈ S, ∀ j, j ≠ i →
    (∃ t ∈ Icc s.a s.b, pairDist (refStep s back t) i j < stepSide s.tuning N/2) →
      sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j) ∧
  ∀ i, i ∉ largeLabels s.tuning (physical s) s.a s.b →
    let J := componentLabels (physical s) s.a s.b (stepSide s.tuning N) i
    (∫ t in Icc s.a s.b, ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k),
      physicalPairForce s.δ s.σ (physical s t) j k *
        (scatterS s.δ N + pairSpeed (physical s t) j k)) ≤
      C*logScale N^K*((scatterS s.δ N)^2+scatterS s.δ N*spacingD N)

end RepulsiveChaos

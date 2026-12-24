module
public import RepulsiveChaos.Step.Virial.Defs
public import RepulsiveChaos.Step.Virial.Proofs

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- V1 (I:wbglobal): projected virial with entry times on actual paths.
F1–F3 give collision-free dynamics, integrability; every pair enters once.
Independent of k, time length and initial absolute velocity. -/
theorem projected_virial (δ σ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ Z : Config N, Z ∈ goodInitial δ σ →
    ∀ a b : ℝ, a ≤ b → ∀ k : ℕ, 1 ≤ k →
    ∀ entry : Fin N → ℝ, (∀ t ∈ Icc a b, (activeLabels entry t).card ≤ k) →
      physicalWeightedWork δ σ (fun t => particleFlow δ σ t Z) (activeLabels entry) a b ≤
        C*((k:ℝ)^3*scatterS δ N +
          k*physicalExterior δ σ (fun t => particleFlow δ σ t Z) (activeLabels entry) a b) := by
  exact projected_virial_proof δ σ hδ hδ' hσ hσ'

end RepulsiveChaos

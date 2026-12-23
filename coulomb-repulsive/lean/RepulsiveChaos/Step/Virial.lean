module
public import RepulsiveChaos.Step.Prices

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

noncomputable def activeLabels {N : ℕ} (entry : Fin N → ℝ) (t : ℝ) :
    Finset (Fin N) := Finset.univ.filter (fun i => entry i ≤ t)

noncomputable def physicalPairForce {N : ℕ} (δ σ : ℝ) (Z : Config N)
    (i j : Fin N) : ℝ :=
  charge N*‖coreForce (coreRadius δ N) σ ((Z i).1-(Z j).1)‖

noncomputable def physicalExterior {N : ℕ} (δ σ : ℝ) (γ : ℝ → Config N)
    (m : ℝ → Finset (Fin N)) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, ∑ i ∈ m t, ∑ j ∈ Finset.univ.filter (fun j => j ∉ m t),
    physicalPairForce δ σ (γ t) i j

noncomputable def physicalWeightedWork {N : ℕ} (δ σ : ℝ) (γ : ℝ → Config N)
    (m : ℝ → Finset (Fin N)) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
    physicalPairForce δ σ (γ t) i j *
      (1+pairSpeed (γ t) i j/scatterS δ N)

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
  sorry

end RepulsiveChaos

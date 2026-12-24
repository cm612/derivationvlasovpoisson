module
public import RepulsiveChaos.Step.Prices.Defs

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

end RepulsiveChaos

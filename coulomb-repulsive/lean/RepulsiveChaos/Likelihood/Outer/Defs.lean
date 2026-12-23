module

public import RepulsiveChaos.Likelihood.Outer.MiddleKernel

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

noncomputable def forceRow {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ)
    (t : ℝ) (Z : Config N) (i j : Fin N) : Pos :=
  if i = j then 0 else
    charge N • coreForce (coreRadius δ N) σ ((Z i).1-(Z j).1) -
      ((N:ℝ)-1)⁻¹ • E f t (Z i).1

noncomputable def middleGrad (χ : ℝ → ℝ) (δ σ : ℝ) (N : ℕ)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (t : ℝ) (z z' : Phase) : Pos :=
  gradient (fun v : Pos =>
    primitiveP f φ (middleForce χ δ σ N) N (avgTau δ N) t (z.1,v) z') z.2

noncomputable def tripleForceError {N : ℕ} (χ : ℝ → ℝ) (δ σ : ℝ)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    ∑ k ∈ Finset.univ.filter (fun k => k ≠ i),
      inner ℝ (middleGrad χ δ σ N f φ t (Z i) (Z j)) (forceRow δ σ f t Z i k)

end RepulsiveChaos

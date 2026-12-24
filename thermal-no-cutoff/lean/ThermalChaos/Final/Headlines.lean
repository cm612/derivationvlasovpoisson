module
public import ThermalChaos.Final.Assembly

/-! The three main theorems of the paper: `theo:main` (attraction), `prop:repulsion` (repulsion), `theo:paths`. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set ProbabilityTheory
open scoped ENNReal

/-- Theorem theo:main, uniform over all qualifying densities. -/
theorem attraction (g : Geometry) (hg : ValidGeometry g) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ,
      ∀ ρ, Equilibrium g .attract β Cρ ρ →
        ∀ N ≥ N₀, 2 ≤ N → AttractionConclusion g β T C α ρ N :=
  attraction_of_lemmas g hg β Cρ T hβ hCρ hT

/-- Repulsive entropy and marginal conclusion, with global existence only
    for distinct initial positions. -/
theorem repulsive_entropy (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ, Equilibrium g .repel β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N →
      (∀ Z : Config g N, distinct g (fun i => lift g (Z i)) → lifetime g .repel Z = ⊤) ∧
      (∀ t ≥ 0, klDiv (F g .repel β ρ N t) (Q g β ρ N) ≤ ENNReal.ofReal C) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ≥ 0,
        tvDist (marginal g hk (F g .repel β ρ N t)) (Q g β ρ k) / 2 ≤
          C * Real.sqrt ((k:ℝ)/N) :=
  repulsive_entropy_of_lemmas g hg β Cρ hβ hCρ

/-- Theorem theo:paths; finite-N exceptions retained exactly as in orders.
All failure events include death before or at T. Periodic metric, not lift distance. -/
theorem paths (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ,
      Equilibrium g s β Cρ ρ →
      (∀ N ≥ N₀, 2 ≤ N →
        initialLaw g β ρ N {Z | pathBad g s ρ T C Z} ≤
          ENNReal.ofReal (C*(N:ℝ)^(-α))) ∧
      ∀ N : ℕ, 2 ≤ N →
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          initialLaw g β ρ N {Z | closeBad g s T (δ/N) Z} ≤
            ENNReal.ofReal (C*(δ+(N:ℝ)⁻¹)^α)) ∧
        (∀ (i : Fin N) (b : ℝ), 0 < b →
          initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤
            ENNReal.ofReal (C*((N:ℝ)*b^2+(N:ℝ)^(-α)))) :=
  paths_of_lemmas g hg s β Cρ T hβ hCρ hT

end ThermalChaos

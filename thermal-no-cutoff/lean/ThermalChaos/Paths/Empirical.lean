module
public import ThermalChaos.Paths.Encounters

/-! Gate E2b, block T.  T8: empirical measure of paths and encounter corollaries (TeX L195-201). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- The path of particle `i` (continuous lift, `liveLift`; meaningful while alive). -/
noncomputable def livePath (g : Geometry) (s : Sign) {N : ℕ} (Z : Config g N) (i : Fin N) :
    ℝ → LiftPhase := fun t => liveLift g s t Z i

/-- The reference path started at the same initial lift (coupling at time `0`). -/
noncomputable def refPath (g : Geometry) (s : Sign) (ρ : Position g → ℝ) (z : Phase g) :
    ℝ → LiftPhase := fun t => referenceLift g s ρ t (lift g z)

/-- Sup distance of two paths on `[0,T]` in `ℝ≥0∞`: sum of position and velocity distances of the
lifts (a genuine supremum, no junk value for unbounded sets). -/
noncomputable def pathDist (T : ℝ) (γ γ' : ℝ → LiftPhase) : ℝ≥0∞ :=
  ⨆ t ∈ Icc 0 T, ENNReal.ofReal (‖(γ t).1 - (γ' t).1‖ + ‖(γ t).2 - (γ' t).2‖)

/-- Bounded-Lipschitz functionals on paths for the sup distance. -/
def PathBL (T L : ℝ) (Φ : (ℝ → LiftPhase) → ℝ) : Prop :=
  (∀ γ, |Φ γ| ≤ 1) ∧ ∀ γ γ', ENNReal.ofReal |Φ γ - Φ γ'| ≤ ENNReal.ofReal L * pathDist T γ γ'

/-- T8a (TeX L195-201): convergence in probability of the empirical measure of the trajectories to the
law of the reference characteristic `φ_t Z_1(0)`, tested against bounded Lipschitz functionals of the
continuous path (sup distance on `[0,T]`), uniformly in `ρ` and in the functional (with
fixed Lipschitz constant `L`).  The test functional is only evaluated on `{pathBad}ᶜ`-paths: the
event includes failure before `T` through the bound `P(pathBad) ≤ C N^{-α}`.
Proof route: `paths` (`eq:paths`) gives `q Σ_i sup_{t ≤ T} |Z_i - Z̄_i| ≤ C N^{-1/3}` outside an event
of probability `≤ C N^{-α}`, hence `|q Σ Φ(Z_i) - q Σ Φ(Z̄_i)| ≤ L C N^{-1/3}`; the `Φ(Z̄_i)` are
i.i.d. bounded (the reference paths of independent initial data), Chebyshev gives variance `≤ 1/N`.
Paths are continuous lifts (positions on the torus are the lifted ones, whose initial point is the
cell representative), the periodic distance only enters through `paths`.
Differences from the paper: weak convergence in probability is stated for the bounded-Lipschitz class
(which determines weak convergence of measures on the separable metric path space; passing to all
bounded continuous functionals is the standard portmanteau step and is not formalised here). -/
theorem empirical_paths (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T L : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) (hL : 0 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
      ∀ Φ : (ℝ → LiftPhase) → ℝ, PathBL T L Φ →
        AEStronglyMeasurable (fun z : Phase g => Φ (refPath g s ρ z)) (phaseLaw g β ρ) →
        initialLaw g β ρ N
          {Z | ε < |(q N * ∑ i, Φ (livePath g s Z i)) -
            ∫ z, Φ (refPath g s ρ z) ∂phaseLaw g β ρ|} ≤ ENNReal.ofReal ε := by
  sorry

/-- T8b (TeX L196-201 and L192-193): close encounters are improbable below the natural scales:
for every `ε > 0` there are `δ₀ > 0`, `η > 0`, `N₁` such that for all `N ≥ N₁`, `δ ≤ δ₀`, `b ≤ η N^{-1/2}`
and every `ρ`, `P(closeBad(δ/N)) ≤ ε` (whole system, distance `o(1/N)`) and `P(taggedBad(b)) ≤ ε`
(tagged particle, `o(N^{-1/2})`).  Consequence of the second and third clauses of `paths`
(`(δ + 1/N)^α ≤ ε` and `C(N b² + N^{-α}) ≤ ε`). -/
theorem no_close_encounters (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ η : ℝ, 0 < δ₀ ∧ 0 < η ∧ ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
        (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → initialLaw g β ρ N {Z | closeBad g s T (δ / N) Z} ≤
          ENNReal.ofReal ε) ∧
        (∀ (i : Fin N) (b : ℝ), 0 < b → b ≤ η * (N:ℝ)^(-(1/2 : ℝ)) →
          initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤ ENNReal.ofReal ε) := by
  sorry

end ThermalChaos

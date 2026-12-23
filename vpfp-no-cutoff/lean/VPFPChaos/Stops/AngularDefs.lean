module

public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The incoming test function: definitions and statement (`lem:angular`)

`VPFP-rev1.tex` L583-709. For a pair write `z = x₁ - x₂`, `u = v₁ - v₂`, `r = |z|`, and
`a = 2c/N`, `L = log N`, `r_* = 1/(N L)`, `d = r_* √L`, `p = 256`, `p' = 256/255`.
The operator of the relative motion is `𝒟 = u·∇_z + ε a z/r³ · ∇_u + 2σ Δ_u`.

The norm `‖·‖_*` of the paper is an `L^{p'}` norm on pairs of phase points with weight
`ŵ^{-1/(p-1)}`, `ŵ = ω(x₁) e^{λ(|v₁|² + |v₂|² - a/r)}`. For functions of `(z,u)` only, the integral in
`x₁` and `(v₁+v₂)/2` factors out (`|v₁|² + |v₂|² = 2|(v₁+v₂)/2|² + |u|²/2`), and what remains is
`starInt` below. The passage back to pairs is done where the lemma is used.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory
open scoped ENNReal

/-- The logarithm `L = log N`. -/
noncomputable def logN (N : ℕ) : ℝ := Real.log N

/-- The smallest distance `r_* = (N L)^{-1}` (L336). -/
noncomputable def rStar (N : ℕ) : ℝ := ((N : ℝ) * logN N)⁻¹

/-- `d = r_* √L` (L587). -/
noncomputable def dStar (N : ℕ) : ℝ := rStar N * Real.sqrt (logN N)

/-- The operator of the relative motion, `𝒟φ = u·∇_z φ + ε a (z/|z|³)·∇_u φ + 2σ Δ_u φ` (L588). -/
noncomputable def pairOp (ε a σ : ℝ) (φ : Pos → Pos → ℝ) (z u : Pos) : ℝ :=
  inner ℝ u (gradient (fun z' => φ z' u) z)
    + ε * a / ‖z‖ ^ 3 * inner ℝ z (gradient (fun u' => φ z u') u)
    + 2 * σ * Laplacian.laplacian (fun u' => φ z u') u

/-- The reduced weighted integral: `∫_{|z| ≥ r_*} ∫ |h(z,u)|^{p'} e^{(λ a/|z| - λ|u|²/2)/(p-1)} du dz`,
with `p = 256`, `p' = 256/255`. -/
noncomputable def starInt (N : ℕ) (a lam : ℝ) (h : Pos → Pos → ℝ) : ℝ≥0∞ :=
  ∫⁻ q in {q : Phase | rStar N ≤ ‖q.1‖},
    ENNReal.ofReal (|h q.1 q.2| ^ (256 / 255 : ℝ)
      * Real.exp ((lam * a / ‖q.1‖ - lam * ‖q.2‖ ^ 2 / 2) / 255))

/-- **Lemma `lem:angular`** (L596-603), in the relative variables. For every sign `ε`, all constants
`c, σ > 0`, `λ₀ > 0` with `2cλ₀ ≤ 1` and `0 < r₀ < 1/4`, there is `C`, and for every `M ≥ 1` there is
`N₀`, such that for `N ≥ N₀` there is `Φ`, smooth on `z ≠ 0`, with `0 ≤ Φ ≤ 1`, supported in
`|z| ≤ r₀`, whose three norms are `≤ C d²`, uniformly in `λ ∈ [λ₀/2, λ₀]`, and with
`Φ ≥ e^{-4M²}/2` at the first approach: `|z| = r_*`, `z·u ≤ 0`, `|u| ≤ 2M√L`. -/
def AngularStatement : Prop :=
  ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ c σ lam₀ r₀ : ℝ, 0 < c → 0 < σ → 0 < lam₀ → 2 * c * lam₀ ≤ 1 →
    0 < r₀ → r₀ < 1 / 4 →
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 1 ≤ M → ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∃ Φ : Pos → Pos → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Phase => Φ q.1 q.2) {q | q.1 ≠ 0} ∧
      (∀ z u, 0 ≤ Φ z u ∧ Φ z u ≤ 1) ∧
      (∀ z u, r₀ < ‖z‖ → Φ z u = 0) ∧
      (∀ lam ∈ Set.Icc (lam₀ / 2) lam₀,
        starInt N (2 * c / N) lam Φ ≤ ENNReal.ofReal ((C * dStar N ^ 2) ^ (256 / 255 : ℝ)) ∧
        starInt N (2 * c / N) lam (fun z u => max (pairOp ε (2 * c / N) σ Φ z u) 0) ≤
          ENNReal.ofReal ((C * dStar N ^ 2) ^ (256 / 255 : ℝ)) ∧
        starInt N (2 * c / N) lam (fun z u => ‖gradient (fun u' => Φ z u') u‖) ≤
          ENNReal.ofReal ((C * dStar N ^ 2) ^ (256 / 255 : ℝ))) ∧
      (∀ z u, ‖z‖ = rStar N → inner ℝ z u ≤ 0 → ‖u‖ ≤ 2 * M * Real.sqrt (logN N) →
        Real.exp (-4 * M ^ 2) / 2 ≤ Φ z u)

end VPFPChaos

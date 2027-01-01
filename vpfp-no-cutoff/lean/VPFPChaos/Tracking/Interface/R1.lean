module

public import VPFPChaos.Tracking.Statements
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Interface R1: averaging the force (`eq:sample`)

This file states the target of block R1 of `VPFP-tracking.tex` (L608-655): for a
mollifier `φ`, a configuration `X` of particle positions, a configuration `Y` of
reference positions, a field `E` and a probability measure `ρ` on `ℝ³` with
Lipschitz constant and mollified-defect bounded by `D`, the particle forces
`F_i` approximate `E(Y_i)` in the normalised `ℓ_N^p` norm up to
`‖X-Y‖_{ℓ_N^p} + ℬ_p`, where `ℬ_p` is the sum of the `L²` norm of
`K*φ_ℓ*(μ_Y-ρ)`, `ℓ(1+U(X)+U(Y))^{1/p}` and `‖Λ‖_{ℓ_N^p}`.  The objects
`r_i`, `U`, `Λ`, `ℬ_p` are those of the paper, with `ℓ = N^{-1/3}`.

The file only defines the target as `def … : Prop`; there are no proofs.
Main declarations: `trkR1IsMollifier`, `trkR1Radius`, `trkR1U`, `trkR1Lambda`,
`trkR1ConvK`, `trkR1Ka`, `trkR1ConvMeasure`, `trkR1L2Norm`, `trkR1B`,
`trkR1Sample`, `trkR1All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

/-- `ℓ = N^{-1/3}` (the typical inter-particle distance). -/
noncomputable def trkR1Ell (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- `L = log(e + N)` (the logarithmic scale of the paper). -/
noncomputable def trkR1LogN (N : ℕ) : ℝ := Real.log (Real.exp 1 + N)

/-- `a = (L²/N)^{1/3}` (the mollification scale of Section 2). -/
noncomputable def trkR1LittleA (N : ℕ) : ℝ :=
  ((trkR1LogN N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)

/-- A mollifier as in Section 2: smooth, radial, nonnegative, a probability density
supported in `B_{1/2}`. -/
def trkR1IsMollifier (φ : Pos → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧ (∫ x, φ x = 1) ∧
    (∀ x, 1 / 2 < ‖x‖ → φ x = 0) ∧ (∃ f : ℝ → ℝ, ∀ x, φ x = f ‖x‖)

/-- `φ_a = a^{-3} φ(·/a)`. -/
noncomputable def trkR1Mollify (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  (a ^ 3)⁻¹ * φ (a⁻¹ • x)

/-- `K * φ_ℓ`, evaluated at `x`. -/
noncomputable def trkR1ConvK (φ : Pos → ℝ) (ℓ : ℝ) (x : Pos) : Pos :=
  ∫ y, trkR1Mollify φ ℓ y • kC (x - y)

/-- `K_a = K * φ_a * φ_a`, evaluated at `x`. -/
noncomputable def trkR1Ka (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  ∫ y, trkR1Mollify φ a y • trkR1ConvK φ a (x - y)

/-- The convolution `F * μ` of a vector field with a measure on `ℝ³`. -/
noncomputable def trkR1ConvMeasure (F : Pos → Pos) (ρ : Measure Pos) (x : Pos) : Pos :=
  ∫ y, F (x - y) ∂ρ

/-- The empirical average `N⁻¹ ∑_i F(x - X_i)`. -/
noncomputable def trkR1EmpAvg (F : Pos → Pos) (N : ℕ) (X : Fin N → Pos) (x : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ i, F (x - X i)

/-- The radii `r_i = max{ℓ, sup_{μ_X(B(z,h)) > M h³} (h - |x_i - z|/4)}`. -/
noncomputable def trkR1Radius (M ℓ : ℝ) (N : ℕ) (X : Fin N → Pos) (i : Fin N) : ℝ :=
  max ℓ (sSup { r : ℝ | ∃ (z : Pos) (h : ℝ), 0 < h ∧
      (N : ℝ)⁻¹ * ((Finset.univ.filter fun j => ‖X j - z‖ < h).card : ℝ) > M * h ^ 3 ∧
      r = h - ‖X i - z‖ / 4 })

/-- `U(X) = N⁻¹ ∑_i (r_i/ℓ)^6`. -/
noncomputable def trkR1U (M ℓ : ℝ) (N : ℕ) (X : Fin N → Pos) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, (trkR1Radius M ℓ N X i / ℓ) ^ 6

/-- `Λ_i = N⁻¹ ∑_{j≠i} 1_{|x_i-x_j|<ℓ} |x_i-x_j|⁻²`, with the value `∞` at a collision
(the estimate is applied on the collision-free good event). -/
noncomputable def trkR1Lambda (ℓ : ℝ) (N : ℕ) (X : Fin N → Pos) (i : Fin N) : ℝ≥0∞ :=
  (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i,
    if ‖X i - X j‖ < ℓ then
      if X i = X j then ⊤ else ENNReal.ofReal ((‖X i - X j‖ ^ 2)⁻¹)
    else 0

/-- The `L²` norm of a vector field on `ℝ³`, in `[0,∞]`. -/
noncomputable def trkR1L2Norm (F : Pos → Pos) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ 2) ∂volume) ^ (1 / 2 : ℝ)

/-- The field `I = K * φ_ℓ * (μ_Y - ρ)`. -/
noncomputable def trkR1I (φ : Pos → ℝ) (N : ℕ) (Y : Fin N → Pos) (ρ : Measure Pos)
    (x : Pos) : Pos :=
  trkR1EmpAvg (trkR1ConvK φ (trkR1Ell N)) N Y x
    - trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x

/-- The quantity `ℬ_p = ‖I‖₂ + ℓ(1+U(X)+U(Y))^{1/p} + ‖Λ‖_{ℓ_N^p}`. -/
noncomputable def trkR1B (φ : Pos → ℝ) (M p : ℝ) (N : ℕ) (X Y : Fin N → Pos)
    (ρ : Measure Pos) : ℝ≥0∞ :=
  trkR1L2Norm (trkR1I φ N Y ρ)
    + ENNReal.ofReal (trkR1Ell N * (1 + trkR1U M (trkR1Ell N) N X
        + trkR1U M (trkR1Ell N) N Y) ^ (1 / p))
    + avgNorm p (fun i => trkR1Lambda (trkR1Ell N) N X i)

/-- **R1 target (`eq:sample`).** For a mollifier `φ`, a positive threshold `M`, an
exponent `1 < p < 3/2` and a constant `D ≥ 0`, there is `C > 0` such that for all
`N ≥ 1`, all configurations `X, Y`, all fields `E : ℝ³ → ℝ³` and probability measures
`ρ` on `ℝ³`, with Lipschitz constant at most `D` and
`‖K*φ_ℓ*ρ - E‖_∞ ≤ D ℓ`, the deterministic inequality
`‖(F_i - E(Y_i))_i‖_{ℓ_N^p} ≤ C (‖X - Y‖_{ℓ_N^p} + ℬ_p)` holds. -/
def trkR1Sample : Prop :=
  ∀ (φ : Pos → ℝ), trkR1IsMollifier φ →
    ∀ (M : ℝ), 0 < M →
    ∀ (p D : ℝ), 1 < p → p < 3 / 2 → 0 ≤ D →
      ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
        ∀ (X Y : Fin N → Pos) (E : Pos → Pos) (ρ : Measure Pos),
          IsProbabilityMeasure ρ →
          (∀ x y, ‖E x - E y‖ ≤ D * ‖x - y‖) →
          (∀ x, ‖trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x - E x‖ ≤ D * trkR1Ell N) →
          avgNorm p (fun i => ENNReal.ofReal
              ‖forceC N (fun j => (X j, (0 : Pos))) i - E (Y i)‖) ≤
            ENNReal.ofReal C *
              (avgNorm p (fun i => ENNReal.ofReal ‖X i - Y i‖)
                + trkR1B φ M p N X Y ρ)

/-- The exported bundle of block R1. -/
def trkR1All : Prop := trkR1Sample

end VPFPChaos.Tracking.Interface

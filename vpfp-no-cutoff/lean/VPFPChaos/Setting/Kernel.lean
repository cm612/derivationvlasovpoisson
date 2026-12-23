module

public import VPFPChaos.Setting.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The interaction: potential, kernel, constants

Decision C2 of `harness/DECISIONS.md`. The interaction of `VPFP-rev1.tex` (L81-94) is
`g(x) = ε c / |x|` on `ℝ³` (`ε = 1` repulsion, `ε = -1` attraction), and on the unit torus
the zero-mean solution of `-Δg = 4π ε c (δ₀ - 1)` with the same singular part. The force
kernel is `K = -∇g`.

`Interaction` bundles the geometry, the constants `c, σ > 0`, the sign `ε`, the potential `g`
and the kernel `K`. For the torus the conditions on `g` determine it (periodic, smooth off
`ℤ³`, singular part `ε c/|x|` with a smooth remainder near `0`, `Δg = 4π ε c` off `ℤ³`, mean
zero on the cell); existence of such a `g` is a separate late lemma (plan M5).

Default values: `g` and `K` are arbitrary functions on the singular set `geom.periods`, where
the conditions say nothing. This is harmless: a particle solution lives in the collision-free
set `𝒪`, where the arguments of `K` avoid `geom.periods` (`Particles.lean`), and the
Lebesgue-null singular set is never seen by the integrals of the limit equation.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory

/-- The data of the interaction (decision C2). -/
structure Interaction where
  /-- Whole space or torus. -/
  geom : Geometry
  /-- Strength `c > 0` of the interaction. -/
  c : ℝ
  /-- Noise intensity `σ > 0` (the diffusion `√(2σ) dB` in eq:sde). -/
  σ : ℝ
  /-- Sign `ε`: `ε = 1` for repulsion, `ε = -1` for attraction. -/
  ε : ℝ
  /-- The potential `g`, with `K = -∇g`. -/
  g : Pos → ℝ
  /-- The kernel `K` of eq:sde, `F_i(X) = (1/N) ∑_{j ≠ i} K(X_i - X_j)`. -/
  K : Pos → Pos
  c_pos : 0 < c
  σ_pos : 0 < σ
  ε_eq : ε = 1 ∨ ε = -1
  /-- `g` is smooth away from the singular set `periods` (`ℝ³`: `{0}`; torus: `ℤ³`). -/
  g_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g geom.periodsᶜ
  /-- On `ℝ³`, `g(x) = ε c / |x|`. -/
  g_whole : geom = .whole → ∀ x : Pos, x ≠ 0 → g x = ε * c / ‖x‖
  /-- On the torus, `g` is `ℤ³`-periodic. -/
  g_periodic : geom = .torus → ∀ x : Pos, ∀ y ∈ Geometry.lattice, g (x + y) = g x
  /-- On the torus, near `0`, `g - ε c / |x|` extends to a smooth function. -/
  g_singular : geom = .torus → ∃ r > 0, ∃ h : Pos → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) h (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball 0 r, x ≠ 0 → g x = ε * c / ‖x‖ + h x
  /-- On the torus, `-Δg = 4π ε c (δ₀ - 1)`, that is `Δg = 4π ε c` off `ℤ³`. -/
  g_laplacian : geom = .torus → ∀ x ∉ Geometry.lattice,
    Laplacian.laplacian g x = 4 * Real.pi * ε * c
  /-- On the torus, `g` is integrable on the cell and has zero mean there. -/
  g_mean : geom = .torus →
    IntegrableOn g (Geometry.cell .torus) volume ∧ ∫ x in Geometry.cell .torus, g x = 0
  /-- The kernel is the gradient `K = -∇g` off the singular set. -/
  K_eq : ∀ x ∉ geom.periods, K x = -gradient g x

end VPFPChaos

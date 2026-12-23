module

public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Basic setting: geometry, cells, configurations, admissible set

Realises decision C1 of `harness/DECISIONS.md` (geometry) and the definition of the
collision-free set `𝒪` of `VPFP-rev1.tex` (L81-88).

Positions are always in `Pos = ℝ³` and phase points are `(x, v) : Phase = Pos × Pos`, as in
Part A (`CoulombCutoff.Setting.PhaseSpace`). On the torus we work with lifted configurations:
the initial positions lie in the cell `[0,1)³`, and a function on the torus is a function on
`ℝ³` that is invariant under the translations by `ℤ³`.

Main declarations: `Geometry`, `Geometry.lattice`, `Geometry.periods`, `Geometry.cell`,
`Geometry.wrap`, `Geometry.domain`, `domainConfig`, `collisionFree`,
`IsPeriodicPhase`, `IsPeriodicConfig`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory

/-- The geometry of the position space: the whole space `𝒳 = ℝ³` or the unit torus
`𝒳 = 𝕋³`, the latter represented by its lift to `ℝ³` (decision C1). -/
inductive Geometry where
  /-- The whole space `ℝ³`. -/
  | whole : Geometry
  /-- The unit torus `𝕋³ = ℝ³ / ℤ³`, through lifted positions. -/
  | torus : Geometry
  deriving DecidableEq

namespace Geometry

/-- The lattice `ℤ³ ⊆ ℝ³`, the periods of the torus. -/
def lattice : Set Pos := {y | ∀ i, ∃ n : ℤ, y i = n}

/-- The periods of the position space. For `ℝ³` this is `{0}`; for the torus it is the
lattice `ℤ³`. Functions on the position space are invariant under translations by periods,
and two particles collide exactly when `x_i - x_j` lies in this set (`𝒪`, L81-88 of the
paper: `X_i ≠ X_j` on `ℝ³`, `X_i - X_j ∉ ℤ³` on the torus). -/
def periods : Geometry → Set Pos
  | whole => {0}
  | torus => lattice

/-- The fundamental cell: `ℝ³` for the whole space, `[0,1)³` for the torus (C1). -/
def cell : Geometry → Set Pos
  | whole => Set.univ
  | torus => {x | ∀ i, 0 ≤ x i ∧ x i < 1}

/-- The representative of a position in the cell: the identity on `ℝ³`, and the fractional
parts of the coordinates on the torus. Only used for `x` in the lifted setting, where it is
the identity on the cell (`Sanity.lean`). -/
noncomputable def wrap : Geometry → Pos → Pos
  | whole => id
  | torus => fun x => WithLp.toLp 2 (fun i => Int.fract (x i))

/-- The phase-space domain `Ω = cell × ℝ³`. Probability measures on the torus are measures
on `Phase` carried by `domain` (decision C1). -/
def domain (G : Geometry) : Set Phase := G.cell ×ˢ Set.univ

end Geometry

/-- Configurations whose positions all lie in the domain: the support of the initial laws
`f_in^{⊗N}`, and the carrier of the forward-equation measures on the torus. -/
def domainConfig (G : Geometry) (N : ℕ) : Set (Config N) :=
  Set.pi Set.univ fun _ => G.domain

/-- The collision-free set `𝒪 ⊆ Config N`: no two distinct particles at a singular
difference, that is `X_i ≠ X_j` (`x_i - x_j ∉ periods`). -/
def collisionFree (G : Geometry) (N : ℕ) : Set (Config N) :=
  {z | ∀ i j, i ≠ j → (z i).1 - (z j).1 ∉ G.periods}

/-- A function `φ : Phase → ℝ` is invariant under the periods in the position variable.
For the whole space this is trivial (the only period is `0`). -/
def IsPeriodicPhase (G : Geometry) (φ : Phase → ℝ) : Prop :=
  ∀ z : Phase, ∀ y ∈ G.periods, φ (z.1 + y, z.2) = φ z

/-- A function on configurations is invariant under the periods in the position of each
particle separately. For the whole space this is trivial. -/
def IsPeriodicConfig (G : Geometry) (N : ℕ) (ψ : Config N → ℝ) : Prop :=
  ∀ z : Config N, ∀ i : Fin N, ∀ y ∈ G.periods,
    ψ (Function.update z i ((z i).1 + y, (z i).2)) = ψ z

end VPFPChaos

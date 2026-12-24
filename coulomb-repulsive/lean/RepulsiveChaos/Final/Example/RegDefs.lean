module
public import RepulsiveChaos.Final.Example.JetDefs
public import RepulsiveChaos.Final.Example.Datum
/-! Regularity states of the solution.
Definitions of the plan `harness/blueprint/lean/ExampleSplit.lean` (regularity of the example), verbatim. -/

@[expose] public section
namespace RepulsiveChaos.ExampleSplit
open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-- The `T = 1`, `pad = 1/2` choice of window sits inside Part A's `[-1, T_A + 1] = [-1, 2]`
(`T_A = 1`).  All ladder statements are for times in `I2 = [-1, 2]`; the joint statements are on the open
interval `(-1, 2)`. -/
def I2 : Set ℝ := Icc (-1) 2

/-- The time-index types used for the families `t ↦ E_t`, `(s,t) ↦ φ_{s,t}` (both compact). -/
abbrev TI : Type := ↥(Icc (-1 : ℝ) 2)

/-- Standing hypotheses: `f` a classical repulsive solution with the example datum and `φ` its
characteristics (Part A: `exists_vlasovCharacteristic`). -/
structure ExSetup (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) : Prop where
  sol : CoulombCutoff.IsClassicalVPSolution 1 f
  datum : f 0 = exampleDensity
  char : CoulombCutoff.IsVlasovCharacteristic 1 f φ
  short : ∃ M : ℝ, CoulombCutoff.IsShortDatum (1/2) M 3 exampleDensity

/-- `MS f φ m` ("Mathlib-form regularity state at level `m`"): uniformly for `s,t ∈ [-1,2]`,
`E_t ∈ C^m` with `‖D^j E_t‖ ≤ C` (`j ≤ m`) and `φ_{s,t} ∈ C^m` with `‖D^j φ_{s,t}‖ ≤ C` (`1 ≤ j ≤ m`).
Part A supplies `MS f φ 2` (`vp_regularity_chain`); the ladder produces `MS f φ 3`, `MS f φ 4`. -/
def MS (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (m : ℕ) : Prop :=
  ∃ C : ℝ, ∀ t ∈ I2,
    (ContDiff ℝ m (E f t) ∧ ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (E f t) x‖ ≤ C) ∧
    ∀ s ∈ I2, ContDiff ℝ m (φ s t) ∧ ∀ j, 1 ≤ j → j ≤ m → ∀ z, ‖iteratedFDeriv ℝ j (φ s t) z‖ ≤ C

/-- Joint `C^k` regularity of `u` on `(-1,2) × Phase` with weighted bounds on all joint derivatives of
order `≤ k`, locally uniformly in `t ∈ (-1,2)`. -/
def JointW {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (c : ℝ) (k : ℕ)
    (u : ℝ → Phase → W) : Prop :=
  ContDiffOn ℝ k (fun p : ℝ × Phase => u p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) ∧
    ∀ a b : ℝ, -1 < a → b < 2 → ∃ C : ℝ, ∀ j ≤ k, ∀ t ∈ Icc a b, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Phase => u p.1 p.2) (t, z)‖ ≤ C * Real.exp (-c * ‖z‖)

/-- Joint `C^k` regularity of a field `a : ℝ → Pos → Pos` on `(-1,2) × Pos`, with bounded joint
derivatives locally uniformly in `t`. -/
def JointB {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℕ) (a : ℝ → Pos → W) : Prop :=
  ContDiffOn ℝ k (fun p : ℝ × Pos => a p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) ∧
    ∀ a' b : ℝ, -1 < a' → b < 2 → ∃ C : ℝ, ∀ j ≤ k, ∀ t ∈ Icc a' b, ∀ x : Pos,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => a p.1 p.2) (t, x)‖ ≤ C

/-- The weight inside the exponential: `s(z) = √(1 + ‖z.1‖² + ‖z.2‖²)`. -/
noncomputable def exS (z : Phase) : ℝ := Real.sqrt (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)

/-- The ladder state at level `m`. -/
def LS (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (m : ℕ) : Prop :=
  MS f φ m ∧ JetH unitW (1 / 2 : ℝ) m Pos (fun t : TI => E f t)

/-- Polynomially bounded joint regularity of a transport field `a`. -/
def JointP (k : ℕ) (a : ℝ → Phase → Phase) : Prop :=
  ContDiffOn ℝ k (fun p : ℝ × Phase => a p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) ∧
    ∀ a' b : ℝ, -1 < a' → b < 2 → ∃ (C : ℝ) (N : ℕ), ∀ j ≤ k, ∀ t ∈ Icc a' b, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Phase => a p.1 p.2) (t, z)‖ ≤ C * (1 + ‖z‖) ^ N

/-- `z`-regularity data of `u` of order `n` on `(-1,2)`: `u_t ∈ C^n`, all `D_z^j u` (`j ≤ n`) jointly continuous, weighted bounds. -/
def ZReg {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (n : ℕ) (c : ℝ) (u : ℝ → Phase → W) : Prop :=
  (∀ t ∈ Ioo (-1 : ℝ) 2, ContDiff ℝ n (u t)) ∧
    (∀ j ≤ n, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ j (u p.1) p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ)) ∧
    ∀ a b : ℝ, -1 < a → b < 2 → ∃ C : ℝ, ∀ j ≤ n, ∀ t ∈ Icc a b, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (u t) z‖ ≤ C * Real.exp (-c * ‖z‖)

end RepulsiveChaos.ExampleSplit

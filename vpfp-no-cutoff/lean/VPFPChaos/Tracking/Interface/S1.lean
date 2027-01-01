module

public import VPFPChaos.Tracking.Statements

/-!
# Interface S1: existence of solutions (`T0`) and compatibility with Part C

This file states the target of block S1 of `PLAN.md` (TeX lines 72--80 and 206--216)
as the proposition `trkS1All : Prop`.  Its first conjunct is the frozen headline
`ExistenceClaim` (`T0`): for every `ν ≥ 0`, almost every sample admits a global
collision-free solution `Z` of `eq:sde` on `[0,T]`, and every such solution has path laws.

The remaining conjuncts state the structural facts by which the definitions `kC`,
`forceC`, `IsSol` of `Statements.lean` are identified with a whole-space repulsive
`Interaction` of Part C (`geom = .whole`, `ε = 1`, `c = 1` for the full system and
`c = n/N` for an `n`-particle subsystem with the `1/N` force), the zero-initialised
Wiener compatibility of `IsSol` (whose velocity equation at `t = 0` contains
`√(2ν) • noiseAt w 0` and hence has no separate `Z 0 = z0` field), and the deterministic
`ν = 0` energy conservation and global existence.

There are no proofs in this interface file.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open VPFPChaos
open VPFPChaos.Tracking
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The `N`-particle energy of the paper (TeX lines 206--210):
`ℰ = N⁻¹ ∑ |V_i|² + 2 N⁻² ∑_{i<j} |X_i - X_j|⁻¹`. -/
noncomputable def trkS1_energy (N : ℕ) (z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(z i).2‖ ^ 2
    + 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), ‖(z i).1 - (z j).1‖⁻¹

/-- The zero noise path. -/
noncomputable def trkS1_zeroNoise (N : ℕ) : Noise N :=
  fun _ => ContinuousMap.const (α := ℝ≥0) (0 : Pos)

/-- For every `ν > 0` there is a whole-space repulsive `Interaction` with `c = 1`,
`σ = ν`, `ε = 1` and kernel `kC` (witnessed in Part C by `wholeInteraction 1 ν 1`). -/
def trkS1_interactionSpec : Prop :=
  ∀ (ν : ℝ) (_hν : 0 < ν), ∃ I : Interaction,
    I.geom = Geometry.whole ∧ I.c = 1 ∧ I.σ = ν ∧ I.ε = 1 ∧ I.K = kC

/-- `forceC N` is the Part C mean-field force for some whole-space interaction with
`c = 1`, `ε = 1`, `σ = ν > 0`. -/
def trkS1_forceC_eq : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (ν : ℝ) (_hν : 0 < ν), ∃ I : Interaction,
    I.geom = Geometry.whole ∧ I.c = 1 ∧ I.σ = ν ∧ I.ε = 1 ∧ I.K = kC ∧
      ∀ (z : Config N) (i : Fin N), forceC N z i = force I N z i

/-- For an `n`-particle subsystem with the `1/N` force factor, the frozen force
`N⁻¹ ∑_{j ≠ i} kC(X_i - X_j)` is the Part C force of the interaction with `c = n/N`
and kernel `K = (n/N) kC`: `(1/n)(n/N) kC = (1/N) kC`. -/
def trkS1_forceFactor_eq : Prop :=
  ∀ (N n : ℕ) (_hN : 0 < N) (_hn : 0 < n) (ν : ℝ) (_hν : 0 < ν),
    ∃ I : Interaction,
      I.geom = Geometry.whole ∧ I.c = (n : ℝ) / (N : ℝ) ∧ I.σ = ν ∧ I.ε = 1 ∧
        I.K = (fun x : Pos => ((n : ℝ) / (N : ℝ)) • kC x) ∧
        ∀ (z : Config n) (i : Fin n),
          ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, kC ((z i).1 - (z j).1))
            = force I n z i

/-- A Wiener measure gives almost surely `w(0) = 0`, so the noise term in the velocity
equation at time `0` is zero. -/
def trkS1_wienerZero : Prop :=
  ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W → ∀ᵐ w ∂W, noiseAt w 0 = 0

/-- On zero-initialised noises and for `ν > 0`, the frozen `IsSol` is exactly the Part C
`IsParticleSol` of a whole-space repulsive interaction with `c = 1`, `σ = ν`, `ε = 1`,
`K = kC`.  In particular the missing `Z 0 = z0` field of `IsSol` is recovered from the
position and velocity equations at `t = 0` using `noiseAt w 0 = 0`. -/
def trkS1_solEquiv : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (ν : ℝ) (_hν : 0 < ν), ∀ (T : ℝ≥0) (z0 : Config N)
    (w : Noise N) (Z : ℝ → Config N),
    (∀ i, noiseAt (w i) 0 = 0) →
    ∃ I : Interaction,
      I.geom = Geometry.whole ∧ I.c = 1 ∧ I.σ = ν ∧ I.ε = 1 ∧ I.K = kC ∧
        (IsSol ν (T : ℝ) z0 w Z ↔ IsParticleSol I w z0 T Z)

/-- For `ν = 0`, every `IsSol 0` trajectory conserves the energy `trkS1_energy`. -/
def trkS1_nuZeroEnergy : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (T : ℝ), 0 ≤ T → ∀ (z0 : Config N) (w : Noise N)
    (Z : ℝ → Config N), IsSol 0 T z0 w Z →
    ∀ t ∈ Icc (0 : ℝ) T, trkS1_energy N (Z t) = trkS1_energy N (Z 0)

/-- For `ν = 0`, every collision-free configuration has a global deterministic solution
on `[0,T]` (all `T ≥ 0`), obtained by energy conservation and continuation of the
associated ODE (`VPFPChaos.Infra.ODE.Continuation`). -/
def trkS1_nuZeroSol : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (T : ℝ), 0 ≤ T → ∀ (z0 : Config N),
    z0 ∈ collisionFree Geometry.whole N →
    ∃ Z : ℝ → Config N, IsSol 0 T z0 (trkS1_zeroNoise N) Z

/-- **Block S1.** `T0` (`ExistenceClaim`) together with the compatibility of `kC`,
`forceC`, `IsSol` with Part C's `Interaction` and the `ν = 0` energy/continuation facts. -/
def trkS1All : Prop :=
  ExistenceClaim ∧
    trkS1_interactionSpec ∧
    trkS1_forceC_eq ∧
    trkS1_forceFactor_eq ∧
    trkS1_wienerZero ∧
    trkS1_solEquiv ∧
    trkS1_nuZeroEnergy ∧
    trkS1_nuZeroSol

end VPFPChaos.Tracking.Interface

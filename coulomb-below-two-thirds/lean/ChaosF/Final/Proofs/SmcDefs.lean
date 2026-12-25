module

public import ChaosF.Final.Proofs.TagCore

/-! # Part F, `main_smooth_core` by coupling: the shared definitions (moved from `SmcStmt`, unchanged).

`smc_r N = exp(-p^2)` is the coupling radius; `smc_Core` the fields of `SmoothCore` minus `linear`; `smc_sep` the core data which keep
all pairs `>= r_N` on `[0,T]`; `smc_G` the coupling set for a force `K`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- `r_N = exp(-p^2)`. -/
noncomputable def smc_r (N : ℕ) : ℝ := Real.exp (-likelihoodScale N ^ 2)

/-- The fields of `SmoothCore`. -/
structure smc_Core (ζ : ℝ → ℝ) (β C₁ : ℝ) (N : ℕ) (K : Pos → Pos) : Prop where
  smooth : ContDiff ℝ ∞ K
  radial : ∃ k : ℝ → ℝ, (∀ r, 0 ≤ k r) ∧ ∀ x, K x = k ‖x‖ • x
  eq_core : ∀ x : Pos, smc_r N ≤ ‖x‖ → K x = coreForce ζ (coreRadius β N) x
  bounded : ∀ x : Pos, ‖K x‖ ≤ C₁ * coreRadius β N ^ (-2 : ℝ)

/-- Core trajectories which stay `r_N`-separated on `[0,T]`. -/
def smc_sep {N : ℕ} (ζ : ℝ → ℝ) (β T : ℝ) : Set (Config N) :=
  {Z | Z ∈ goodInitial ζ β ∧ ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc 0 T,
    smc_r N ≤ ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖}

/-- The coupling set. -/
def smc_G {N : ℕ} (ζ : ℝ → ℝ) (β T : ℝ) (K : Pos → Pos) : Set (Config N) :=
  smc_sep ζ β T ∩ General.goodInitial K

end ChaosF

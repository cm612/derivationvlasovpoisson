module

public import ChaosF.Setting.General
public import ChaosF.Setting.Scales
public import RepulsiveChaos.Likelihood.Identity

/-! # Part F, Section 2: definitions for `Section2/Likelihood.lean` -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set
open scoped ENNReal

export RepulsiveChaos (scoreSum markLaw)

/-- An event of confidence `a` under `μ`: measurable, with complement of measure `≤ C e^{-ap}`. -/
def SampleGood {N : ℕ} (a C : ℝ) (μ : Measure (Config N)) (G : Set (Config N)) : Prop :=
  MeasurableSet G ∧ μ Gᶜ ≤ ENNReal.ofReal (C * Real.exp (-a * likelihoodScale N))

namespace General

/-- `∑_i A_t(Z_i)·(F_i - E_t(X_i))`, `A_t = -∇_v log f_t`. -/
noncomputable def likelihoodRate {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i, inner ℝ (score f t (Z i)) (CoulombCutoff.particleForce K Z i - E f t (Z i).1)

/-- The first time in `[0,T]` at which `Λ_t` reaches the level `H`, and `T` if there is none (`σ_B` for `H = Bp`). -/
noncomputable def stopTime {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (T H : ℝ) (Z : Config N) : ℝ :=
  sInf ({T} ∪ {t ∈ Icc 0 T | H ≤ likelihood K f t Z})

end General

end ChaosF

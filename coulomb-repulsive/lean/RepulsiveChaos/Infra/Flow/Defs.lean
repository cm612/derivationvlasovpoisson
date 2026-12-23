module

public import RepulsiveChaos.Setting.Law
public import CoulombCutoff.Infra.Flow.Liouville

/-! Definitions of the singular and continued flow interfaces, unchanged from D2a. -/
@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open scoped ENNReal

def IsRegularTrajectory {N : ℕ} (ε σ η : ℝ) (Z : Config N)
    (γ : ℝ → Config N) : Prop :=
  γ 0 = Z ∧ ∀ t, HasDerivAt γ
    (CoulombCutoff.particleField (continuedForce ε σ η) (γ t)) t

noncomputable def regularFlow {N : ℕ} (ε σ η : ℝ) (t : ℝ) (Z : Config N) : Config N := by
  classical
  exact if h : ∃ γ, IsRegularTrajectory ε σ η Z γ then (Classical.choose h) t else Z

def collisionTube {N : ℕ} (ε σ η R m : ℝ) : Set (Config N) :=
  {Z | ‖Z‖ ≤ R ∧ ∃ t ∈ Icc (-m) m, ∃ i j : Fin N, i ≠ j ∧
    ‖(regularFlow ε σ η t Z i).1 - (regularFlow ε σ η t Z j).1‖ ≤ η}

noncomputable def etaSequence (δ : ℝ) (N n : ℕ) : ℝ :=
  min (coreRadius δ N) 1 / (2 : ℝ) ^ (n+1)

def safeWindow {N : ℕ} (δ σ : ℝ) (m n : ℕ) (Z : Config N) : Prop :=
  ∀ t ∈ Icc (-(m : ℝ)) (m : ℝ), ∀ i j : Fin N, i ≠ j →
    etaSequence δ N n <
      ‖(regularFlow (coreRadius δ N) σ (etaSequence δ N n) t Z i).1 -
        (regularFlow (coreRadius δ N) σ (etaSequence δ N n) t Z j).1‖

end RepulsiveChaos

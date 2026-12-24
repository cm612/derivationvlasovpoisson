module
public import ThermalChaos.Stop.WorkEst.Pointwise
public import ThermalChaos.Stop.WorkEst.Work

/-! Step B: `work_estimate_proof` (frozen statement `work_estimate`, `Stop/Work.lean`), obtained
from the pointwise bound `work_pointwise_proof` through `wk_work_estimate_of`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem work_estimate_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (workDensity g s) ≤
          ENNReal.ofReal (timeWeight C M A T * (N:ℝ)^2 * (q N)^3) :=
  wk_work_estimate_of g hg s β Cρ a hβ hCρ hrow A hA
    (work_pointwise_proof g hg s β Cρ a hβ hCρ hrow)

end ThermalChaos.StopProofs

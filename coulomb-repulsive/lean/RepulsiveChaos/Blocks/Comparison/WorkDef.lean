module
public import RepulsiveChaos.Blocks.Comparison.Defs

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal
variable {N : ℕ}

/-- (LW2-1) Unfolding: `largeStepWork χ ⟨δ,σ,tuning,f,φ,Z,a,a₂⟩ = ∫_{Icc a a₂} largeSlice χ b (a,a₂) t dt` for a block with `b.initial = Z`, etc. (`integral_const_mul`; `physical s t = particleFlow δ σ t Z`).  [~10 lines] -/
theorem largeStepWork_eq (χ : ℝ → ℝ) (b : PhysicalBlock N) (φ : ℝ → ℝ → Phase → Phase) (a a₂ : ℝ) :
    largeStepWork χ (⟨b.δ,b.σ,b.tuning,b.f,φ,b.initial,a,a₂⟩ : PhysicalStep N) = ∫ t in Icc a a₂, largeSlice χ b (a,a₂) t := by
  unfold largeStepWork largeSlice stepL stepComp physical
  rw [integral_const_mul]

end RepulsiveChaos.BlockTestSplit

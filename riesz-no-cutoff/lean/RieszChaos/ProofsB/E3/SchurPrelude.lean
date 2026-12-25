module

public import RieszChaos.ProofsB.E3.SchurAux
public import RieszChaos.ProofsB.E3.ContHelpers
public import RieszChaos.ProofsB.E3.CompKernelFacts
public import RieszChaos.ProofsB.ECM1KernelBounds
public import RieszChaos.ProofsB.ECM1GradBounds
public import RieszChaos.ProofsB.M2L2Minkowski

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma integrable_abs_of_lintegral_le {μ : Measure Phase} {g : Phase → ℝ}
    (hgcont : Continuous g) {L : ℝ} (hL0 : 0 ≤ L)
    (h : ∫⁻ w, ENNReal.ofReal |g w| ∂μ ≤ ENNReal.ofReal L) :
    Integrable g μ ∧ ∫ w, |g w| ∂μ ≤ L := by
  have hmeas : AEStronglyMeasurable g μ := hgcont.aestronglyMeasurable
  have hfin : HasFiniteIntegral g μ := by
    have hle : ∫⁻ w, ‖g w‖ₑ ∂μ ≤ ENNReal.ofReal L := by
      calc ∫⁻ w, ‖g w‖ₑ ∂μ = ∫⁻ w, ENNReal.ofReal |g w| ∂μ := by
            congr 1; funext w; exact Real.enorm_eq_ofReal_abs (g w)
        _ ≤ ENNReal.ofReal L := h
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hintg : Integrable g μ := ⟨hmeas, hfin⟩
  refine ⟨hintg, ?_⟩
  have hintabs : Integrable (fun w => |g w|) μ := by
    have := hintg.norm
    simpa [Real.norm_eq_abs] using this
  have heq := ofReal_integral_eq_lintegral_ofReal hintabs
    (Filter.Eventually.of_forall fun w => abs_nonneg (g w))
  have h2 : ENNReal.ofReal (∫ w, |g w| ∂μ) ≤ ENNReal.ofReal L := by
    rw [heq]; exact h
  exact (ENNReal.ofReal_le_ofReal_iff hL0).mp h2

lemma gradNormKernel_nonneg (Q : Phase → Phase → ℝ) (z w : Phase) :
    0 ≤ gradNormKernel Q z w := by
  dsimp [gradNormKernel]
  exact norm_nonneg _


end RieszChaos.ProofsB.E3

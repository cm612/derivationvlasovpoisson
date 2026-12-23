module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-!
# A pre-Brownian process on the path space `ℝ≥0 → ℝ`

The Kolmogorov extension theorem applied to the Gaussian projective family `projectiveFamily`
gives a probability measure on `ℝ≥0 → ℝ` under which the coordinate process is pre-Brownian,
i.e. has the finite-dimensional laws of Brownian motion. Its paths need not be continuous; the
continuous modification is built in `VPFPChaos/Infra/Wiener/Modification.lean`.
-/

@[expose] public section

namespace VPFPChaos.Wiener

open MeasureTheory ProbabilityTheory

open scoped NNReal
open ProbabilityTheory

/-- There is a probability measure on `ℝ≥0 → ℝ` whose coordinate process is pre-Brownian. -/
theorem exists_prebrownian : ∃ P : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure P ∧
    IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) P := by
  have hP := BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  refine ⟨projectiveLimit BrownianReal.projectiveFamily hP, inferInstance, ?_⟩
  refine ⟨fun I => ⟨?_, ?_⟩⟩
  · exact (Finset.measurable_restrict I).aemeasurable
  · exact isProjectiveLimit_projectiveLimit hP I

end VPFPChaos.Wiener

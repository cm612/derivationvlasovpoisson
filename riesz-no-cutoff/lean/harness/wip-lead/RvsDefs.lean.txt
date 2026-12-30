module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- The ambient space `V = ℝ^m` with its Euclidean inner product. -/
abbrev RvsV (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-- `rvsForm h S x = (1/2) (#S)⁻¹ Σ_{i∈S} Σ_{j∈S, j≠i} ⟪x i, h (x j)⟫`. -/
noncomputable def rvsForm {m N : ℕ} (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin N))
    (x : Fin N → RvsV m) : ℝ :=
  (1 / 2 : ℝ) * ((S.card : ℝ)⁻¹ *
    ∑ i ∈ S, ∑ j ∈ S.erase i, inner ℝ (x i) (h (x j)))

/-- `rvsQuad h y = (1/2) (⟪y, h y⟫ − tr h)`. -/
noncomputable def rvsQuad {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (y : RvsV m) : ℝ :=
  (1 / 2 : ℝ) * (inner ℝ y (h y) - LinearMap.trace ℝ (RvsV m) h.toLinearMap)

/-- `rvsM h = (1/2) (tr h − log det (1+h))`. -/
noncomputable def rvsM {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) : ℝ :=
  (1 / 2 : ℝ) * (LinearMap.trace ℝ (RvsV m) h.toLinearMap
    - Real.log (LinearMap.det ((1 + h : RvsV m →L[ℝ] RvsV m).toLinearMap)))

/-- Standard Gaussian on `V = ℝ^m`. -/
noncomputable abbrev rvsGamma (m : ℕ) : Measure (RvsV m) :=
  ProbabilityTheory.stdGaussian (RvsV m)

end RieszChaos.ProofsB

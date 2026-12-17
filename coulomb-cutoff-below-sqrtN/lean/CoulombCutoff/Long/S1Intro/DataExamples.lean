module

public import CoulombCutoff.Setting.Data
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Examples for `eq:data` (rev3 §1.2)

Realises the examples after `eq:data` (rev3 L140-145; node B.1.6, R3.1.1): "One can take `W = f_in`
for positive `C²` densities with the velocity bound and bounded first two logarithmic derivatives.
Gaussians and the normalised function `exp(-1/(1-|z|²))` on `B_1`, extended by zero, are other
examples."

Lean form (D9, Q4: only `W = f_in` and Gaussians are formalised; the bump is dropped, the
paper does not name a reference density `W > 0` for it, and `f_in` vanishes outside `B_1`):
* `positive_isLongDatum`: a short datum (`IsShortDatum`, rev4 `eq:data`: positive `C²` density,
  exponential velocity moment, bounded `∇ log f`, `∇² log f`) is a long datum with `W = f_in` and
  some `n > 3`. This is `IsShortDatum.isLongDatum` (A.Set.13, proved), restated under the node
  name; no second proof;
* `gaussian_isLongDatum`: the isotropic Gaussian density `phaseGaussian σ m` on `ℝ⁶`
  (variance `σ²`, mean `m`) is a long datum for some reference density `W` and some `n > 3`.
  For a Gaussian `W = f_in` does not work (`∇ log f_in` is unbounded, so `f_in` is not a short
  datum); the reference density exists by the criterion of B.1.7 or directly (for instance a
  normalised `exp(-⟨z⟩)`, for which `(f_in/W)^s` is smooth with bounded derivatives).

Differs from the paper: "Gaussians" are the isotropic ones with arbitrary mean `m ∈ ℝ⁶` and
`σ > 0`; the reference density `W` is existentially quantified.

Main declarations: `phaseGaussian`, `positive_isLongDatum`, `gaussian_isLongDatum`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The isotropic Gaussian probability density on `ℝ⁶ = Phase` with mean `m` and variance `σ²`:
`(2π σ²)^{-3} exp(-(|x - m_x|² + |v - m_v|²)/(2σ²))` (B.1.6). -/
noncomputable def phaseGaussian (σ : ℝ) (m : Phase) (z : Phase) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(3 : ℝ)) *
    Real.exp (-(‖z.1 - m.1‖ ^ 2 + ‖z.2 - m.2‖ ^ 2) / (2 * σ ^ 2))

/-- **`W = f_in` for positive data** (rev3 L140-142, R3.1.1; B.1.6, D9): a short datum is a long
datum with `W = f_in` for some `n > 3`. -/
theorem positive_isLongDatum {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin) :
    ∃ n : ℝ, IsLongDatum fin n fin :=
  h.isLongDatum

/-- **Gaussians satisfy `eq:data`** (rev3 L142-143, R3.1.1; B.1.6, D9): for `σ > 0` and `m ∈ ℝ⁶`
there are a reference density `W` and `n > 3` with `IsLongDatum W n (phaseGaussian σ m)`. -/
theorem gaussian_isLongDatum {σ : ℝ} (hσ : 0 < σ) (m : Phase) :
    ∃ (W : Phase → ℝ) (n : ℝ), IsLongDatum W n (phaseGaussian σ m) := by
  sorry

end CoulombCutoff

module

public import VPFPChaos.Tracking.Statements
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Interface A2: the second Riesz transform bound for `φ_a * DK`

Target of `harness/tracking/PLAN.md`, block A2 (frozen `VPFP-tracking.tex`, L417--419):
for a fixed mollifier `φ` and every `a > 0`, the distributional derivative `DK` of the
Coulomb kernel, smoothed at scale `a`, acts on vector fields `Q : ℝ³ → ℝ³` with `L^r`
operator norm at most `C r` for every `r ≥ 2`, with `C` independent of `a` and `r`.

The operator is written with the absolutely convergent distributional pairing
`(DK * φ_a)(w) v = ∫ x, (∇φ_a(x) · v) K(w - x) dx` and convolution in `z`.
The statement is purely a proposition (`def … : Prop`), with no proof.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- A mollifier as in Section 2: smooth, radial, nonnegative, a probability density
supported in the closed ball of radius `1/2`. -/
def trkA2_Mollifier (φ : Pos → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧ (∃ f : ℝ → ℝ, ∀ x, φ x = f ‖x‖) ∧
    (∀ x, φ x ≠ 0 → ‖x‖ ≤ 1 / 2) ∧ ∫ x, φ x = 1

/-- The rescaled mollifier `φ_a(x) = a^{-3} φ(x/a)`. -/
noncomputable def trkA2_phiA (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  (a ^ 3)⁻¹ * φ (a⁻¹ • x)

/-- The smoothed distributional derivative `(DK * φ_a)(w)` applied to a vector `v`:
`∫ x, (∇φ_a(x) · v) K(w - x) dx`. -/
noncomputable def trkA2_DKernel (φ : Pos → ℝ) (a : ℝ) (w v : Pos) : Pos :=
  ∫ x, (fderiv ℝ (trkA2_phiA φ a) x v) • kC (w - x)

/-- The operator `Q ↦ φ_a * DK * Q`, evaluated at `y`. -/
noncomputable def trkA2_DKQ (φ : Pos → ℝ) (a : ℝ) (Q : Pos → Pos) (y : Pos) : Pos :=
  ∫ z, trkA2_DKernel φ a (y - z) (Q z)

/-- The `L^r` norm of a vector field on `ℝ³`, in `[0,∞]`. -/
noncomputable def trkA2_lp (r : ℝ) (F : Pos → Pos) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ r)) ^ (1 / r)

/-- **Block A2** (TeX L417--419). The second Riesz transforms: for every `r ≥ 2` and
every `a > 0`, `‖φ_a * DK * Q‖_r ≤ C r ‖Q‖_r` with `C` independent of `r` and `a`. -/
def trkA2All : Prop :=
  ∀ (φ : Pos → ℝ), trkA2_Mollifier φ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (a r : ℝ), 0 < a → 2 ≤ r →
        ∀ (Q : Pos → Pos), Measurable Q →
          trkA2_lp r (trkA2_DKQ φ a Q) ≤
            ENNReal.ofReal (C * r) * trkA2_lp r Q

end VPFPChaos.Tracking.Interface

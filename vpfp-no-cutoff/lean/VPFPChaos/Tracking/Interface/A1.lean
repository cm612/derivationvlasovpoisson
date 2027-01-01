module

public import VPFPChaos.Tracking.Statements
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Interface A1: Newton's theorem for `φ_a * φ_a`

Target of `harness/tracking/PLAN.md`, block A1 (frozen `VPFP-tracking.tex`, L187--192 and
L635--639): for a fixed smooth radial probability density `φ` supported in `B_{1/2}` and
its rescaling `φ_a(x) = a^{-3} φ(x/a)`:

* `g = |·|^{-1} - |·|^{-1} * φ_a * φ_a ≥ 0` away from the origin;
* `A = K - K_a = -∇g`, where `K_a = K * φ_a * φ_a`;
* `|A(x)| ≤ |x|^{-2} 1_{|x| ≤ a}`;
* ball averages of `K` against `φ_a(· - c)` are multiples in `[0,1]` of the point force
  `K(x - c)`, and equal it for `|x - c| ≥ a / 2` (disjoint balls);
* the two-ball average of `K` against `φ_a(· - c)` and `φ_b(· - d)` is a multiple in
  `[0,1]` of `K(c - d)`, and equals it when `a / 2 + b / 2 ≤ |c - d|` (disjoint balls).

The statement is purely a proposition (`def … : Prop`), with no proof.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- A mollifier as in Section 2: smooth, radial, nonnegative, a probability density
supported in the closed ball of radius `1/2`. -/
def trkA1_Mollifier (φ : Pos → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧ (∃ f : ℝ → ℝ, ∀ x, φ x = f ‖x‖) ∧
    (∀ x, φ x ≠ 0 → ‖x‖ ≤ 1 / 2) ∧ ∫ x, φ x = 1

/-- The rescaled mollifier `φ_a(x) = a^{-3} φ(x/a)`. -/
noncomputable def trkA1_phiA (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  (a ^ 3)⁻¹ * φ (a⁻¹ • x)

/-- The vector convolution `K * ψ` at `x`. -/
noncomputable def trkA1_convK (ψ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y, ψ y • kC (x - y)

/-- The scalar convolution `φ_a * φ_a`. -/
noncomputable def trkA1_phi2 (φ : Pos → ℝ) (a : ℝ) (y : Pos) : ℝ :=
  ∫ z, trkA1_phiA φ a (y - z) * trkA1_phiA φ a z

/-- The mollified kernel `K_a = K * φ_a * φ_a`. -/
noncomputable def trkA1_Ka (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  trkA1_convK (trkA1_phi2 φ a) x

/-- The Newton potential defect `g(x) = |x|^{-1} - (|·|^{-1} * φ_a * φ_a)(x)`. -/
noncomputable def trkA1_g (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  ‖x‖⁻¹ - ∫ y, trkA1_phi2 φ a y * ‖x - y‖⁻¹

/-- The regular part `A = K - K_a` of the interaction. -/
noncomputable def trkA1_A (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  kC x - trkA1_Ka φ a x

/-- **Block A1** (TeX L187--192, L635--639). Newton's theorem for `φ_a * φ_a`:
`g ≥ 0`, `A = -∇g`, `|A(x)| ≤ |x|^{-2} 1_{|x| ≤ a}`, and ball averages of `K` are
multiples in `[0,1]` of the point force, equal for disjoint balls. -/
def trkA1All : Prop :=
  ∀ (φ : Pos → ℝ), trkA1_Mollifier φ → ∀ (a : ℝ), 0 < a →
    (∀ x : Pos, x ≠ 0 → 0 ≤ trkA1_g φ a x) ∧
    (∀ x : Pos, x ≠ 0 → trkA1_A φ a x = -gradient (trkA1_g φ a) x) ∧
    (∀ x : Pos, ‖trkA1_A φ a x‖ ≤ if ‖x‖ ≤ a then (‖x‖ ^ 2)⁻¹ else 0) ∧
    (∀ (c x : Pos), ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      trkA1_convK (fun y => trkA1_phiA φ a (y - c)) x = θ • kC (x - c)) ∧
    (∀ (c x : Pos), a / 2 ≤ ‖x - c‖ →
      trkA1_convK (fun y => trkA1_phiA φ a (y - c)) x = kC (x - c)) ∧
    -- the two-ball average is a multiple in [0,1] of the point force `K(c - d)`
    (∀ (c d : Pos) (b : ℝ), 0 < b → ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (∫ x, (trkA1_phiA φ a (x - c)) •
          trkA1_convK (fun y => trkA1_phiA φ b (y - d)) x) = θ • kC (c - d)) ∧
    -- equal to the point force for disjoint balls
    (∀ (c d : Pos) (b : ℝ), 0 < b → a / 2 + b / 2 ≤ ‖c - d‖ →
      (∫ x, (trkA1_phiA φ a (x - c)) •
          trkA1_convK (fun y => trkA1_phiA φ b (y - d)) x) = kC (c - d))

end VPFPChaos.Tracking.Interface

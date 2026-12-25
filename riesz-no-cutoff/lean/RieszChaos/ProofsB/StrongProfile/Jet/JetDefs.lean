module

/-
  Source port of `coulomb-repulsive/lean/RepulsiveChaos/Final/Example/`.
  Copied with reference; declarations and proofs are unchanged.
-/
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Weighted Hölder jets and the augmented field (Mathlib only).
Definitions of the plan `harness/blueprint/lean/ExampleSplit.lean` (regularity of the example), verbatim. -/

@[expose] public section
namespace RepulsiveChaos.ExampleSplit
open Set
open scoped ContDiff

/-- Weighted Hölder jets of a family `g i : V → W` (index `ι` = time or a pair of times; `ι` carries
the joint continuity).  `JetH w β 0 g`: `g` is jointly continuous, `‖g i y‖ ≤ K w(y)` and
`‖g i y - g i y'‖ ≤ H ‖y-y'‖^β w(y)` for `‖y-y'‖ ≤ 1`.  `JetH w β (m+1) g`: `g` is jointly continuous,
differentiable in `y`, `‖D g i y‖ ≤ K w(y)` and `JetH w β m` holds for `(i,y) ↦ D g i y` (valued in
`V →L W`).  NOTE: `g` itself is NOT required to be bounded when `m ≥ 1` (flows and the Vlasov field
grow linearly).  Hence `JetH w β m g` means: `D^j g`, `1 ≤ j ≤ m`, are jointly continuous and bounded by
`K w`, and `D^m g` is `(H,β)`-Hölder with weight; `β = 0` means "only bounded and continuous".
Everything lives in `Type` (universe 0) so that the recursion `W ↦ V →L W` stays in one universe. -/
def JetH {ι V : Type} [TopologicalSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : V → ℝ) (β : ℝ) :
    ℕ → (W : Type) → [NormedAddCommGroup W] → [NormedSpace ℝ W] → (ι → V → W) → Prop
  | 0, _, _, _, g =>
      Continuous (fun p : ι × V => g p.1 p.2) ∧ (∃ K : ℝ, ∀ i y, ‖g i y‖ ≤ K * w y) ∧
        ∃ H : ℝ, ∀ i y y', ‖y - y'‖ ≤ 1 → ‖g i y - g i y'‖ ≤ H * ‖y - y'‖ ^ β * w y
  | m + 1, W, _, _, g =>
      Continuous (fun p : ι × V => g p.1 p.2) ∧ (∀ i, Differentiable ℝ (g i)) ∧
        (∃ K : ℝ, ∀ i y, ‖fderiv ℝ (g i) y‖ ≤ K * w y) ∧
        JetH w β m (V →L[ℝ] W) (fun i y => fderiv ℝ (g i) y)

/-- The constant weight `1` (unweighted jets). -/
def unitW {V : Type} : V → ℝ := fun _ => 1

/-- The exponential weight `e^{-c‖y‖}`. -/
noncomputable def expW {V : Type} [NormedAddCommGroup V] (c : ℝ) : V → ℝ :=
  fun y => Real.exp (-c * ‖y‖)

/-- Weight that is nonnegative and slowly varying at scale `1` (`w y' ≤ A w y` for `‖y-y'‖ ≤ 1`). -/
def SlowW {V : Type} [NormedAddCommGroup V] (w : V → ℝ) : Prop :=
  (∀ y, 0 ≤ w y) ∧ ∃ A : ℝ, ∀ y y', ‖y - y'‖ ≤ 1 → w y' ≤ A * w y

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Prolongation field on `X × (X →L X)`: `Ĝ_t(y, A) = (G_t y, χ(A) • (D G_t(y) ∘ A))`.  A solution with
`A(s) = id` has `A(t) = D φ_{t,s}(y)` as long as `χ = 1` along it. -/
noncomputable def augField (χ : (X →L[ℝ] X) → ℝ) (G : ℝ → X → X) :
    ℝ → X × (X →L[ℝ] X) → X × (X →L[ℝ] X) :=
  fun t p => (G t p.1, χ p.2 • (fderiv ℝ (G t) p.1).comp p.2)

end RepulsiveChaos.ExampleSplit

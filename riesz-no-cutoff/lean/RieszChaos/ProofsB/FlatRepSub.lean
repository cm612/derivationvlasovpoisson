module

public import RieszChaos.Setting.Linearised
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Difference of represented integral operators

If `T₁` represents `K₁`, `T₂` represents `K₂`, and the two kernel sections are
integrable a.e. for each `L²` function, then `T₁ - T₂` represents `K₁ - K₂`.
This is the algebraic step needed to apply a weighted Schur norm bound to
differences of pulled-back operators.
-/

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-- Difference of two represented integral operators represents the
difference kernel. -/
theorem m2_represents_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K1 K2 : X → X → ℝ}
    {T1 T2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (h1 : RepresentsIntegralOperator K1 T1)
    (h2 : RepresentsIntegralOperator K2 T2)
    (hint1 : ∀ f : Lp ℝ 2 μ, ∀ᵐ x ∂μ,
      Integrable (fun y : X => K1 x y * (f : X → ℝ) y) μ)
    (hint2 : ∀ f : Lp ℝ 2 μ, ∀ᵐ x ∂μ,
      Integrable (fun y : X => K2 x y * (f : X → ℝ) y) μ) :
    RepresentsIntegralOperator (fun x y => K1 x y - K2 x y) (T1 - T2) := by
  intro f
  filter_upwards [h1 f, h2 f, hint1 f, hint2 f, Lp.coeFn_sub (T1 f) (T2 f)] with
    x hx1 hx2 hi1 hi2 hsub
  have hxsub : ((T1 - T2) f : X → ℝ) x = (T1 f : X → ℝ) x - (T2 f : X → ℝ) x := by
    simpa using hsub
  rw [hxsub, hx1, hx2, ← integral_sub hi1 hi2]
  congr 1
  funext y
  ring

end RieszChaos.ProofsB

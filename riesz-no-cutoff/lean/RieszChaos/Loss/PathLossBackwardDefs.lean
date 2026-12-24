module

public import RieszChaos.Setting.PathLossProfile
public import RieszChaos.Setting.Linearised
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Separated definitions for the backward-test nodes of `Loss/PathLoss.lean`

`IsCbOneBound`, `IsBackwardTest`, their zero witnesses and the profile
measurability lemma are kept here verbatim so backward-test proof modules
need not import the statement file `RieszChaos/Loss/PathLoss.lean`.
-/

@[expose] public section

open MeasureTheory
open scoped Topology InnerProductSpace

namespace RieszChaos

/-- A pointwise `C_b^1` bound `|a(z)| + ‖Da(z)‖ ≤ A` for a phase test `a`. -/
def IsCbOneBound (a : Phase → ℝ) (A : ℝ) : Prop :=
  0 ≤ A ∧ ContDiff ℝ 1 a ∧ ∀ z : Phase, |a z| + ‖fderiv ℝ a z‖ ≤ A

/-- A terminal-value backward test solving `∂_t a_t = T_t^* a_t` on the
profile interval.  The uniform `C_b^1` bound is separate from the bound at the
single time used by the field estimates. -/
structure IsBackwardTest (α T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (a : ℝ → Phase → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => a p.1 p.2)
    ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase))
  bounded : ∃ A : ℝ, ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) A
  equation : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
    HasDerivWithinAt (fun r => a r z)
      (∫ z', transposedKernel (pulledBackKernel α f Φ t) z z' * a t z'
        ∂(vlasovMeasure f 0))
      (profileTimeInterval T) t

lemma isCbOneBound_zero : IsCbOneBound (fun _ : Phase => (0 : ℝ)) 0 := by
  refine ⟨le_rfl, contDiff_const, ?_⟩
  intro z
  simp

/-- The zero backward test, proving non-vacuity of `IsBackwardTest`. -/
lemma isBackwardTest_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} : IsBackwardTest α T f Φ (fun _ _ => 0) where
  contDiffOn := contDiffOn_const
  bounded := ⟨0, fun _ _ => isCbOneBound_zero⟩
  equation := by
    intro t ht z
    simpa using (hasDerivWithinAt_const (s := profileTimeInterval T) (x := t)
      (c := (0 : ℝ)))


lemma PathLossProfile.measurable_of_mem {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (f s) := by
  have hcd : ContDiff ℝ 2 (f s) := hbase.contDiff_two s hs
  exact hcd.continuous.measurable

end RieszChaos

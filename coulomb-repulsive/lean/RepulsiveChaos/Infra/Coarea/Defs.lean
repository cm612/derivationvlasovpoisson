module

public import RepulsiveChaos.Setting.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open scoped ENNReal
open Classical

/-- Deep complete excursion below a level on a closed interval. -/
def DeepExcursion (r : ℝ → ℝ) (T ρ : ℝ) (e : ℝ × ℝ) : Prop :=
  0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ T ∧ r e.1 = ρ ∧ r e.2 = ρ ∧
    (∀ s ∈ Ioo e.1 e.2, r s < ρ) ∧ ∃ s ∈ Ioo e.1 e.2, r s < ρ/2

def CriticalValues (r : ℝ → ℝ) (T : ℝ) : Set ℝ :=
  r '' {t | t ∈ Icc 0 T ∧ deriv r t = 0}

def regularCrossing (r : ℝ → ℝ) (T ρ t : ℝ) : Prop :=
  t ∈ Ioo 0 T ∧ r t = ρ ∧ deriv r t ≠ 0

noncomputable def crossingWeight (r : ℝ → ℝ) (T : ℝ)
    (w : ℝ → ℝ≥0∞) (ρ : ℝ) : ℝ≥0∞ :=
  ∑' t : ℝ, if regularCrossing r T ρ t then w t else 0

def CompleteExcursion (r : ℝ → ℝ) (T ρ : ℝ) (e : ℝ × ℝ) : Prop :=
  0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ T ∧ r e.1 = ρ ∧ r e.2 = ρ ∧
    ∀ s ∈ Ioo e.1 e.2, r s < ρ

end RepulsiveChaos

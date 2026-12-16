module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exceptional times (Theorem 1, step 3)

Realises step 3 of the proof of rev4 Theorem 1 (node A.S2.10): "by Fubini and Markov's
inequality the exceptional times have total length at most `e^{-Bp/2}` except with probability
`O_T(e^{-Bp/2})`".

Lean form: an abstract lemma.  If for each `t ∈ [a, b]` the slice `E_t ⊂ X` of a jointly
measurable `E ⊂ ℝ × X` has `μ`-measure `≤ q²` then `μ {x | vol(E^x ∩ [a,b]) > q} ≤ (b - a) q`.
Applied with `q = e^{-Bp/2}` and `E` the failure event of `Stopping.lean` (its joint
measurability in `(t, Z₀)` is checked at the application, A.S2.13).  Probabilities are
`initialLaw` measures of subsets of the initial variable.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 Theorem 1, step 3 (A.S2.10): Fubini and Markov for the set of exceptional times. -/
theorem exceptional_times_small {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {E : Set (ℝ × X)} (hE : MeasurableSet E) {a b q : ℝ} (hab : a ≤ b)
    (hq : 0 < q) (hslice : ∀ t ∈ Set.Icc a b, μ {x | (t, x) ∈ E} ≤ ENNReal.ofReal (q ^ 2)) :
    μ {x | ENNReal.ofReal q < volume {t | t ∈ Set.Icc a b ∧ (t, x) ∈ E}} ≤
      ENNReal.ofReal ((b - a) * q) := by
  sorry

end CoulombCutoff

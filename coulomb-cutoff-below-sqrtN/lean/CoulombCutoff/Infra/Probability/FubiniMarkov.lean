module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fubini--Markov for exceptional times

Realises R4.4.17c / E8 (node A.I6.12): if for every `t ∈ [0,T]` the bad event `B_t ⊆ Ω` has
probability `≤ δ`, then the event that the Lebesgue measure of the exceptional times in `[0,T]`
is at least `η` has probability at most `T δ / η`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Fubini + Markov (A.I6.12, R4.4.17c): `P{ω | |{t ∈ [0,T] | (t,ω) ∈ B}| ≥ η} ≤ T δ / η`. -/
theorem measure_exceptional_times_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : Set (ℝ × Ω)) (hB : MeasurableSet B) (T δ η : ℝ) (hT : 0 ≤ T)
    (hη : 0 < η) (h : ∀ t ∈ Set.Icc (0 : ℝ) T, P (Prod.mk t ⁻¹' B) ≤ ENNReal.ofReal δ) :
    P {ω | ENNReal.ofReal η ≤ volume {t | t ∈ Set.Icc (0 : ℝ) T ∧ (t, ω) ∈ B}} ≤
      ENNReal.ofReal (T * δ / η) := by
  sorry

end CoulombCutoff

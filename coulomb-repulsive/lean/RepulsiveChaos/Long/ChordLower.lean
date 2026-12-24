module
public import RepulsiveChaos.Long.ChordLength

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- G5: length of chords, using the actual all-label repulsive force and
the tent negative budget. -/
theorem long_chord_lower (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    negativeTentBudget p a full H s rho →
    ∀ i j e, i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
      cleanLong p a H s i j e → ∀ t ∈ Icc e.1 e.2,
      observations p a H s t i {z | scaledR a H z.1 i z.2 ≤ observationRadius p c} ≤
        ENNReal.ofReal obsKappa := by
  sorry

end RepulsiveChaos

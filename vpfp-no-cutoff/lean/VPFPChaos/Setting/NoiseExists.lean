module

public import VPFPChaos.Setting.Noise
public import VPFPChaos.Infra.Wiener.Existence

/-!
# The noise exists

Decision C3: a Wiener measure on `C(ℝ≥0, ℝ³)` exists, so the main theorem, which quantifies over
all `W` with `IsWienerMeasure W`, is not empty. The construction is in `Infra/Wiener/`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory
open scoped NNReal

/-- There is a Wiener measure in the sense of `IsWienerMeasure`. -/
theorem exists_isWienerMeasure : ∃ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W := by
  obtain ⟨W, hW, hB, hI⟩ := Wiener.exists_wiener
  exact ⟨W, hW, hI, hB⟩

end VPFPChaos

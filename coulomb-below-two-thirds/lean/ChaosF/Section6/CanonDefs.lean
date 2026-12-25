module

public import ChaosF.Section6.PredDefs

/-! # The predictor sum on the canonical list (definition moved from `RestartNodes`, unchanged) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S6

/-- The predictor sum on the canonical list. -/
noncomputable def Pred.PiC (F : Pred) {N : ℕ} (A : ℝ) (m₁ : ℕ) (s : ℝ) (Z : Config N) (Em : ℝ → ℝ) (J : Set ℝ) : ℝ := F.Pi s Z Em J (F.canon s Z A m₁)

end S6

end ChaosF

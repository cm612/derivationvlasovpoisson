module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace ChaosF.S6

/-- A sliding difference of a monotone profile bounds every jump
with endpoints at distance at most the slider radius. -/
theorem restore_monotone_sliding (f : ℝ → ℝ) (hf : Antitone f)
    (r u d : ℝ) (hd : 0 ≤ d) (h : |r-u| ≤ d) :
    |f r-f u| ≤ f (r-d)-f (r+d) := by
  have hl : r-d ≤ u := by linarith [(abs_le.mp h).2]
  have hr : u ≤ r+d := by linarith [(abs_le.mp h).1]
  have h₁ := hf hl
  have h₂ := hf hr
  have h₃ := hf (show r-d ≤ r by linarith)
  have h₄ := hf (show r ≤ r+d by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end ChaosF.S6

module

public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.Closing

/-! # Headline statements of `Setting/Profile`

The definitions and elementary lemmas are in `RieszChaos.Setting.ProfileDefs`. -/

@[expose] public section

open MeasureTheory

namespace RieszChaos

/-- Existence of a positive initial probability density satisfying both
`eq:base` and `eq:strong` locally in time for `1 < α ≤ 2` (TeX 117–126),
using the example class `f_in ∝ exp(-⟨z⟩ + u(z))`, with `u ∈ C_b^∞`. -/
theorem exists_strongProfile (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ (T : ℝ) (f : ℝ → Phase → ℝ), 0 < T ∧ StrongProfile α T f := by
  exact I1.AlphaTwo.exists_strongProfile_closed α hα1 hα2

/-- Existence of a positive initial probability density satisfying
`eq:base` locally in time for `1 < α ≤ 2` (TeX 122–126), derived from the
strong example rather than asserted independently. -/
theorem exists_baseProfile (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ (T : ℝ) (f : ℝ → Phase → ℝ), 0 < T ∧ BaseProfile α T f := by
  rcases exists_strongProfile α hα1 hα2 with ⟨T, f, hT, hf⟩
  exact ⟨T, f, hT, hf.toBaseProfile⟩

end RieszChaos

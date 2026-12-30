module

public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoStrong
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpStrongProfile

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Closing the frozen `exists_strongProfile` statement

The integrated subcritical theorem `spExp_exists_strongProfile` covers
`1 < α < 2`; `exists_strongProfile_two` covers `α = 2`.  Combining them gives
the exact frozen statement for every `1 < α ≤ 2`.
-/

@[expose] public section

namespace RieszChaos.I1.AlphaTwo

open RieszChaos

/-- The frozen `exists_strongProfile` statement for `1 < α ≤ 2`, with the
`α = 2` endpoint supplied by `exists_strongProfile_two`. -/
theorem exists_strongProfile_closed (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ (T : ℝ) (f : ℝ → Phase → ℝ), 0 < T ∧ StrongProfile α T f := by
  rcases lt_or_eq_of_le hα2 with hlt | heq
  · exact RieszChaos.I1.spExp_exists_strongProfile α hα1 hlt
  · subst heq
    exact exists_strongProfile_two

end RieszChaos.I1.AlphaTwo

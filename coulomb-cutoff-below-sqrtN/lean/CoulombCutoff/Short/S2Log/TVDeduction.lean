module

public import CoulombCutoff.Short.S2Log.EntropyBound
public import CoulombCutoff.Short.S1Intro.TVBound

/-!
# Entropy to total variation (Theorem 1, step 8)

Realises step 8 of the proof of rev4 Theorem 1 (node A.S2.15): superadditivity of relative
entropy on `⌊N/k⌋` disjoint blocks, exchangeability of `F_N` and Pinsker's inequality give
`eq:tv`; the arithmetic is `√(k p / N) = √k N^{-43/100}`.

Differs from the paper (D2, Q7): `tvDist` is the full `L¹` mass `|μ - ν|(univ)`, the paper's "total variation" (same
normalisation); the factor `2` from `⌊N/k⌋ ≥ N/(2k)` and Pinsker's constant are absorbed in `C`.  Infrastructure:
A.I6.8 (Pinsker), A.I6.9 (blocks), A.I6.10 (symmetry), A.I2.5 (density).
-/

@[expose] public section

namespace CoulombCutoff

/-- rev4 Theorem 1, step 8 (A.S2.15): the entropy bound implies `eq:tv`. -/
theorem tv_marginal_le (h : EntropyBoundStatement) : TVBoundStatement := by
  sorry

end CoulombCutoff

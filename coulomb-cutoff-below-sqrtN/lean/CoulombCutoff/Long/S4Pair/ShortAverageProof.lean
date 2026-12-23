module

public import CoulombCutoff.Long.S4Pair.ShortAverageClosure
public import CoulombCutoff.Long.S4Pair.ShortAverageFinal
public import CoulombCutoff.Long.S4Pair.ShortAverageFinalPointwise
public import CoulombCutoff.Long.S4Pair.ShortAverageFinalBlock
public import CoulombCutoff.Long.S4Pair.ShortAverageFinalEvents
public import CoulombCutoff.Long.S4Pair.ShortAverageFinalNumerics

/-!
# rev3 section 4.7: the short time average of the remainder (node B.4.14)

`int_R_small` (rev3 L1448-1507), deduced from the four statements of `ShortAverageFinalDefs`
(pointwise bound, one block, the good events, the numerical budget) and from the reduction to large
`N` of `ShortAverageClosure`.
-/

@[expose] public section

namespace CoulombCutoff

/-- rev3 L1448-1507 (B.4.14). Route: shells, interval partition `h = L^{-13}`,
Lemma `delete`, `eq:transfer` (B.2.13). -/
theorem int_R_small : ShortAverageStatement :=
  shortAvg_of_eventually
    (shortAverageEventually_of shortAvg_pointwise shortAvg_block shortAvg_events shortAvg_numerics)

end CoulombCutoff

module

public import ChaosF.Section7.RestartDefs

/-! # Job MKb: the clauses `partner`, `fourth`, `third` of `MarkSums` (statements)

Each theorem is the clause of the structure `S7.MarkSums` (RestartDefs), verbatim, with `y = ypos F L back Z`,
on the product array, in the form `OnArray` (the same form as `S7.mark_sums_test`).
Statements only: the proofs are not yet available (see the report of Job MKb).

Exponent check (`$S/mkt/exps.py`, log_N units, `q = 1/N`, `ε = N^{-0.7}`): with the sum over the near partners
`∑_l bn(i,l) ≲ h d₊ = q/d₊ = √(q h)` (TeX L8170-8200, the mechanism `N h y² u⁴ q/(yu)`), the bound of `fourth`
is attained with exponent margin `0` (up to the logarithms absorbed by `Λ₁ = C L^m`), `third` has margin `≈ 0.1`,
`partner` has margin `≈ 0.7`.  No statement is found to be false by this heuristic.
-/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical S7 S6
open scoped ENNReal

end ChaosF.Proofs

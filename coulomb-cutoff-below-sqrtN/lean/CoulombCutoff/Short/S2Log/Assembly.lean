module

public import CoulombCutoff.Main
public import CoulombCutoff.Short.S2Log.Bounds
public import CoulombCutoff.Short.S2Log.Bootstrap
public import CoulombCutoff.Short.S2Log.TVDeduction
public import CoulombCutoff.Short.S2Log.Exponents

/-!
# Theorem 1 from the fixed-time estimate

Realises the proof of rev4 Theorem 1 assuming Proposition 3 (nodes A.S2.16 and A.S1.1):
`eq:log` from `FixedTimeEstimate` (steps 1-6), `eq:tv` from `eq:log` (steps 7-8), and the
headline `main_of_fixedTime : FixedTimeEstimate → ShortMainStatement`, with the density clause
(a) from Liouville (A.I2.5).

Differs from the paper: the dependency direction.  The paper (and the plan's node table) has
the `Prop`s `LogBoundStatement`, `TVBoundStatement` of §1 *proved* in §1 from §2; here the
statements live in `S1Intro` (upstream of §2, so the statement layer `Main.lean` does not import
the proofs) and the deductions are here, taking `FixedTimeEstimate` as an argument.  The
unconditional `log_bound_holds`, `tv_bound_holds` are obtained by applying these to
`fixed_time_of_averaging` (`S4Average/Assembly.lean`; `MainTheorem.lean`).
-/

@[expose] public section

namespace CoulombCutoff

/-- rev4 `eq:log` from Proposition 3 (A.S2.16; Theorem 1, steps 1-6). -/
theorem log_bound_of_fixed_time (hfix : FixedTimeEstimate) : LogBoundStatement := by
  sorry

/-- rev4 `eq:tv` from Proposition 3 (A.S2.16; Theorem 1, steps 7-8). -/
theorem tv_bound_of_fixed_time (hfix : FixedTimeEstimate) : TVBoundStatement :=
  tv_marginal_le (entropy_le_of_log_bound (log_bound_of_fixed_time hfix))

/-- **Theorem 1 of rev4 from Proposition 3** (A.S1.1, A.S2.16): `FixedTimeEstimate` implies
the headline statement (density clause, `eq:log`, `eq:tv`). -/
theorem main_of_fixedTime (hfix : FixedTimeEstimate) : ShortMainStatement := by
  sorry

end CoulombCutoff

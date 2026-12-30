module
public import ChaosF.Section5.MidDefs
public import ChaosF.Gen.EnvVel

/-! # Part F, Section 5: bridges from the piece primitive `Piece.P` (defined with `centredScore E.f`, MidDefs is not edited)
to the velocity-field form `centredS E.s E.f`.  Each `_eq_vel` bridge holds by `rfl`; the test of a swept file unseals `Env.s`
only inside these bridges (see `orch/sweeptest.sh`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S5

namespace Piece

variable (Q : Piece) (E : Env) (N : ℕ)

theorem P_eq_vel (t : ℝ) (z z' : Phase) :
    Q.P E N t z z' = charge N * ∫ u in Q.v₀..Q.v, (1 - u / scTau N) *
      centredS E.s E.f Q.K (t + u) (E.φ (t + u) t z) (E.φ (t + u) t z') := rfl

end Piece

end S5

end ChaosF

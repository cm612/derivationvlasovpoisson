module

public import ChaosF.Section9.LongDefs
public import ChaosF.Gen.EnvVel

/-! # Part F, general velocity field: bridges for `setWork` (LongDefs is not edited)

`setWork` is written with `pairScore E.f`; the swept proofs use `pairS E.s`.  The two are equal by `rfl` for the present
`Env.s`; this is the bridge (its name ends in `_eq_vel`, so it may unfold `Env.s` in a test). -/

@[expose] public section

namespace ChaosF.S9

open MeasureTheory Set ChaosF

theorem setWork_eq_vel {N : ℕ} (E : Env) (D : S3.Block N) (S : Finset (Fin N)) :
    setWork E D S = ∫ u in (0 : ℝ)..D.tf, charge N * pairSum S (pairS E.s (E.K N) (D.t₀ + u)) (D.γ u) := rfl

end ChaosF.S9

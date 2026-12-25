module

public import ChaosF.Section6.PredDefs
public import ChaosF.Gen.EnvVel

/-! # Part F, general velocity field: bridges of the `Pred` definitions (step B)

`Pred.coef` is defined with `score E.f` (the defs file is not edited); this file states it with `E.s`.  The bridge is
`rfl` because `Env.s` is reducible; the sweep test allows the unfolding only in lemmas named `*_eq_vel`. -/

@[expose] public section

namespace ChaosF

open RepulsiveChaos

/-- Bridge for unswept callers, which state the score of `E.f`: `E.s` is `score E.f` (repairs only, not a proof principle). -/
theorem Env.s_eq_score (E : Env) : E.s = score E.f := rfl

namespace S6

open MeasureTheory Set Classical

theorem Pred.coef_eq_vel (F : Pred) {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) (t : ℝ) :
    F.coef s Z i j t = F.P.ω (‖(F.rel s Z i j F.α).2‖ / scBf N) •
      (F.E.s t (F.path s Z i t) - F.E.s t (F.path s Z j t)) := rfl

end S6

end ChaosF

module

public import ChaosF.Section6.Proofs.VelBridge

/-! # Part F, general velocity field: bridges of `Pred.coef` for the Section 7 proofs (step B)

`Pred.coef` is defined with `score E.f` (the defs file is not edited).  The bridges below state it with `E.s`, as a function of
time; they hold by `rfl` (`Pred.coef_eq_vel` of Section6/Proofs/VelBridge). Consumers rewrite with them instead of unfolding
`Pred.coef`, so that the velocity field is never unfolded (see `orch/sweeptest.sh`). -/

@[expose] public section

namespace ChaosF

namespace S6

open MeasureTheory Set Classical

theorem Pred.coef_fun_eq_vel (F : Pred) {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) :
    F.coef s Z i j = fun t => F.P.ω (‖(F.rel s Z i j F.α).2‖ / scBf N) •
      (F.E.s t (F.path s Z i t) - F.E.s t (F.path s Z j t)) :=
  funext fun t => Pred.coef_eq_vel F s Z i j t

end S6

end ChaosF

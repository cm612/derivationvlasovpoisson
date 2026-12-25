module

public import ChaosF.Section4.StepDefs
public import ChaosF.Gen.Defs

/-! # Part F, general velocity field: the velocity field of the environment (step A)

`Env.s` is the velocity field of the pair weight.  It is (for the moment) the score of `E.f`; the proofs of the programme use
of it only `E.s`, its bounds `hE.vel` and the lemmas of `Gen`, never that it is a score.  In the last step `s` becomes a field
of `Env` with default `score f`, `vel` a field of `Env.Good`, and the definitions of the programme are written with `E.s`;
then the bridge lemmas below hold by `rfl` without `unseal`, and this is the only place where `Env.s` is unfolded.

Test of a swept file: compile it with `attribute [local irreducible] ChaosF.Env.s` (see `orch/sweeptest.sh`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- The velocity field of the environment. -/
noncomputable abbrev Env.s (E : Env) : ℝ → Phase → Pos := score E.f

/-- The bounds of the velocity field. -/
theorem Env.Good.vel {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) : VelData E.T pad Cf E.s :=
  VelData.of_chaos hE.data

/-! ## Bridges: the definitions of `FrameDefs`, written with `E.s` -/

theorem Step.work_eq_vel {N : ℕ} (I : Step N) (E : Env) (K : Pos → Pos) (S : Finset (Fin N)) (z : ℝ → Config N) :
    I.work E K S z = ∫ u in I.a..I.b, charge N * pairSum S (centredS E.s E.f K u) (z u) := rfl

theorem Run.scoreWork_eq_vel {N : ℕ} (R : Run N) (E : Env) (Z : ℝ → Config N) (te : ℝ) (l : ℕ) :
    R.scoreWork E Z te l = ∫ u in (startOf (blockLen E.T N) l)..(endOf (blockLen E.T N) te l),
      charge N * pairSum (R.U E Z te l) (pairS E.s (E.K N) u) (Z u) := rfl

theorem Step.signedWork_eq_vel {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) (K : Pos → Pos) (back : Bool)
    (S : Finset (Fin N)) :
    I.signedWork E Z K back S = ∫ u in I.a..I.b, ∑ i ∈ S, ∑ j ∈ S.erase i, inner ℝ (E.s u (I.ref E Z back u i))
      (charge N • (K ((Z u i).1 - (Z u j).1) - K ((I.ref E Z back u i).1 - (I.ref E Z back u j).1))) := rfl

theorem Step.Hform_eq_vel (N : ℕ) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (r : ℝ) (t : ℝ) (z z' : Phase) (w : Pos) :
    Step.Hform N E χ K r t z z' w = charge N * ((1 - χ (‖z.1 - z'.1‖ / r)) *
      inner ℝ (E.s t z - E.s t z') (fderiv ℝ K (z.1 - z'.1) w)) := rfl

end ChaosF

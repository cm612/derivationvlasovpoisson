module

public import ChaosF.Section7.Proofs.ArrWeightedReceiver
public import ChaosF.Section7.RestartDefs

/-! # Centred field of a prescribed subset of source labels -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7

noncomputable def arr_ext_g {N : ℕ} (E : Env) (I : Step N) (b : Bool) (χ : ℝ → ℝ)
    (x : Phase) (u : ℝ) (z : Phase) : Pos :=
  charge N • outForce χ E.ζ (E.ε N) (dPlus I.h N)
    ((E.φ u (I.from' b) x).1 - (E.φ u (I.from' b) z).1)

noncomputable def arr_ext_A {N : ℕ} (E : Env) (I : Step N) (b : Bool) (χ : ℝ → ℝ)
    (J : Finset (Fin N)) (Z : Config N) (x : Phase) : ℝ :=
  sSup ((fun t => ‖arr_weighted_Z (RepulsiveChaos.markLaw E.f (I.from' b)) J
    (arr_ext_g E I b χ x) I.a t Z‖) '' Icc I.a I.b)

end ChaosF.Proofs

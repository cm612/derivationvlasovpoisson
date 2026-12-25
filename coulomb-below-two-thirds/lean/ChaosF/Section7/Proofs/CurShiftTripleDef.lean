module
public import ChaosF.Section7.Proofs.CurShiftFineEvent

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Actual fine visit, its coarse envelope, and an arbitrary
nonnegative local weight on the other source. Repeated labels are
excluded in the kernel, before applying the disjoint moment test. -/
noncomputable def curShiftTriple (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (B r U Cf : ℝ) (frozen : Bool) (K : (Phase×Pos)→(Phase×Pos)→ℝ)
    (a : Fin 3→Fin N) (Z : Config N×(Fin N→Pos)) : ℝ :=
  if Function.Injective a ∧ curShiftFine F L χ B r frozen Z (a 0) (a 1) ∧
      curCoarseVisit F L (7*scRf N) U Cf (Z.1 (a 0)) (Z.1 (a 1)) then
    K (Z.1 (a 0),Z.2 (a 0)) (Z.1 (a 2),Z.2 (a 2)) else 0

end ChaosF.Proofs

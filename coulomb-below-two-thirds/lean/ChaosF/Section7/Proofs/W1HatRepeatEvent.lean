module

public import ChaosF.Section7.Proofs.W1HatPositiveTest
public import ChaosF.Section7.Proofs.ArrRepeatSetup
public import ChaosF.Section7.Proofs.ArrRepeatMean
public import ChaosF.Section7.Proofs.ArrRepeatMeas
public import ChaosF.Section7.Proofs.ArrRepeatEvent

/-! # The positive tuple test with a repeated source -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical S6 S7
open scoped ENNReal


def w1_hat_RepTest {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos)
    (κ A : ℝ) (S : Finset (Fin N)) (j : Fin 3) : Prop :=
  ∃ (D : Finset (Fin N)), (∀ i ∈ S, i ∉ D) ∧ ∃ C ∈ Ioc 0 A, ∃ B ∈ Ioc 0 A,
    w1_hat_PositiveTest F L b Z PredY D κ C (arr_rep_weight F L b j) (B*arr_rep_mass L)

end ChaosF.Proofs

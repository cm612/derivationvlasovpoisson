module

public import ChaosF.Section7.Proofs.ArrPositiveMark
public import ChaosF.Section7.Proofs.ArrPositiveSum
public import ChaosF.Section7.Proofs.TclClass

/-! # Trimming general positive tuple weights under the probe -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical S6 S7
open scoped ENNReal

def w1_hat_PositiveTest {N n : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos)
    (O : Finset (Fin N)) (κ C : ℝ) (g : (Fin (n+2) → Phase) → ℝ) (M : ℝ) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ S : Finset (Fin (n+2) → Fin N),
    (∀ e ∈ S, ∀ i, e i ∉ O) →
    (∀ e ∈ S, Function.Injective e ∧ Fine F L b Z PredY κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
      g (fun j => Z (e j)) ≤ (N:ℝ)^6) →
    ∀ D : ℕ, (∀ i, (S.filter fun e => ∃ j, e j = i).card ≤ D) →
      ∑ e ∈ S, g (fun j => Z (e j)) ≤
        S.card*((N:ℝ)^10)⁻¹ + C*(z/scRf N)^2*M*D

end ChaosF.Proofs

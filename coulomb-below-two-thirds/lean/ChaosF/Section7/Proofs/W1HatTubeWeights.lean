module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.W1HatFiniteIndex

/-! # Weighted tube counts -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

theorem w1_hat_tube_weights {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (Y : Fin N→Fin N→ℝ→Pos) (S : Finset (Fin N)) (κ z : ℝ) (B : Fin N → Prop) :
    ∑ i ∈ S.filter B, ∑ j ∈ S.erase i, Ww F L b Z Y κ z (Icc L.I.b L.T') i j =
      ((((S.filter B) ×ˢ S).filter fun e =>
        Fine F L b Z Y κ z (Icc L.I.b L.T') e.1 e.2).card:ℝ)*(charge N/z^2) := by
  exact w1_hat_tube_weights_generic S B (Fine F L b Z Y κ z (Icc L.I.b L.T'))
    (charge N/z^2) (fun i h=>h.1 rfl)

end ChaosF.Proofs

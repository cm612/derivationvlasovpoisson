module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.W1HatRepeatCore

/-! # Reversing the receiver labels in the repeated sum -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

theorem w1_hat_rep_symm {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos)
    (κ z : ℝ) (i j : Fin N) (hY : ∀ t, ‖PredY i j t‖=‖PredY j i t‖) :
    Ww F L b Z PredY κ z (Icc L.I.b L.T') i j =
      Ww F L b Z PredY κ z (Icc L.I.b L.T') j i := by
  have hs : spd F L b Z i j = spd F L b Z j i := by
    unfold spd Pred.rel
    simp only [Prod.snd_sub,norm_sub_rev]
  have hy := hY
  have hne : (i ≠ j) = (j ≠ i) := propext ne_comm
  unfold Ww
  rw [show Fine F L b Z PredY κ z (Icc L.I.b L.T') i j =
    Fine F L b Z PredY κ z (Icc L.I.b L.T') j i by simp only [Fine,hne,hs,hy]]

theorem w1_hat_rep_swap {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos)
    (S₀ S : Finset (Fin N)) (κ z : ℝ) (hY : ∀ i j t, ‖PredY i j t‖=‖PredY j i t‖) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L b Z PredY κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc F.α F.θ) i k *
          (bn F L b Z S₀ i k + bn F L b Z S₀ j k)) =
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L b Z PredY κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc F.α F.θ) i k * bn F L b Z S₀ i k) +
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L b Z PredY κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc F.α F.θ) j k * bn F L b Z S₀ i k) := by
  exact w1_hat_repeated_swap_generic S
    (Ww F L b Z PredY κ z (Icc L.I.b L.T'))
    (Tw F L b Z (Icc F.α F.θ)) (bn F L b Z S₀)
    (fun i j=>w1_hat_rep_symm F L b Z PredY κ z i j (hY i j))

end ChaosF.Proofs

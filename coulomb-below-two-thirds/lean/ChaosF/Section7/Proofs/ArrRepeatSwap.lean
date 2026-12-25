module

public import ChaosF.Section7.RestartDefs

/-! # Reversing the receiver labels in the repeated sum -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

theorem arr_rep_symm {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (κ z : ℝ) (i j : Fin N) :
    Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j =
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') j i := by
  have hs : spd F L b Z i j = spd F L b Z j i := by
    unfold spd Pred.rel
    simp only [Prod.snd_sub,norm_sub_rev]
  have hy (t : ℝ) : ‖ypos F L b Z i j t‖ = ‖ypos F L b Z j i t‖ := by
    simp only [ypos,Pred.dz,Prod.fst_sub,norm_sub_rev]
  have hne : (i ≠ j) = (j ≠ i) := propext ne_comm
  unfold Ww
  rw [show Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j =
    Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') j i by simp only [Fine,hne,hs,hy]]

private theorem arr_rep_erase_swap {N : ℕ} (S : Finset (Fin N)) (f : Fin N → Fin N → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) = ∑ i ∈ S, ∑ j ∈ S.erase i, f j i := by
  simp_rw [← Finset.filter_ne' S,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [ne_comm]

theorem arr_rep_swap {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (S₀ S : Finset (Fin N)) (κ z : ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc F.α F.θ) i k *
          (bn F L b Z S₀ i k + bn F L b Z S₀ j k)) =
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc F.α F.θ) i k * bn F L b Z S₀ i k) +
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc F.α F.θ) j k * bn F L b Z S₀ i k) := by
  let W := Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T')
  let T := Tw F L b Z (Icc F.α F.θ)
  let B := bn F L b Z S₀
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  calc
    (∑ i ∈ S, ∑ j ∈ S.erase i, W i j * ∑ k ∈ (S.erase i).erase j, T i k * B j k) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, W j i * ∑ k ∈ (S.erase j).erase i, T j k * B i k :=
      arr_rep_erase_swap S _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show W j i = W i j from arr_rep_symm F L b Z κ z j i,Finset.erase_right_comm (s := S) (a := j) (b := i)]

end ChaosF.Proofs

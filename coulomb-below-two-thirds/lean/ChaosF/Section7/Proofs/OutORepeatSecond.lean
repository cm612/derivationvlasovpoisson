module

public import ChaosF.Section7.Proofs.OutORepeatBound
public import ChaosF.Section7.Proofs.ArrRepeatSwap

/-! # Repeated source on either endpoint of the fine pair -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

private theorem out_o_rep_erase_swap {N : ℕ} (S : Finset (Fin N)) (f : Fin N → Fin N → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) = ∑ i ∈ S, ∑ j ∈ S.erase i, f j i := by
  simp_rw [← Finset.filter_ne' S,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [ne_comm]

private theorem out_o_rep_swap {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (S₀ S : Finset (Fin N)) (κ z : ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k *
          (bn F L b Z S₀ i k + bn F L b Z S₀ j k)) =
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k * bn F L b Z S₀ i k) +
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') j k * bn F L b Z S₀ i k) := by
  let W := Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T')
  let T := Tw F L b Z (Icc L.I.b L.T')
  let B := bn F L b Z S₀
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  calc
    (∑ i ∈ S, ∑ j ∈ S.erase i, W i j * ∑ k ∈ (S.erase i).erase j, T i k * B j k) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, W j i * ∑ k ∈ (S.erase j).erase i, T j k * B i k :=
      out_o_rep_erase_swap S _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show W j i = W i j from arr_rep_symm F L b Z κ z j i,Finset.erase_right_comm (s := S) (a := j) (b := i)]

theorem out_o_repeat_second (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ Λ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k *
          (bn F L b Z S₀ i k + bn F L b Z S₀ j k) ≤
        Λ * scTau L.nn^2 := by
  obtain ⟨n,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  have hd := arr_tube_data P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith)
  have hp := arr_step_degree P Bs T pad Cf cf (a+1+1)
  have he := out_o_rep_event P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith)
  refine arr_raise (arr_collect (a:=a) (arr_collect hd hp)
    (arr_collect (he 0 (by decide)) (he 1 (by decide)))) 26 4 0 n (by norm_num) ?_
  intro N hN F L b Z Λ A B c S₀ S h ho _ hA _ hpoly hdata z hz
  obtain ⟨⟨X,hX,_,_,⟨C,hC,_,_,hc⟩,K,hK,_,_,hk⟩,
    Y,hY,_,_,⟨M,hM,_,_,hm⟩,R,hR,_,_,hr⟩ := hdata
  have hw := hwin N hN F _ h
  have hb {D : ℝ} (hd : D ≤ A) := out_o_rep_bound hw ho hz ⟨hC.1,hC.2.trans hX.2⟩ ⟨hK.1,hK.2.trans hX.2⟩ hd hc hk
  rw [out_o_rep_swap,arr_rep_index F L b Z S₀ S κ z (fun i _ k => Tw F L b Z (Icc L.I.b L.T') i k),
    arr_rep_index F L b Z S₀ S κ z (fun _ j k => Tw F L b Z (Icc L.I.b L.T') j k)]
  refine (add_le_add (hb (hM.2.trans hY.2) 0 hm)
    (hb (hR.2.trans hY.2) 1 hr)).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right
  · rw [pow_zero,mul_one] at hpoly
    linarith only [hpoly]
  · exact sq_nonneg _

end ChaosF.Proofs

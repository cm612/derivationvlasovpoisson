module

public import ChaosF.Section7.Proofs.OutOHatRepeatBound
public import ChaosF.Section7.Proofs.OutOHatJoin

/-! # Repeated source on either endpoint of the fine pair -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

private theorem out_o_hat_rep_erase_swap {N : ℕ} (S : Finset (Fin N)) (f : Fin N → Fin N → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) = ∑ i ∈ S, ∑ j ∈ S.erase i, f j i := by
  simp_rw [← Finset.filter_ne' S,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [ne_comm]

private theorem out_o_hat_rep_swap {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (S₀ S : Finset (Fin N)) (κ z : ℝ)
    (hsym : ∀ i j, Ww F L false Z y κ z (Icc L.I.b L.T') i j = Ww F L false Z y κ z (Icc L.I.b L.T') j i) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L false Z y κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k *
          (bn F L false Z S₀ i k + bn F L false Z S₀ j k)) =
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L false Z y κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k * bn F L false Z S₀ i k) +
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L false Z y κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') j k * bn F L false Z S₀ i k) := by
  let W := Ww F L false Z y κ z (Icc L.I.b L.T')
  let T := Tw F L false Z (Icc L.I.b L.T')
  let B := bn F L false Z S₀
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  calc
    (∑ i ∈ S, ∑ j ∈ S.erase i, W i j * ∑ k ∈ (S.erase i).erase j, T i k * B j k) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, W j i * ∑ k ∈ (S.erase j).erase i, T j k * B i k :=
      out_o_hat_rep_erase_swap S _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show W j i = W i j from hsym j i,Finset.erase_right_comm (s := S) (a := j) (b := i)]

theorem out_o_hat_repeat_second (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ A _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k *
          (bn F L false Z S₀ i k + bn F L false Z S₀ j k) ≤ A * scTau L.nn^2 := by
  obtain ⟨n,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  have ht := out_o_hat_lift (χ:=χ) hP
    (arr_tube_data P hP Bs T pad Cf cf κ (2*((a+1)+1+1)) hκ (by linarith))
  have hd := out_o_hat_data P hP Bs T pad Cf cf κ ((a+1)+1+1) χ hχ hκ (by linarith)
  have hp := out_o_hat_lift (χ:=χ) hP (arr_step_degree P Bs T pad Cf cf (2*(a+1+1)))
  have he := out_o_hat_rep_event P hP Bs T pad Cf cf κ (a+1+1) χ hχ hκ (by linarith)
  refine out_o_hat_raise (out_o_hat_collect (out_o_hat_collect (out_o_hat_collect ht hd) hp)
    (out_o_hat_collect (he 0 (by decide)) (he 1 (by decide)))) 26 4 0 n (by norm_num) ?_
  intro N hN F L Z y Λ A B c S₀ S h ho _ hA _ hpoly hdata z hz
  obtain ⟨Q,hQ,_,_,⟨X,hX,_,_,⟨T,hT,_,_,htube⟩,D,hD,_,_,hd'⟩,Y,hY,_,_,hprices⟩ := hdata.1
  obtain ⟨Z₀,hZ₀,_,_,⟨M,hM,_,_,hsym,hm⟩,R,hR,_,_,_,hr⟩ := hdata.2
  have hw := hwin N hN F _ h
  have hok : ∃ C, L.Ok F C := ⟨_,ho.choose_spec.1⟩
  have hb {K : ℝ} (hk : K ≤ A) := out_o_hat_rep_bound hw hok hz
    ⟨hD.1,hD.2.trans (hX.2.trans hQ.2)⟩
    ⟨hY.1,hY.2.trans hQ.2⟩ hk htube hd' hprices
  rw [out_o_hat_rep_swap F L Z y S₀ S κ z (hsym z),
    out_o_hat_rep_index F L Z y S₀ S κ z (fun i _ k => Tw F L false Z (Icc L.I.b L.T') i k),
    out_o_hat_rep_index F L Z y S₀ S κ z (fun _ j k => Tw F L false Z (Icc L.I.b L.T') j k)]
  refine (add_le_add (hb (hM.2.trans hZ₀.2) 0 hm)
    (hb (hR.2.trans hZ₀.2) 1 hr)).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right
  · rw [pow_zero,mul_one] at hpoly
    linarith only [hpoly]
  · exact sq_nonneg _

end ChaosF.Proofs

module

public import ChaosF.Section7.Proofs.OutOGPoint
public import ChaosF.Section7.Proofs.OutOGTest
public import ChaosF.Section7.Proofs.OutOHatGTest

/-! # The two third-label terms of the regularised past force -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem out_o_hat_gside (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a) (r : Fin 3) (hr : r ≠ 2) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ A _ _ S =>
      (∀ z i k, Ww F L false Z y κ z (Icc L.I.b L.T') i k =
        Ww F L false Z y κ z (Icc L.I.b L.T') k i) ∧
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') (![i,j,k] r) k *
            out_o_G F L false (Z i) (Z k) ≤ A * scTau L.nn^2 := by
  have hk := zero_lt_one.trans_le hκ
  obtain ⟨n',hρ⟩ := arr_probe_scales Cf κ hk Bs
  obtain ⟨n,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  have ht := out_o_hat_lift (χ:=χ) hP
    (arr_tube_data P hP Bs T pad Cf cf κ (2*(a+1)) hκ (by linarith))
  have hd := out_o_hat_data P hP Bs T pad Cf cf κ (a+2) χ hχ hκ (by linarith)
  have he := out_o_hat_gtest P hP Bs T pad Cf cf κ (a+2) χ hχ hκ (by linarith) r hr
  have ha₂ : a+2 = (a+1)+1 := by ring
  rw [ha₂] at hd he
  have hde := out_o_hat_collect hd he
  refine out_o_hat_raise (out_o_hat_collect ht hde) 768 3 0 (n+n'+3) (by norm_num) ?_
  intro N hn F L Z y Λ A B _ S₀ S h ho _ _ _ hpoly hdata
  obtain ⟨⟨Y,hy,_,_,htube⟩,M,hm,_,_,⟨D,hD,_,_,hData⟩,E,hE,_,_,hSym,G,J,hg,hevent⟩ := hdata
  refine ⟨hSym,?_⟩
  intro z hz
  rw [pow_zero,mul_one] at hpoly
  have hw := hwin N (by omega) F _ h
  have hok : ∃ C, L.Ok F C := ⟨_,ho.choose_spec.1⟩
  have htau : 0 < scTau N := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < N by omega) : (0:ℝ) < N) _
  have hs : charge N ≤ charge N/scTau N := (le_div_iff₀ htau).mpr
    (mul_le_of_le_one_right (by unfold charge; positivity) hw.short)
  have hm' := out_o_hat_gapply (by omega) h hok hk.le (hρ N (by omega) h.two).2.2.1
    ⟨hD.1,hD.2.trans hm.2⟩ (hE.2.trans hm.2) hpoly hData
    hevent hs z hz
  rw [out_o_gscale h.two] at hm'
  apply le_trans _ hm'
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (out_o_W_nonneg ..)
  exact out_o_G_point hw hok ho.choose_spec.2.1 htube hg r hr i j k hi
    (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2

private theorem out_o_hat_gerase_swap {N : ℕ} (S : Finset (Fin N)) (f : Fin N → Fin N → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) = ∑ i ∈ S, ∑ j ∈ S.erase i, f j i := by
  simp_rw [← Finset.filter_ne' S,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [ne_comm]

theorem out_o_hat_gswap {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (S : Finset (Fin N)) (κ z : ℝ)
    (hsym : ∀ i j, Ww F L false Z y κ z (Icc L.I.b L.T') i j =
      Ww F L false Z y κ z (Icc L.I.b L.T') j i) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L false Z y κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k *
          (out_o_G F L false (Z i) (Z k) + out_o_G F L false (Z j) (Z k))) =
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L false Z y κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k * out_o_G F L false (Z i) (Z k)) +
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L false Z y κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') j k * out_o_G F L false (Z i) (Z k)) := by
  let W := Ww F L false Z y κ z (Icc L.I.b L.T')
  let T := Tw F L false Z (Icc L.I.b L.T')
  let B (i k : Fin N) := out_o_G F L false (Z i) (Z k)
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  calc
    (∑ i ∈ S, ∑ j ∈ S.erase i, W i j * ∑ k ∈ (S.erase i).erase j, T i k * B j k) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, W j i * ∑ k ∈ (S.erase j).erase i, T j k * B i k :=
      out_o_hat_gerase_swap S _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show W j i = W i j from hsym j i,Finset.erase_right_comm (s := S) (a := j) (b := i)]

theorem out_o_hat_gsecond (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ A _ _ S =>
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        out_o_sum F L false Z y κ z S
          (fun i j k => out_o_G F L false (Z i) (Z k) + out_o_G F L false (Z j) (Z k))
            ≤ A * scTau L.nn^2 := by
  have ht := out_o_hat_gside P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith)
  refine out_o_hat_raise (out_o_hat_collect (ht 0 (by decide)) (ht 1 (by decide))) 2 1 0 0 (by norm_num) ?_
  intro N _ F L Z y Λ A B _ S₀ S _ _ _ _ _ hpoly hdata z hz
  obtain ⟨⟨Y,hy,_,_,hSym,h₁⟩,M,hm,_,_,_,h₂⟩ := hdata
  unfold out_o_sum
  rw [out_o_hat_gswap F L Z y S κ z (hSym z)]
  apply le_trans (add_le_add (h₁ z hz) (h₂ z hz))
  rw [← add_mul]
  rw [pow_zero,pow_one,mul_one] at hpoly
  exact mul_le_mul_of_nonneg_right (by linarith [hy.2,hm.2]) (sq_nonneg _)

end ChaosF.Proofs

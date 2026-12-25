module

public import ChaosF.Section7.Proofs.OutOGPoint
public import ChaosF.Section7.Proofs.OutOGTest

/-! # The two third-label terms of the regularised past force -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem out_o_gside (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0<a) (r : Fin 3) (hr : r ≠ 2) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ A _ _ S => L.Outer →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') (![i,j,k] r) k *
            out_o_G F L b (Z i) (Z k) ≤ A * scTau L.nn^2 := by
  have hk := zero_lt_one.trans_le hκ
  obtain ⟨n',hρ⟩ := arr_probe_scales Cf κ hk Bs
  obtain ⟨n,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  have ht := arr_tube_data P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  have he := out_o_gtest P hP Bs T pad Cf cf κ (a+1) hκ (by linarith) r hr
  refine arr_raise (arr_collect ht he) 768 3 0 (n+n'+3) (by norm_num) ?_
  intro N hn F L b Z Λ A B _ S₀ S h ho _ _ _ hpoly hdata houter z hz
  obtain ⟨⟨Y,hy,_,_,htube⟩,M,hm,_,_,G,J,hg,hevent⟩ := hdata
  rw [pow_zero,mul_one] at hpoly
  have hw := hwin N (by omega) F _ h
  have htau : 0 < scTau N := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < N by omega) : (0:ℝ) < N) _
  have hs : charge N ≤ charge N/scTau N := (le_div_iff₀ htau).mpr
    (mul_le_of_le_one_right (by unfold charge; positivity) hw.short)
  have hm' := out_o_gapply (by omega) h ho hk.le (hρ N (by omega) h.two).2.2.1 hy hm.2 hpoly htube
    hevent hs z hz
  rw [out_o_gscale h.two] at hm'
  apply le_trans _ hm'
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (arr_ext_W_nn ..)
  exact out_o_G_point hw ho houter htube hg r hr i j k hi
    (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2

private theorem out_o_gerase_swap {N : ℕ} (S : Finset (Fin N)) (f : Fin N → Fin N → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) = ∑ i ∈ S, ∑ j ∈ S.erase i, f j i := by
  simp_rw [← Finset.filter_ne' S,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [ne_comm]

theorem out_o_gswap {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (S : Finset (Fin N)) (κ z : ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k *
          (out_o_G F L b (Z i) (Z k) + out_o_G F L b (Z j) (Z k))) =
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k * out_o_G F L b (Z i) (Z k)) +
      (∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') j k * out_o_G F L b (Z i) (Z k)) := by
  let W := Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T')
  let T := Tw F L b Z (Icc L.I.b L.T')
  let B (i k : Fin N) := out_o_G F L b (Z i) (Z k)
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  calc
    (∑ i ∈ S, ∑ j ∈ S.erase i, W i j * ∑ k ∈ (S.erase i).erase j, T i k * B j k) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, W j i * ∑ k ∈ (S.erase j).erase i, T j k * B i k :=
      out_o_gerase_swap S _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show W j i = W i j from arr_rep_symm F L b Z κ z j i,Finset.erase_right_comm (s := S) (a := j) (b := i)]

theorem out_o_gsecond (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0<a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ A _ _ S => L.Outer →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        out_o_sum F L b Z (ypos F L b Z) κ z S
          (fun i j k => out_o_G F L b (Z i) (Z k) + out_o_G F L b (Z j) (Z k))
            ≤ A * scTau L.nn^2 := by
  have ht := out_o_gside P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  refine arr_raise (arr_collect (ht 0 (by decide)) (ht 1 (by decide))) 2 1 0 0 (by norm_num) ?_
  intro N _ F L b Z Λ A B _ S₀ S h ho _ _ _ hpoly hdata houter z hz
  obtain ⟨⟨Y,hy,_,_,h₁⟩,M,hm,_,_,h₂⟩ := hdata
  unfold out_o_sum
  rw [out_o_gswap]
  apply le_trans (add_le_add (h₁ houter z hz) (h₂ houter z hz))
  rw [← add_mul]
  rw [pow_zero,pow_one,mul_one] at hpoly
  exact mul_le_mul_of_nonneg_right (by linarith [hy.2,hm.2]) (sq_nonneg _)

end ChaosF.Proofs

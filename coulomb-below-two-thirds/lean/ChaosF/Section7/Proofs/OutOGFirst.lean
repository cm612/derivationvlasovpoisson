module

public import ChaosF.Section7.Proofs.OutODSum
public import ChaosF.Section7.Proofs.OutOGDirect
public import ChaosF.Section7.Proofs.OutOGSecond
public import ChaosF.Section7.Proofs.OutODrowPoint
public import ChaosF.Section7.Proofs.OutOUnitSum

/-! # The first repeated pair and the combined past-force allowance -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set Classical

theorem out_o_gfirst (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0<a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ A _ _ S => L.Outer →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        out_o_sum F L b Z (ypos F L b Z) κ z S
          (fun i j _ => out_o_G F L b (Z i) (Z j)) ≤ A * scTau L.nn^2 := by
  obtain ⟨n,hd⟩ := out_o_G_direct P hP Bs T pad Cf cf κ
  refine arr_raise (out_o_dsum P hP Bs T pad Cf cf κ a hκ ha) 100 1 0 n (by norm_num) ?_
  intro N hn F L b Z Λ A B _ S₀ S h ho _ _ _ hpoly hdata houter z hz
  rw [pow_zero,pow_one,mul_one] at hpoly
  have hI : L.I.InTime F.E.T := by
    obtain ⟨_,hok⟩ := ho
    exact ⟨h.ok.start.trans hok.start,hok.order,hok.suffix.trans (hok.stop.trans h.ok.stop),hok.len⟩
  have hR : 0 < scRf N := Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (show 0 < N by have := h.two; omega)) _
  have hg := (out_o_G_bounds F L b h.env hI (hR.trans_le (out_o_G_rr h.two L houter))).2
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hdata houter z hz)
    (show (0:ℝ) ≤ 100 by norm_num)).trans ?_)
  · unfold out_o_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hf : Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j
    · have hgj : out_o_G F L b (Z i) (Z j) ≤ 100*out_o_direct F L b Z i j :=
        hd F N L b hn h ho houter Z i j z hf
      rw [← Finset.sum_mul]
      have hm := mul_le_mul
        (Finset.sum_le_sum (s := (S.erase i).erase j) fun k _ => out_o_unit_tw_le Z h ho i k)
        hgj (hg (Z i) (Z j)).1 (Finset.sum_nonneg fun k _ => out_o_tw_nonneg ..)
      exact (mul_le_mul_of_nonneg_left hm (out_o_W_nonneg F L b Z _ _ _ i j)).trans_eq (by ring)
    · simp only [Ww,ite_eq_right hf,zero_mul,mul_zero,le_refl]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hpoly]) (sq_nonneg _)

theorem out_o_grep (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0<a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ A _ _ S => L.Outer →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        out_o_sum F L b Z (ypos F L b Z) κ z S (out_o_Grep F L b Z) ≤ A * scTau L.nn^2 := by
  have hf := out_o_gfirst P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  have hs := out_o_gsecond P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  refine arr_raise (arr_collect hf hs) 3 1 0 0 (by norm_num) ?_
  intro N _ F L b Z Λ A B _ S₀ S h ho _ _ _ hpoly hdata houter z hz
  obtain ⟨⟨Y,hy,_,_,h₁⟩,M,hm,_,_,h₂⟩ := hdata
  unfold out_o_Grep
  rw [out_o_sum_add,out_o_sum_mul]
  apply le_trans (add_le_add (h₁ houter z hz)
    (mul_le_mul_of_nonneg_left (h₂ houter z hz) (by norm_num : (0:ℝ) ≤ 2)))
  rw [← mul_assoc,← add_mul]
  rw [pow_zero,pow_one,mul_one] at hpoly
  exact mul_le_mul_of_nonneg_right (by linarith [hy.2,hm.2]) (sq_nonneg _)

end ChaosF.Proofs

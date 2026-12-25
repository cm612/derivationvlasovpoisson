module

public import ChaosF.Section7.Proofs.OutOGMean
public import ChaosF.Section7.Proofs.OutOGPair
public import ChaosF.Section7.Proofs.ArrRepeatPoint

/-! # The repeated exterior term lies below the shifted probe floor -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

theorem out_o_G_rr {N : ℕ} (hn : 2 ≤ N) (L : Restart N) (hO : L.Outer) :
    scRf N ≤ rr L := by
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp := zero_lt_one.trans_le hN₁
  have he : rr L = (N:ℝ)^(-(0.4989675:ℝ)) := by
    rw [rr,hO.1]
    unfold dPlus sch1 scLam powScale
    conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one (N:ℝ)]
    rw [← Real.rpow_add hNp, ← Real.rpow_mul hNp.le, ← Real.rpow_sub hNp]
    congr 1
    norm_num [eta]
  rw [he]
  exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [eta])

theorem out_o_G_point {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {pad Cf cf κ A : ℝ}
    {Z : Config N} {S : Finset (Fin N)} (h : arr_WindowSetup F (L.I.from' b) N pad Cf cf)
    (ho : ∃ M, L.Ok F M) (houter : L.Outer) (htube : arr_TubeData F L b Z κ A S)
    {G J : Finset ℝ} (hg : arr_RepGrid N G J) (r : Fin 3) (hr : r ≠ 2)
    (i j k : Fin N) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
    Tw F L b Z (Icc L.I.b L.T') (![i,j,k] r) k * out_o_G F L b (Z i) (Z k) ≤
      out_o_floor N (out_o_GH F L b r G J) (Z k) (fun d => Z (![i,j] d)) := by
  let a := (![i,j,k] : Fin 3 → Fin N) r
  let w := fun d => Z (![i,j] d)
  have ha : a ∈ S := by
    fin_cases r
    · exact hi
    · exact hj
    · exact (hr rfl).elim
  have hN : 2 ≤ N := by have := h.pop; omega
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp := zero_lt_one.trans_le hN₁
  obtain ⟨M,hok⟩ := ho
  have ht : L.I.InTime F.E.T := ⟨h.start.trans hok.start,hok.order,
    hok.suffix.trans (hok.stop.trans h.stop),hok.len⟩
  have hrR := out_o_G_rr hN L houter
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hNp _
  have hrr := hR.trans_le hrR
  have hqR : charge N ≤ scRf N := by
    change (N:ℝ)⁻¹ ≤ _
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [eta])
  have hqrr := hqR.trans hrR
  obtain ⟨_,hG⟩ := out_o_G_bounds F L b h.env ht hrr
  have hh := (arr_ext_scales L hN ⟨M,hok⟩).2.2.1
  have hscale (x z : Phase) : out_o_G F L b x z ≤ (N:ℝ)^2 := by
    calc
      _ ≤ charge N*L.I.h/(rr L)^2 := (hG x z).2
      _ ≤ 1/(rr L)^2 := div_le_div_of_nonneg_right
        ((mul_le_of_le_one_right (inv_nonneg.mpr hNp.le) hh).trans (inv_le_one_of_one_le₀ hN₁)) (by positivity)
      _ ≤ 1/(charge N)^2 := div_le_div_of_nonneg_left zero_le_one
        (pow_pos (inv_pos.mpr hNp) 2)
        (pow_le_pow_left₀ (inv_nonneg.mpr hNp.le) hqrr 2)
      _ = _ := by unfold charge; simp
  change Tw F L b Z (Icc L.I.b L.T') a k * out_o_G F L b (Z i) (Z k) ≤
    out_o_floor N (out_o_GH F L b r G J) (Z k) w
  apply out_o_le_floor
  · exact ((mul_le_of_le_one_left (hG _ _).1 (min_le_left _ _)).trans
      (hscale _ _)).trans (pow_le_pow_right₀ hN₁ (by decide))
  intro ξ hξ
  let w' := Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2)
  let v : Fin 3 → Phase := ![w' 0,w' 1,Z k]
  have hzero : w' 0 = Z i := Function.update_of_ne (by decide) _ _
  have hone : w' 1 = ((Z j).1+scRf N • ξ,(Z j).2) := Function.update_self _ _ _
  have hv : ‖Z a - v r‖ ≤ 3*scRf N := by
    fin_cases r
    · change ‖Z i-w' 0‖ ≤ _
      rw [hzero,sub_self,norm_zero]
      positivity
    · change ‖Z j-w' 1‖ ≤ _
      rw [hone,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
      rw [show (Z j).1-((Z j).1+scRf N • ξ) = -(scRf N • ξ) by abel,norm_neg,norm_smul,
        Real.norm_of_nonneg hR.le]
      exact max_le (by nlinarith only [mul_le_mul_of_nonneg_left hξ hR.le]) (by positivity)
    · exact (hr rfl).elim
  have hbox (t : ℝ) (ht : t ∈ Icc F.α F.θ) := arr_rep_box h htube i k hi hk t ht
  have hPast := out_o_G_majorant h hok.order (arr_rep_time hN hok).1.le hok.start
    (hok.suffix.trans hok.stop) hg houter hrR (Z i) (Z k) hbox
  have hbox' (t : ℝ) (ht : t ∈ Icc L.I.b L.T') :=
    arr_rep_box h htube a k ha hk t ⟨hok.start.trans (hok.order.trans ht.1),ht.2.trans hok.stop⟩
  have hTw := out_o_repeat_tw h Z a k (v r) L.I.b L.T' (hok.start.trans hok.order)
    hok.stop hv hbox' J hg.matrix hg.cover'
  have hTw₀ : 0 ≤ Tw F L b Z (Icc L.I.b L.T') a k := by
    unfold Tw Pred.Bw
    exact le_min zero_le_one (mul_nonneg (by unfold charge scTau powScale; positivity)
      (integral_nonneg fun t => by unfold scRf powScale; positivity))
  rw [ENNReal.ofReal_mul hTw₀]
  change _ ≤ out_o_majorant F L b r G J v
  unfold out_o_majorant
  change _ ≤ (∑ r' ∈ G, ENNReal.ofReal (32*charge N/r'^2) *
      signedOcc F.E.φ (L.I.from' b) (L.I.a-L.I.h) L.I.b (w' 0) (4*r') (Z k)) *
    (∑ v' ∈ J, ENNReal.ofReal (8*charge N*scTau N/v'^3) *
      signedOcc F.E.φ (L.I.from' b) L.I.b L.T' (v r) (8*v') (Z k))
  rw [hzero,mul_comm]
  exact mul_le_mul' hPast hTw

end ChaosF.Proofs

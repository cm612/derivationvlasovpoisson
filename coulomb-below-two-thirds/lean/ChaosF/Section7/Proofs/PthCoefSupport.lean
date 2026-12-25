module

public import ChaosF.Section7.Proofs.PthShiftSmall
public import ChaosF.Section6.Proofs.PairCapFast
public import ChaosF.Section6.Proofs.PairCap

/-! # Each fine visit yields a close encounter of the reference paths -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7

theorem pth_coef_radius (κ : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → κ * scRho N ≤ scRf N := by
  obtain ⟨N₀,h⟩ := pth_log_small κ (63832 * eta) 0 (by norm_num [eta])
  refine ⟨N₀,fun N hn hN => ?_⟩
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hκ := h N hn
  rw [pow_zero,mul_one] at hκ
  have hρ : 0 < scRho N := Real.rpow_pos_of_pos hp _
  rw [← le_div_iff₀ hρ]
  unfold scRf scRho powScale
  rw [← Real.rpow_sub hp]
  convert (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp (hκ.trans (by norm_num : (1:ℝ)/2 ≤ 1)) using 1
  norm_num [eta]

theorem pth_coef_support {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N}
    {U : Fin N → ℝ → Pos} {κ z : ℝ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (hN : 2 ≤ N) (hP : P.Ok) (back : Bool) (h : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hab : L.I.a ≤ L.I.b) (ha : F.α ≤ L.I.a) (hb : L.T' ≤ F.θ)
    (hκ : 0 ≤ κ) (hρ : κ * scRho N ≤ scRf N) (hz : z ≤ scRho N)
    (i j : Fin N)
    (hq : 0 < mu F L Z false i j → ∀ t ∈ Icc L.I.b L.T',
      ‖dzQ F L U (Z L.I.a) i j t‖ ≤ scRf N)
    (hvisit : Fine F L back (Z (L.I.from' back)) (yv F L Z U back) κ z (Icc L.I.b L.T') i j) :
    ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) (Z (L.I.from' back)) i j t).1‖ ≤ 20 * scRf N := by
  obtain ⟨_,_,t,ht,hv⟩ := hvisit
  have ht' : t ∈ Icc (L.I.from' back) F.θ :=
    ⟨(show L.I.from' back ≤ L.I.b by cases back <;> simp [Step.from',hab]).trans ht.1,
      ht.2.trans hb⟩
  refine ⟨t, ⟨(ha.trans hab).trans ht.1, ht'.2⟩, ?_⟩
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have h₁ := hv.trans ((mul_le_mul_of_nonneg_left hz hκ).trans hρ)
  have h₂ := (cap_pred_rel_errors _ (Z (L.I.from' back)) P Bs T pad Cf cf h i j t ht').1
  have h₃ : ‖ypos F L back (Z (L.I.from' back)) i j t‖ ≤ 2 * scRf N := by
    unfold yv at h₁
    split at h₁
    · rw [add_zero] at h₁
      linarith
    · rename_i hn
      have hprof : F.P.Ok := h.prof ▸ hP
      have hm : 0 < mu F L Z false i j :=
        lt_of_le_of_ne (cap_mult_unit L.I.a (Z L.I.a) hprof i j).1 (fun he => (not_or.mp hn).2 he.symm)
      have hq' := hq hm t ht
      have hi := norm_sub_le
        (ypos F L back (Z (L.I.from' back)) i j t + dzQ F L U (Z L.I.a) i j t)
        (dzQ F L U (Z L.I.a) i j t)
      rw [add_sub_cancel_right] at hi
      linarith
  unfold ypos at h₃
  have hx := norm_sub_le (F.dz (L.I.from' back) (Z (L.I.from' back)) i j t).1
    ((F.dz (L.I.from' back) (Z (L.I.from' back)) i j t).1 -
      (F.rel (L.I.from' back) (Z (L.I.from' back)) i j t).1)
  rw [sub_sub_cancel] at hx
  linarith

end ChaosF.Proofs

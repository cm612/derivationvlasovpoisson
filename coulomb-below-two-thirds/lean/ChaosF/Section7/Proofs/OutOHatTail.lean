module

public import ChaosF.Section7.Proofs.OutOHatRows
public import ChaosF.Section7.Proofs.OutOTailTest

/-! # Both tail terms on the translated array -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set

def out_o_hat_Repeat (κ : ℝ) : arr_hat_Query :=
  fun F L Z y _ A _ _ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
    out_o_sum F L false Z y κ z S (out_o_Grep F L false Z) ≤ A * scTau L.nn^2

theorem out_o_hat_drow_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a)
    (hg : arr_hat_On P Bs T pad Cf cf (a+1) χ (out_o_hat_Repeat κ)) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ A _ _ S =>
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        out_o_sum F L false Z y κ z S
          (fun i _ k => Drow F L false Z i + Drow F L false Z k) ≤ A * out_o_budget L := by
  have hc := out_o_hat_drow_control P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith)
  refine out_o_hat_raise (out_o_hat_collect hc hg) 1 1 0 0 (by norm_num) ?_
  intro N _ F L Z y Λ A B _ S₀ S h ho _ _ hab _ hdata z hz
  have houter := ho.choose_spec.2.1
  have hok : ∃ D, L.Ok F D := ⟨_,ho.choose_spec.1⟩
  obtain ⟨⟨Y,hy,_,_,h₁⟩,M,hm,_,_,h₂⟩ := hdata
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hl : 0 ≤ scLam N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply le_trans (out_o_drow_sum F L false Z y κ z S h hok houter hz h₁ (h₂ z hz))
  rw [out_o_budget,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hy.2.trans hab) (by positivity))
    (mul_le_mul_of_nonneg_right (hm.2.trans hab) (sq_nonneg _))

theorem out_o_hat_imp_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a)
    (hg : arr_hat_On P Bs T pad Cf cf (a+1) χ (out_o_hat_Repeat κ)) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ A _ _ S =>
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        out_o_sum F L false Z y κ z S
          (fun i _ k => max 0 (‖jimp F L χ (L.I.a) Z i‖ - T0 L) + max 0 (‖jimp F L χ (L.I.a) Z k‖ - T0 L)) ≤ A * out_o_budget L := by
  obtain ⟨C,hC,hbias⟩ := out_o_tail_bias χ hχ pad Cf cf
  obtain ⟨n,hscale⟩ := out_o_tail_scales C
  have hc := out_o_hat_impulse_control P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith)
  refine out_o_hat_raise (out_o_hat_collect hc hg) 100 1 0 n (by norm_num) ?_
  intro N hN F L Z y Λ A B _ S₀ S h ho _ _ hab hpoly hdata z hz
  have houter := ho.choose_spec.2.1
  have hok : ∃ D, L.Ok F D := ⟨_,ho.choose_spec.1⟩
  obtain ⟨⟨Y,hy,_,_,h₁⟩,M,hm,_,_,h₂⟩ := hdata
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hl : 0 ≤ scLam N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hn,hh,_,hq,_,_,hsc,he⟩ := hscale hN L houter
  obtain ⟨D,hD⟩ := hok
  have ht : L.I.InTime F.E.T :=
    ⟨h.ok.start.trans hD.start,hD.order,hD.suffix.trans (hD.stop.trans h.ok.stop),hD.len⟩
  have hb := hbias hn F.E L.I h.env ht (rr L) (he F h.env.beta) hq false
  apply le_trans (out_o_imp_sum F L false Z y κ z S h ⟨D,hD⟩ χ hχ hC hn hh hq hsc hb hz
    h₁ (h₂ z hz))
  rw [out_o_budget,mul_add,← mul_assoc (100:ℝ)]
  rw [pow_one,pow_zero,mul_one] at hpoly
  exact add_le_add (mul_le_mul_of_nonneg_right (hy.2.trans hab) (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith only [hm.2,hpoly]) (sq_nonneg _))

theorem out_o_hat_tail_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (hg : arr_hat_On P Bs T pad Cf cf (a+1+1) χ (out_o_hat_Repeat κ)) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ _ c _ S =>
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), scTau L.nn *
        out_o_sum F L false Z y κ z S (fun i _ k =>
          max 0 (‖jimp F L χ (L.I.a) Z i‖ - T0 L) +
          max 0 (‖jimp F L χ (L.I.a) Z k‖ - T0 L) + Drow F L false Z i + Drow F L false Z k)
          ≤ tiny L c := by
  have hi := out_o_hat_imp_test P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith) hg
  have hd := out_o_hat_drow_test P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith) hg
  intro Cl ml Ct mt
  obtain ⟨C,c,hC,hc,m,n,hgood⟩ := out_o_hat_collect hi hd Cl ml Ct mt
  obtain ⟨n',hsc⟩ := out_o_scale (C+C) m (by positivity)
  refine ⟨C,eta,hC,by norm_num [eta],m,n+n',?_⟩
  intro F N L hn h hok
  refine arr_hat_mono (hgood F N L (by omega) h hok) ?_
  intro Zh ξ hZ Z S₀ hpr hr
  obtain ⟨O,hO,ht⟩ := hZ S₀ hpr hr
  refine ⟨O,hO,?_⟩
  intro S hS z hz
  have ho := hok.2.1
  obtain ⟨⟨A,hA,_,_,h₁⟩,B,hB,_,_,h₂⟩ := ht S hS
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hl : 0 ≤ scLam N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hs : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hu : 0 ≤ out_o_budget L := by unfold out_o_budget; positivity
  refine le_trans ?_ (hsc (by omega) L ho)
  apply mul_le_mul_of_nonneg_left _ hτ
  let I := fun i => max 0 (‖jimp F L χ (L.I.a) Z i‖ - T0 L)
  have he (i k) : I i + I k + Drow F L false Z i + Drow F L false Z k =
      I i + I k + (Drow F L false Z i + Drow F L false Z k) := add_assoc _ _ _
  change out_o_sum F L false Z (arr_hat_y F L χ Zh Z) κ z S (fun i _ k =>
    I i + I k + Drow F L false Z i + Drow F L false Z k) ≤ _
  simp_rw [he]
  rw [out_o_sum_add,add_mul C C,add_mul]
  exact add_le_add ((h₁ z hz).trans (mul_le_mul_of_nonneg_right hA.2 hu))
    ((h₂ z hz).trans (mul_le_mul_of_nonneg_right hB.2 hu))

end ChaosF.Proofs

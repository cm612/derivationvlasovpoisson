module

public import ChaosF.Section7.Proofs.OutODrowSum
public import ChaosF.Section7.Proofs.OutOImpPoint
public import ChaosF.Section7.Proofs.OutOTailControl
public import ChaosF.Section7.Proofs.OutORows
public import ChaosF.Section7.Proofs.OutOScale

/-! # Recovering both full impulse tails from their partial prices -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory S6 S7 Set Classical

theorem out_o_imp_sum {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ z : ℝ) (S : Finset (Fin N))
    {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf A B : ℝ}
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : ∃ A, L.Ok F A)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {C : ℝ} (hC : 0 < C) (hn : 3 ≤ N)
    (hh : 0 < L.I.h) (hq : charge N ≤ rr L) (hscale : C*L.I.h*rr L ≤ T0 L/2)
    (hbias : ∀ (x : Phase) (w : ℝ → ℝ) (u : ℝ), u ∈ Icc L.I.a L.I.b → |w u| ≤ 1 →
      ‖((N:ℝ)-3) • (∫ z, out_o_tail_g F.E L.I b χ (rr L) w x u z
          ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) -
        w u • ChaosF.E F.E.f u (F.E.φ u (L.I.from' b) x).1‖ ≤ C*rr L)
    (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hc : out_o_YControl F L b Z y κ S (out_o_impulse_row F L b χ) A)
    (hg : out_o_sum F L b Z y κ z S (out_o_Grep F L b Z) ≤ B * scTau N^2) :
    out_o_sum F L b Z y κ z S (fun i _ k => max 0 (‖jimp F L χ (L.I.from' b) Z i‖ - T0 L) + max 0 (‖jimp F L χ (L.I.from' b) Z k‖ - T0 L)) ≤
      A*(N*scTau N^3*L.sq/scLam N) + 100*(B*scTau N^2) := by
  obtain ⟨_,hok⟩ := ho
  have hI : L.I.InTime F.E.T :=
    ⟨h.ok.start.trans hok.start,hok.order,hok.suffix.trans (hok.stop.trans h.ok.stop),hok.len⟩
  let U (i _ k : Fin N) := max 0 (‖jimp F L χ (L.I.from' b) Z i‖ - T0 L) + max 0 (‖jimp F L χ (L.I.from' b) Z k‖ - T0 L)
  let V := out_o_Grep F L b Z
  let p (i j k : Fin N) := scLam N * (U i j k + (-100) * V i j k)
  let D := out_o_sum F L b Z y κ z S
  have hp : D p ≤ A*(N*scTau N^3*L.sq) := by
    apply hc z hz
    intro i _ j hj k hk J K hd hu
    unfold p U V
    rw [neg_mul,← sub_eq_add_neg]
    exact out_o_imp_point F L b Z h.env hI χ hχ hn hh hq hC.le hscale hbias i j k
      (Finset.mem_erase.mp hj).1.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
      (Finset.mem_erase.mp hk).1.symm J K hd hu
  have he : D p = scLam N * (D U + (-100) * D V) := by
    unfold p D
    rw [out_o_sum_mul,out_o_sum_add,out_o_sum_mul]
  have hl : 0 < scLam N := Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (show 0 < N by have := h.two; omega)) _
  rw [he,← le_div_iff₀' hl] at hp
  change D V ≤ B * scTau N^2 at hg
  change D U ≤ _
  rw [← mul_div_assoc]
  linarith only [hp,hg]

theorem out_o_imp_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ A _ _ S => L.Outer →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        out_o_sum F L b Z (ypos F L b Z) κ z S
          (fun i _ k => max 0 (‖jimp F L χ (L.I.from' b) Z i‖ - T0 L) + max 0 (‖jimp F L χ (L.I.from' b) Z k‖ - T0 L)) ≤ A * out_o_budget L := by
  obtain ⟨C,hC,hbias⟩ := out_o_tail_bias χ hχ pad Cf cf
  obtain ⟨n,hscale⟩ := out_o_tail_scales C
  have hc := out_o_impulse_control P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith)
  have hg := out_o_grep P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  refine arr_raise (arr_collect hc hg) 100 1 0 n (by norm_num) ?_
  intro N hN F L b Z Λ A B _ S₀ S h ho _ _ hab hpoly hdata houter z hz
  obtain ⟨⟨Y,hy,_,_,h₁⟩,M,hm,_,_,h₂⟩ := hdata
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hl : 0 ≤ scLam N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hn,hh,_,hq,_,_,hsc,he⟩ := hscale hN L houter
  obtain ⟨D,hD⟩ := ho
  have ht : L.I.InTime F.E.T :=
    ⟨h.ok.start.trans hD.start,hD.order,hD.suffix.trans (hD.stop.trans h.ok.stop),hD.len⟩
  have hb := hbias hn F.E L.I h.env ht (rr L) (he F h.env.beta) hq b
  apply le_trans (out_o_imp_sum F L b Z _ κ z S h ⟨D,hD⟩ χ hχ hC hn hh hq hsc hb hz
    (h₁ houter) (h₂ houter z hz))
  rw [out_o_budget,mul_add,← mul_assoc (100:ℝ)]
  rw [pow_one,pow_zero,mul_one] at hpoly
  exact add_le_add (mul_le_mul_of_nonneg_right (hy.2.trans hab) (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith only [hm.2,hpoly]) (sq_nonneg _))

end ChaosF.Proofs

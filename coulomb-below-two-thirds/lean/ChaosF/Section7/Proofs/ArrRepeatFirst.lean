module

public import ChaosF.Section7.Proofs.ArrDirectLight
public import ChaosF.Section7.Proofs.ArrDirectHeavy
public import ChaosF.Section7.Proofs.ArrDirectScale
public import ChaosF.Section7.Proofs.ArrDirectEvent
public import ChaosF.Section7.Proofs.ArrDirectSplit
public import ChaosF.Section7.Proofs.ArrLightRows
public import ChaosF.Section7.Proofs.ArrRepeatPoint

/-! # Direct partner with a distinct matrix label -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem arr_repeat_first (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ Λ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir L.nn ≤ L.I.pr F.E b (Z i) (Z j)),
        Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * bn F L b Z S₀ i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc F.α F.θ) i k ≤ Λ * scTau L.nn ^ 2 := by
  obtain ⟨n,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  obtain ⟨m,hsc⟩ := arr_probe_scales Cf κ (by linarith) Bs
  have hd := arr_tube_data P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith)
  have hb := arr_light_rows P Bs T pad Cf cf (a+1+1) (by linarith)
  have hp := arr_direct_one_event P hP Bs T pad Cf cf κ (a+1+1) (by linarith) (by linarith)
  have ht := arr_direct_three_event P hP Bs T pad Cf cf κ (a+1+1) (by linarith) (by linarith)
  refine arr_raise (arr_collect (a:=a) (arr_collect hd hb) (arr_collect hp ht))
    14 4 0 (n+m) (by norm_num) ?_
  intro N hN F L b Z Λ A B c S₀ S h ho _ hA _ hpoly hdata z hz
  obtain ⟨⟨U,hU,_,_,⟨R,hR,_,_,hr⟩,V,hV,_,_,hv⟩,Y,hY,_,_,
    ⟨C,hC,_,_,hc⟩,K,hK,_,_,D,hD,X,hX,hx⟩ := hdata
  have hw := hwin N (by omega) F _ h
  have hρ := (hsc N (by omega) h.two).2.2.1
  have ht' : 0 < scTau N := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < N by have := h.two; omega) : (0:ℝ) < N) _
  have hbn (i j : Fin N) : 0 ≤ bn F L b Z S₀ i j := by
    obtain ⟨_,hok⟩ := ho
    have ht : L.I.InTime F.E.T :=
      ⟨hw.start.trans hok.start,hok.order,(hok.suffix.trans hok.stop).trans hw.stop,hok.len⟩
    obtain ⟨hh,hh'⟩ := arr_rep_time h.two hok
    unfold bn
    split
    · exact (arr_rep_pb h.two hw.env ht hh (hh'.trans hw.short) b (Z i) (Z j)).1
    · exact le_rfl
  have h₁ := arr_direct_light F L b Z S₀ S κ z R C hz hw.short hr h ho
    (by linarith) hρ hc
  have h₂ := arr_direct_heavy F L b Z S₀ S κ z R V D (X*scTau N^2) hz ht' hr hv hx
  refine (arr_direct_split F L b Z S₀ S κ z V ht' hv hbn).trans
    ((add_le_add (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hV.1.le (sq_nonneg _))) h₂).trans ?_)
  rw [pow_zero,mul_one] at hpoly
  exact (arr_direct_scale ⟨hR.1,hR.2.trans hU.2⟩ ⟨hV.1,hV.2.trans hU.2⟩
    ⟨hC.1,hC.2.trans hY.2⟩ ⟨hD.1,hD.2.trans (hK.2.trans hY.2)⟩
    ⟨hX.1,hX.2.trans (hK.2.trans hY.2)⟩).trans
      (mul_le_mul_of_nonneg_right hpoly (sq_nonneg _))

end ChaosF.Proofs

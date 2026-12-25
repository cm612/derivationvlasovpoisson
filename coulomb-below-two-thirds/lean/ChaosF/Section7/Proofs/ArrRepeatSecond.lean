module

public import ChaosF.Section7.Proofs.ArrRepeatBound
public import ChaosF.Section7.Proofs.ArrRepeatSwap

/-! # Repeated source on either endpoint of the fine pair -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem arr_repeat_second (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ Λ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc F.α F.θ) i k *
          (bn F L b Z S₀ i k + bn F L b Z S₀ j k) ≤
        Λ * (scTau L.nn * (scTau L.nn + scTau L.nn * L.I.h / scRf L.nn)) := by
  obtain ⟨n,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  have hd := arr_tube_data P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith)
  have hp := arr_step_degree P Bs T pad Cf cf (a+1+1)
  have he := arr_rep_event P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith)
  refine arr_raise (arr_collect (a:=a) (arr_collect hd hp)
    (arr_collect (he 0 (by decide)) (he 1 (by decide)))) 26 4 0 n (by norm_num) ?_
  intro N hN F L b Z Λ A B c S₀ S h ho _ hA _ hpoly hdata z hz
  obtain ⟨⟨X,hX,_,_,⟨C,hC,_,_,hc⟩,K,hK,_,_,hk⟩,
    Y,hY,_,_,⟨M,hM,_,_,hm⟩,R,hR,_,_,hr⟩ := hdata
  have hw := hwin N hN F _ h
  have hb {D : ℝ} (hd : D ≤ A) := arr_rep_bound hw ho hz ⟨hC.1,hC.2.trans hX.2⟩ ⟨hK.1,hK.2.trans hX.2⟩ hd hc hk
  rw [arr_rep_swap,arr_rep_index F L b Z S₀ S κ z (fun i _ k => Tw F L b Z (Icc F.α F.θ) i k),
    arr_rep_index F L b Z S₀ S κ z (fun _ j k => Tw F L b Z (Icc F.α F.θ) j k)]
  refine (add_le_add (hb (hM.2.trans hY.2) 0 hm)
    (hb (hR.2.trans hY.2) 1 hr)).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right
  · rw [pow_zero,mul_one] at hpoly
    linarith only [hpoly]
  · obtain ⟨_,hok⟩ := ho
    have hh := (arr_rep_time h.two hok).1
    have ht : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hR' : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    change 0 ≤ scTau N * (scTau N + scTau N * L.I.h / scRf N)
    positivity

end ChaosF.Proofs

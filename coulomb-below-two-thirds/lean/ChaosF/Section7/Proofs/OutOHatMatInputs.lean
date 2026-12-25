module

public import ChaosF.Section7.Proofs.OutOHatMatFinish
public import ChaosF.Section7.Proofs.OutOHatConstant
public import ChaosF.Section7.Proofs.OutOHatGrep
public import ChaosF.Section7.Proofs.OutOHatNearField
public import ChaosF.Section7.Proofs.OutOHatFour
public import ChaosF.Section7.Proofs.OutOHatFiveTest

@[expose] public section
namespace ChaosF.Proofs

open Set S6 S7 Classical

set_option maxHeartbeats 650000 in
theorem out_o_hat_mat_inputs (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1≤κ) (ha : 0<a)
    (hf : arr_hat_On P Bs T pad Cf cf (a+1+1+1+1+1+1) χ (out_o_hat_Partner κ)) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y Λ A _ S₀ S => RList F L false Z Λ S₀ →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), OutOHatInputs F L Z y κ z A S₀ S := by
  have hu := out_o_hat_unit P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith)
  have hr := out_o_hat_grep P hP Bs T pad Cf cf κ (a+1+1+1) χ hχ hκ (by linarith)
  have hd := out_o_hat_drow_test P hP Bs T pad Cf cf κ (a+1+1) χ hχ hκ (by linarith) hr
  have hn := out_o_hat_near_one P hP Bs T pad Cf cf κ (a+1+1+1+1) χ hχ hκ (by linarith) hf
  have hfour := out_o_hat_four_test P hP Bs T pad Cf cf κ (a+1+1+1+1+1) χ hχ hκ (by linarith)
  have hfive := out_o_hat_five_test P hP Bs T pad Cf cf κ (a+1+1+1+1+1) χ hχ hκ (by linarith)
  refine out_o_hat_raise (out_o_hat_collect hu (out_o_hat_collect hd (out_o_hat_collect hr (out_o_hat_collect hn (out_o_hat_collect hfour hfive)))))
    1 1 0 0 (by norm_num) ?_
  intro N _ F L Z y Λ A B _ S₀ S hF hok _ _ hAB _ hData hR z hz
  have hO := hok.choose_spec.2.1
  obtain ⟨⟨U,hU,_,_,hUnit⟩,D,hD,_,_,
    ⟨D',hD',_,_,hDrow⟩,R,hR',_,_,
    ⟨R',hR'',_,_,hRep⟩,J,hJ,_,_,
    ⟨J',hJ',_,_,hNear⟩,M,hM,_,_,
    ⟨M',hM',_,_,hFour⟩,V,hV,_,_,hFive⟩ := hData
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlam : 0 ≤ scLam N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hh : 0 ≤ L.I.h := by rw [hO.1]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hrr : 0 ≤ rr L := by unfold rr dPlus; positivity
  have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
  refine ⟨?_,?_,?_,hNear z hz,?_,?_⟩
  · exact (hUnit z hz).trans (mul_le_mul_of_nonneg_right (hU.2.trans hAB) (by positivity))
  · exact (hDrow z hz).trans (mul_le_mul_of_nonneg_right
      (hD'.2.trans (hD.2.trans hAB)) (by unfold out_o_budget; positivity))
  · exact (hRep z hz).trans (mul_le_mul_of_nonneg_right
      (hR''.2.trans (hR'.2.trans (hD.2.trans hAB))) (sq_nonneg _))
  · exact (hFour hR z hz).trans (mul_le_mul_of_nonneg_right
      (hM'.2.trans (hM.2.trans (hJ.2.trans (hR'.2.trans (hD.2.trans hAB))))) (by positivity))
  · intro third
    exact (hFive hR z hz third).trans (mul_le_mul_of_nonneg_right
      (hV.2.trans (hM.2.trans (hJ.2.trans (hR'.2.trans (hD.2.trans hAB)))))
      (out_o_mat_five_cost_nonneg hF.two F L hO))

theorem out_o_hat_matrix (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (hf : arr_hat_On P Bs T pad Cf cf (a+1+1+1+1+1+1) χ (out_o_hat_Partner κ)) :
    out_o_hat_OnList P Bs T pad Cf cf a χ (out_o_hat_Matrix κ) :=
  out_o_hat_mat_finish P Bs T pad Cf cf κ a χ
    (out_o_hat_mat_inputs P hP Bs T pad Cf cf κ a χ hχ hκ ha hf)

end ChaosF.Proofs

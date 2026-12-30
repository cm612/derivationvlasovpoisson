module

public import ChaosF.Section7.Proofs.OutOMatInputs
public import ChaosF.Section7.Proofs.OutOMatFiveTest
public import ChaosF.Section7.Proofs.OutOMatFour

@[expose] public section
namespace ChaosF.Proofs

open Set S6 S7 Classical

theorem out_o_mat_near_one_test (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1≤κ) (ha : 0<a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ _ _ S₀ S=>L.Outer→
      ∀ z∈Icc (F.E.ε L.nn) (scRho L.nn), scTau L.nn * (∑ i ∈ S,
        ∑ j ∈ (S.erase i).filter (fun j => scRdir L.nn ≤ L.I.pr F.E b (Z i) (Z j)),
          Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
            ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k *
              out_o_near_term F L b Z S₀ 1 i j k) ≤ tiny L eta := by
  intro Cl ml Ct mt
  simpa only [pow_zero,mul_one] using out_o_near_test P hP Bs T pad Cf cf κ a hκ ha Cl ml 1 0

set_option maxHeartbeats 650000 in
theorem out_o_mat_inputs_test (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1≤κ) (ha : 0<a) :
    OnArray P Bs T pad Cf cf a fun F L b Z Λ A _ S₀ S => L.Outer → RList F L b Z Λ S₀ →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), OutOMatInputs F L b Z κ z A S₀ S := by
  have hu := out_o_unit P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  have hd := out_o_drow_test P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith)
  have hr := out_o_grep P hP Bs T pad Cf cf κ (a+1+1+1) hκ (by linarith)
  have hn := out_o_mat_near_one_test P hP Bs T pad Cf cf κ (a+1+1+1+1) hκ (by linarith)
  have hfour := out_o_mat_four_test P hP Bs T pad Cf cf κ (a+1+1+1+1+1) hκ (by linarith)
  have hfive := out_o_mat_five_test P hP Bs T pad Cf cf κ (a+1+1+1+1+1) hκ (by linarith)
  refine arr_raise (arr_collect hu (arr_collect hd (arr_collect hr (arr_collect hn (arr_collect hfour hfive)))))
    1 1 0 0 (by norm_num) ?_
  intro N _ F L b Z Λ A B _ S₀ S hF _ _ _ hAB _ hData hO hR z hz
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
  refine ⟨?_,?_,?_,hNear hO z hz,?_,?_⟩
  · exact (hUnit z hz).trans (mul_le_mul_of_nonneg_right (hU.2.trans hAB) (by positivity))
  · exact (hDrow hO z hz).trans (mul_le_mul_of_nonneg_right
      (hD'.2.trans (hD.2.trans hAB)) (by unfold out_o_budget; positivity))
  · exact (hRep hO z hz).trans (mul_le_mul_of_nonneg_right
      (hR''.2.trans (hR'.2.trans (hD.2.trans hAB))) (sq_nonneg _))
  · exact (hFour hO z hz).trans (mul_le_mul_of_nonneg_right
      (hM'.2.trans (hM.2.trans (hJ.2.trans (hR'.2.trans (hD.2.trans hAB))))) (by positivity))
  · intro third
    exact (hFive hO hR z hz third).trans (mul_le_mul_of_nonneg_right
      (hV.2.trans (hM.2.trans (hJ.2.trans (hR'.2.trans (hD.2.trans hAB)))))
      (out_o_mat_five_cost_nonneg hF.two F L hO))

end ChaosF.Proofs

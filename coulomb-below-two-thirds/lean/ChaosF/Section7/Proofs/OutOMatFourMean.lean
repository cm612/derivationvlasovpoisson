module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MatrixFourMean
public import ChaosF.Section7.Proofs.OutOMatFive

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def out_o_mat_four_aux {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) :=
  matrixFourWeight (logScale N^2) (matrixTheta F N (L.I.from' back))
    (out_o_mat_near F L back)

noncomputable def out_o_mat_four_actual {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (κ z : ℝ) :=
  matrixProbeTuple F L back κ z (fun w : Fin 4→Phase=>charge N/z^2*out_o_mat_four_aux F L back w)

theorem out_o_mat_four_shift {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) {pad Cf cf : ℝ}
    (h : arr_WindowSetup F (L.I.from' back) N pad Cf cf) {Λ : ℝ} (hL : L.Ok F Λ) (w : Fin 4→Phase)
    (x : Pos) (hx : ‖x‖≤1) :
    out_o_mat_four_aux F L back (Function.update w 1 ((w 1).1+(-scRf N) • x,(w 1).2)) ≤
      27*out_o_mat_four_aux F L back w := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.pop; omega)
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hdist : ‖((w 1).1+(-scRf N) • x,(w 1).2)-w 1‖≤scRf N := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hR]
    exact max_le (mul_le_of_le_one_right hR.le hx) hR.le
  unfold out_o_mat_four_aux matrixFourWeight
  simp only [Function.update_of_ne (show (0:Fin 4)≠1 by decide),
    Function.update_of_ne (show (2:Fin 4)≠1 by decide),Function.update_of_ne (show (3:Fin 4)≠1 by decide),
    Function.update_self]
  split_ifs with hspeed
  · have hN : 2≤N := by have := h.pop; omega
    obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hN L hL.level
    exact (mul_le_mul_of_nonneg_right (matrix_theta_shift h (w 1) _ (w 2) hdist)
      (out_o_mat_near_nonneg F L back _ _)).trans_eq (by ring)
  · norm_num

set_option maxHeartbeats 700000 in
theorem out_o_mat_four_mean {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hpad : scTau N≤pad/2) (htime : L.I.InTime F.E.T) (D₀ : ℝ)
    (hD : ∀ z,∫⁻ w,ENNReal.ofReal (out_o_mat_near F L back z w)
        ∂RepulsiveChaos.markLaw F.E.f (L.I.from' back)≤ENNReal.ofReal D₀) :
    let s := L.I.from' back
    let μ := RepulsiveChaos.markLaw F.E.f s
    (∫⁻ w,(arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 4→Phase=>True)).indicator
      (fun w=>ENNReal.ofReal (out_o_mat_four_aux F L back w)) w ∂(Measure.pi fun _ : Fin 4=>μ))≤
      ENNReal.ofReal ((16*coarseMassK Cf cf*(8000+400*(1+Cf)))*scTau N*scRf N^2*logScale N^2) *
      ENNReal.ofReal ((32*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N) * ENNReal.ofReal D₀ := by
  intro s μ
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData s
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  let A := matrixCoarseWeight F N s Cf
  let B := matrixTheta F N s
  let D := out_o_mat_near F L back
  obtain ⟨hAm,hA₀,hAmean⟩ := matrix_coarse_weight_facts s P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  obtain ⟨hBm,hB₀,hBmean⟩ := matrix_theta_facts s P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  have hDm := out_o_mat_near_meas F L back hF.env htime
  have H := matrix_tree_four_mean μ (fun z w=>ENNReal.ofReal (A z w))
    (fun z w=>ENNReal.ofReal (B z w)) (fun z w=>ENNReal.ofReal (D z w))
    hAm.ennreal_ofReal hBm.ennreal_ofReal hDm.ennreal_ofReal _ _ _ hAmean hBmean hD
  refine (lintegral_mono (g:=fun w : Fin 4→Phase=>ENNReal.ofReal (A (w 0) (w 1))*
    ENNReal.ofReal (B (w 1) (w 2))*ENNReal.ofReal (D (w 0) (w 3))) ?_).trans H
  intro w
  let G := arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 4→Phase=>True)
  change G.indicator (fun w=>ENNReal.ofReal (out_o_mat_four_aux F L back w)) w≤_
  by_cases hg : w∈G
  swap
  · rw [indicator_of_notMem hg]; exact bot_le
  rw [indicator_of_mem hg]
  by_cases hspeed : ‖(w 0).2‖≤logScale N^2 ∧ ‖(w 1).2‖≤logScale N^2
  swap
  · simp [out_o_mat_four_aux,matrixFourWeight,hspeed]
  have hA : A (w 0) (w 1)=1 := matrix_coarse_weight_dom s P Bs T pad Cf cf hF hpad L.I.b L.T' w hg hspeed.1 hspeed.2
  change ENNReal.ofReal (out_o_mat_four_aux F L back w)≤ENNReal.ofReal (A (w 0) (w 1))*
    ENNReal.ofReal (B (w 1) (w 2))*ENNReal.ofReal (D (w 0) (w 3))
  rw [hA,ENNReal.ofReal_one,one_mul]
  change ENNReal.ofReal (matrixFourWeight (logScale N^2) B D w)≤_
  unfold matrixFourWeight
  rw [ite_eq_left hspeed,ENNReal.ofReal_mul (hB₀ _ _)]

end ChaosF.Proofs

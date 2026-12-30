module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.HatMatrixConcreteMeans
public import ChaosF.Section7.Proofs.OutOMatFourMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] matrixCoarseWeight matrixTheta out_o_mat_near hatMatrixPhysical

noncomputable def outOHatFourMajor {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Cf c : ℝ)
    (w : Fin 4→Phase×Pos) : ℝ≥0∞ :=
  ENNReal.ofReal (27*c) *
    (ENNReal.ofReal (matrixCoarseWeight F N (L.I.from' back) Cf (w 0).1 (w 1).1) *
    ENNReal.ofReal (matrixTheta F N (L.I.from' back) (w 1).1 (hatMatrixPhysical N (w 2))) *
    ENNReal.ofReal (out_o_mat_near F L back (hatMatrixPhysical N (w 0)) (hatMatrixPhysical N (w 3))))

set_option maxHeartbeats 750000 in
theorem out_o_hat_four_major_facts {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hpad : scTau N≤pad/2)
    (c : ℝ) (hc : 0≤c) :
    let Q := fun w : Fin 4→Phase=>c*out_o_mat_four_aux F L back w
    Measurable (hatMatrixActualWeight N 2 Q) ∧ (∀ w,0≤hatMatrixActualWeight N 2 Q w) ∧
    Measurable (outOHatFourMajor F L back Cf c) ∧
    ∀ w (ξ : Pos),outOHatFourMajor F L back Cf c (Function.update w 1 ((w 1).1,ξ))=
      outOHatFourMajor F L back Cf c w := by
  intro Q
  let s := L.I.from' back
  let ν := RepulsiveChaos.markLaw F.E.f s
  letI : IsProbabilityMeasure ν := (dns_markLaw_facts hF.env.data.toDensData s
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨hAm,_,_⟩ := matrix_coarse_weight_facts s P Bs T pad Cf cf hF hpad (μ:=ν) rfl
  obtain ⟨hBm,hB₀,_⟩ := matrix_theta_facts s P Bs T pad Cf cf hF hpad (μ:=ν) rfl
  have ht : L.I.InTime F.E.T := ⟨hF.ok.start.trans hL.start,hL.order,hL.suffix.trans (hL.stop.trans hF.ok.stop),hL.len⟩
  have hEm := out_o_mat_near_meas F L back hF.env ht
  obtain ⟨ht₀,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
  have hE₀ := out_o_mat_near_nonneg F L back
  obtain ⟨hQm,hQ₀⟩ := matrix_four_weight_facts (logScale N^2) (matrixTheta F N s) (out_o_mat_near F L back) hBm hEm hB₀ hE₀
  refine ⟨(measurable_const.mul hQm).comp (measurable_pi_iff.mpr fun i=>(hat_matrix_physical_meas N).comp (measurable_pi_apply i)),
    fun w=>mul_nonneg hc (hQ₀ _),?_,?_⟩
  · have hpairA : Measurable (fun w : Fin 4→Phase×Pos=>((w 0).1,(w 1).1)) :=
      (measurable_pi_apply _).fst.prodMk (measurable_pi_apply _).fst
    have hpairB : Measurable (fun w : Fin 4→Phase×Pos=>((w 1).1,hatMatrixPhysical N (w 2))) :=
      (measurable_pi_apply _).fst.prodMk ((hat_matrix_physical_meas N).comp (measurable_pi_apply _))
    have hpairE : Measurable (fun w : Fin 4→Phase×Pos=>(hatMatrixPhysical N (w 0),hatMatrixPhysical N (w 3))) :=
      ((hat_matrix_physical_meas N).comp (measurable_pi_apply _)).prodMk ((hat_matrix_physical_meas N).comp (measurable_pi_apply _))
    exact measurable_const.mul (((hAm.ennreal_ofReal.comp hpairA).mul (hBm.ennreal_ofReal.comp hpairB)).mul (hEm.ennreal_ofReal.comp hpairE))
  · intro w ξ
    unfold outOHatFourMajor
    simp only [Function.update_self,Function.update_of_ne (show (0:Fin 4)≠1 by decide),
      Function.update_of_ne (show (2:Fin 4)≠1 by decide),Function.update_of_ne (show (3:Fin 4)≠1 by decide)]

set_option maxHeartbeats 750000 in
theorem out_o_hat_four_major_dom {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    {pad Cf cf : ℝ} (h : arr_WindowSetup F (L.I.from' back) N pad Cf cf) {Λ : ℝ} (hL : L.Ok F Λ)
    (c : ℝ) (hc : 0≤c) (w : Fin 4→Phase×Pos) (hw : ‖(w 1).2‖≤1)
    (hA : matrixCoarseWeight F N (L.I.from' back) Cf (w 0).1 (w 1).1=1) :
    ENNReal.ofReal (hatMatrixActualWeight N 2 (fun w=>c*out_o_mat_four_aux F L back w) w)≤
      outOHatFourMajor F L back Cf c w := by
  let f := hatMatrixPhysical N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.pop; omega)
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hdist : ‖f (w 1)-(w 1).1‖≤scRf N := by
    change ‖hatMatrixPhysical N (w 1)-(w 1).1‖≤scRf N
    rw [hatMatrixPhysical,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
    have he : ((w 1).1.1-scRf N • (w 1).2)-(w 1).1.1=-(scRf N • (w 1).2) := by abel
    rw [he,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    exact max_le (mul_le_of_le_one_right hR.le hw) hR.le
  have hN : 2≤N := by have := h.pop; omega
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hN L hL.level
  have hE₀ := out_o_mat_near_nonneg F L back
  have hB₀ : 0≤matrixTheta F N (L.I.from' back) (w 1).1 (f (w 2)) := by
    unfold matrixTheta coarseB
    exact le_min zero_le_one (mul_nonneg (mul_nonneg (by unfold charge; positivity) (by unfold scTau powScale; positivity))
      (integral_nonneg fun _=>by positivity))
  unfold hatMatrixActualWeight out_o_mat_four_aux matrixFourWeight outOHatFourMajor
  dsimp only
  rw [hA,ENNReal.ofReal_one,one_mul]
  by_cases hspeed : ‖(f (w 0)).2‖≤logScale N^2 ∧ ‖(f (w 1)).2‖≤logScale N^2
  · rw [if_pos hspeed,←ENNReal.ofReal_mul hB₀,←ENNReal.ofReal_mul (by positivity : 0≤27*c)]
    apply ENNReal.ofReal_le_ofReal
    have H := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (matrix_theta_shift h (w 1).1 (f (w 1)) (f (w 2)) hdist) (hE₀ (f (w 0)) (f (w 3)))) hc
    exact H.trans_eq (by ring)
  · rw [if_neg hspeed,mul_zero,ENNReal.ofReal_zero]
    exact bot_le

set_option maxHeartbeats 750000 in
theorem out_o_hat_four_concrete_mean {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hpad : scTau N≤pad/2)
    (μ : Measure (Phase×Pos)) [IsProbabilityMeasure μ] (D : ℝ≥0∞)
    (hh : μ.map Prod.fst≤D • RepulsiveChaos.markLaw F.E.f (L.I.from' back))
    (hp : μ.map (hatMatrixPhysical N)=RepulsiveChaos.markLaw F.E.f (L.I.from' back))
    (c Dn : ℝ)
    (hNear : ∀ z,∫⁻ w,ENNReal.ofReal (out_o_mat_near F L back z w)
      ∂RepulsiveChaos.markLaw F.E.f (L.I.from' back)≤ENNReal.ofReal Dn) :
    (∫⁻ w,outOHatFourMajor F L back Cf c w ∂(Measure.pi fun _ : Fin 4=>μ))≤
      ENNReal.ofReal (27*c) * (D*ENNReal.ofReal ((16*coarseMassK Cf cf*(8000+400*(1+Cf)))*scTau N*scRf N^2*logScale N^2)) *
      ENNReal.ofReal ((32*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N) * ENNReal.ofReal Dn := by
  let s := L.I.from' back
  let ν := RepulsiveChaos.markLaw F.E.f s
  letI : IsProbabilityMeasure ν := (dns_markLaw_facts hF.env.data.toDensData s
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨hAm,_,hAmean⟩ := matrix_coarse_weight_facts s P Bs T pad Cf cf hF hpad (μ:=ν) rfl
  obtain ⟨hBm,_,hBmean⟩ := matrix_theta_facts s P Bs T pad Cf cf hF hpad (μ:=ν) rfl
  have ht : L.I.InTime F.E.T := ⟨hF.ok.start.trans hL.start,hL.order,hL.suffix.trans (hL.stop.trans hF.ok.stop),hL.len⟩
  have hEm := out_o_mat_near_meas F L back hF.env ht
  let A := matrixCoarseWeight F N s Cf
  let B := matrixTheta F N s
  let E := out_o_mat_near F L back
  let f := hatMatrixPhysical N
  have H := hat_matrix_four_tree_mean μ ν D hh hp
    (fun z w=>ENNReal.ofReal (A z w)) (fun z w=>ENNReal.ofReal (B z w)) (fun z w=>ENNReal.ofReal (E z w))
    hAm.ennreal_ofReal hBm.ennreal_ofReal hEm.ennreal_ofReal _ _ _ hAmean hBmean hNear
  let R := fun w : Fin 4→Phase×Pos=>ENNReal.ofReal (A (w 0).1 (w 1).1)*ENNReal.ofReal (B (w 1).1 (f (w 2)))*
    ENNReal.ofReal (E (f (w 0)) (f (w 3)))
  have hpairA : Measurable (fun w : Fin 4→Phase×Pos=>((w 0).1,(w 1).1)) :=
    (measurable_pi_apply _).fst.prodMk (measurable_pi_apply _).fst
  have hpairB : Measurable (fun w : Fin 4→Phase×Pos=>((w 1).1,f (w 2))) :=
    (measurable_pi_apply _).fst.prodMk ((hat_matrix_physical_meas N).comp (measurable_pi_apply _))
  have hpairE : Measurable (fun w : Fin 4→Phase×Pos=>(f (w 0),f (w 3))) :=
    ((hat_matrix_physical_meas N).comp (measurable_pi_apply _)).prodMk ((hat_matrix_physical_meas N).comp (measurable_pi_apply _))
  have hm : Measurable R := ((hAm.ennreal_ofReal.comp hpairA).mul (hBm.ennreal_ofReal.comp hpairB)).mul (hEm.ennreal_ofReal.comp hpairE)
  change (∫⁻ w,ENNReal.ofReal (27*c)*R w ∂(Measure.pi fun _ : Fin 4=>μ))≤_
  rw [lintegral_const_mul _ hm]
  exact (mul_le_mul_right H _).trans_eq (by ac_rfl)

end ChaosF.Proofs

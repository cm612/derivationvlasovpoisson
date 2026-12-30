module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MatrixThetaShift
public import ChaosF.Section7.Proofs.MatrixFiveMean
public import ChaosF.Section7.Proofs.MatrixTripleEvent
public import ChaosF.Section7.Proofs.MatrixProbeStableTest

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Here slot 0 is the partner j, slot 1 the receiver i; the shifted
slot 1 changes the encounter kernel but not the near price. -/
noncomputable def matrixFourWeight (U : ℝ) (B D : Phase→Phase→ℝ) (w : Fin 4→Phase) : ℝ :=
  if ‖(w 0).2‖≤U ∧ ‖(w 1).2‖≤U then B (w 1) (w 2)*D (w 0) (w 3) else 0

theorem matrix_four_weight_facts (U : ℝ) (B D : Phase→Phase→ℝ)
    (hB : Measurable (Function.uncurry B)) (hD : Measurable (Function.uncurry D))
    (hB₀ : ∀ z w,0≤B z w) (hD₀ : ∀ z w,0≤D z w) :
    Measurable (matrixFourWeight U B D) ∧ (∀ w,0≤matrixFourWeight U B D w) := by
  have hp (i j : Fin 4) : Measurable (fun w : Fin 4→Phase=>(w i,w j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hx : Measurable (fun w : Fin 4→Phase=>B (w 1) (w 2)) := hB.comp (hp 1 2)
  have hy : Measurable (fun w : Fin 4→Phase=>D (w 0) (w 3)) := hD.comp (hp 0 3)
  refine ⟨?_,?_⟩
  · unfold matrixFourWeight
    exact Measurable.ite ((measurableSet_le (measurable_pi_apply (0:Fin 4)).snd.norm measurable_const).inter
      (measurableSet_le (measurable_pi_apply (1:Fin 4)).snd.norm measurable_const)) (hx.mul hy) measurable_const
  · intro w
    unfold matrixFourWeight
    split_ifs <;> first | exact mul_nonneg (hB₀ _ _) (hD₀ _ _) | exact (show (0:ℝ)≤0 from le_rfl)

theorem matrix_tree_four_mean {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (A B D : α→α→ℝ≥0∞)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (hD : Measurable (Function.uncurry D)) (a b d : ℝ≥0∞)
    (ha : ∀ x,∫⁻ y,A x y ∂μ≤a) (hb : ∀ x,∫⁻ y,B x y ∂μ≤b)
    (hd : ∀ x,∫⁻ y,D x y ∂μ≤d) :
    (∫⁻ w : Fin 4→α,A (w 0) (w 1)*B (w 1) (w 2)*D (w 0) (w 3)
      ∂(Measure.pi fun _ : Fin 4=>μ))≤a*b*d := by
  let parent : Fin 3→Fin 4 := ![0,1,0]
  have hp (i : Fin 3) : (parent i).val < i.val+1 := by fin_cases i <;> decide
  let θ : Fin 3→α→α→ℝ≥0∞ := ![A,B,D]
  let v : Fin 3→ℝ≥0∞ := ![a,b,d]
  have hθ (i : Fin 3) : Measurable (Function.uncurry (θ i)) := by fin_cases i <;> assumption
  have hm (i : Fin 3) (x : α) : ∫⁻ y,θ i x y ∂μ≤v i := by
    fin_cases i <;> first | exact ha x | exact hb x | exact hd x
  have H := tree_mean_bound_proof μ parent hp θ hθ v hm
  simpa [Fin.prod_univ_three,parent,θ,v] using H

noncomputable def matrixFourAux {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) :=
  matrixFourWeight (logScale N^2) (matrixTheta F N (L.I.from' back))
    (matrixNearPrice L.I F.E back)

noncomputable def matrixFourActual {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (κ z : ℝ) :=
  matrixProbeTuple F L back κ z (fun w : Fin 4→Phase=>charge N/z^2*matrixFourAux F L back w)

theorem matrix_four_shift {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) {pad Cf cf : ℝ}
    (h : arr_WindowSetup F (L.I.from' back) N pad Cf cf) {Λ : ℝ} (hL : L.Ok F Λ) (w : Fin 4→Phase)
    (x : Pos) (hx : ‖x‖≤1) :
    matrixFourAux F L back (Function.update w 1 ((w 1).1+(-scRf N) • x,(w 1).2)) ≤
      27*matrixFourAux F L back w := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.pop; omega)
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hdist : ‖((w 1).1+(-scRf N) • x,(w 1).2)-w 1‖≤scRf N := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hR]
    exact max_le (mul_le_of_le_one_right hR.le hx) hR.le
  unfold matrixFourAux matrixFourWeight
  simp only [Function.update_of_ne (show (0:Fin 4)≠1 by decide),
    Function.update_of_ne (show (2:Fin 4)≠1 by decide),Function.update_of_ne (show (3:Fin 4)≠1 by decide),
    Function.update_self]
  split_ifs with hspeed
  · have hN : 2≤N := by have := h.pop; omega
    obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hN L hL.level
    exact (mul_le_mul_of_nonneg_right (matrix_theta_shift h (w 1) _ (w 2) hdist)
      (matrix_near_price_nonneg L.I F.E back (ht.trans_le hth) hL.order _ _)).trans_eq (by ring)
  · norm_num

set_option maxHeartbeats 700000 in
theorem matrix_four_coarse_mean {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hpad : scTau N≤pad/2) (htime : L.I.InTime F.E.T) (D₀ : ℝ)
    (hD : ∀ z,∫⁻ w,ENNReal.ofReal (matrixNearPrice L.I F.E back z w)
        ∂RepulsiveChaos.markLaw F.E.f (L.I.from' back)≤ENNReal.ofReal D₀) :
    let s := L.I.from' back
    let μ := RepulsiveChaos.markLaw F.E.f s
    (∫⁻ w,(arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 4→Phase=>True)).indicator
      (fun w=>ENNReal.ofReal (matrixFourAux F L back w)) w ∂(Measure.pi fun _ : Fin 4=>μ))≤
      ENNReal.ofReal ((16*coarseMassK Cf cf*(8000+400*(1+Cf)))*scTau N*scRf N^2*logScale N^2) *
      ENNReal.ofReal ((32*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N) * ENNReal.ofReal D₀ := by
  intro s μ
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData s
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  let A := matrixCoarseWeight F N s Cf
  let B := matrixTheta F N s
  let D := matrixNearPrice L.I F.E back
  obtain ⟨hAm,hA₀,hAmean⟩ := matrix_coarse_weight_facts s P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  obtain ⟨hBm,hB₀,hBmean⟩ := matrix_theta_facts s P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  have hDm := matrix_near_price_meas L.I F.E back hF.env htime
  have H := matrix_tree_four_mean μ (fun z w=>ENNReal.ofReal (A z w))
    (fun z w=>ENNReal.ofReal (B z w)) (fun z w=>ENNReal.ofReal (D z w))
    hAm.ennreal_ofReal hBm.ennreal_ofReal hDm.ennreal_ofReal _ _ _ hAmean hBmean hD
  refine (lintegral_mono (g:=fun w : Fin 4→Phase=>ENNReal.ofReal (A (w 0) (w 1))*
    ENNReal.ofReal (B (w 1) (w 2))*ENNReal.ofReal (D (w 0) (w 3))) ?_).trans H
  intro w
  let G := arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 4→Phase=>True)
  change G.indicator (fun w=>ENNReal.ofReal (matrixFourAux F L back w)) w≤_
  by_cases hg : w∈G
  swap
  · rw [indicator_of_notMem hg]; exact bot_le
  rw [indicator_of_mem hg]
  by_cases hspeed : ‖(w 0).2‖≤logScale N^2 ∧ ‖(w 1).2‖≤logScale N^2
  swap
  · simp [matrixFourAux,matrixFourWeight,hspeed]
  have hA : A (w 0) (w 1)=1 := matrix_coarse_weight_dom s P Bs T pad Cf cf hF hpad L.I.b L.T' w hg hspeed.1 hspeed.2
  change ENNReal.ofReal (matrixFourAux F L back w)≤ENNReal.ofReal (A (w 0) (w 1))*
    ENNReal.ofReal (B (w 1) (w 2))*ENNReal.ofReal (D (w 0) (w 3))
  rw [hA,ENNReal.ofReal_one,one_mul]
  change ENNReal.ofReal (matrixFourWeight (logScale N^2) B D w)≤_
  unfold matrixFourWeight
  rw [ite_eq_left hspeed,ENNReal.ofReal_mul (hB₀ _ _)]

end ChaosF.Proofs

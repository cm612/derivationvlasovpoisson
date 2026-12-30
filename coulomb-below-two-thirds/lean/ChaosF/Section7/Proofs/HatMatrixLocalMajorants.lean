module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.HatMatrixWeightedTest
public import ChaosF.Section7.Proofs.HatMatrixCoarseDom

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def hatMatrixActualWeight (N d : ℕ) (Q : (Fin (d+2)→Phase)→ℝ) (w : Fin (d+2)→Phase×Pos) : ℝ :=
  Q (fun r=>hatMatrixPhysical N (w r))

noncomputable def hatMatrixCoarseMajor (N d : ℕ) (A : Phase→Phase→ℝ) (Q : (Fin (d+2)→Phase)→ℝ)
    (w : Fin (d+2)→Phase×Pos) : ℝ≥0∞ :=
  ENNReal.ofReal (A (w 0).1 (w 1).1 * hatMatrixActualWeight N d Q w)

theorem hat_matrix_physical_update (N d : ℕ) (w : Fin (d+2)→Phase×Pos) (ξ : Pos) :
    (fun r=>hatMatrixPhysical N (Function.update w 1 ((w 1).1,ξ) r))=
      Function.update (fun r=>hatMatrixPhysical N (w r)) 1 ((w 1).1.1-scRf N • ξ,(hatMatrixPhysical N (w 1)).2) := by
  funext r
  by_cases hr : r=1
  · subst r
    simp [hatMatrixPhysical]
  · simp [Function.update_of_ne hr]

theorem hat_matrix_major_facts (N d : ℕ) (A : Phase→Phase→ℝ) (Q : (Fin (d+2)→Phase)→ℝ)
    (hA : Measurable (Function.uncurry A)) (hQ : Measurable Q) (hQ₀ : ∀ w,0≤Q w)
    (hQf : ∀ w (x : Pos),Q (Function.update w 1 (x,(w 1).2))=Q w) :
    Measurable (hatMatrixActualWeight N d Q) ∧ (∀ w,0≤hatMatrixActualWeight N d Q w) ∧
    Measurable (hatMatrixCoarseMajor N d A Q) ∧
    ∀ w (ξ : Pos),hatMatrixCoarseMajor N d A Q (Function.update w 1 ((w 1).1,ξ))=hatMatrixCoarseMajor N d A Q w := by
  have hm : Measurable (hatMatrixActualWeight N d Q) :=
    hQ.comp (measurable_pi_iff.mpr fun _=>(hat_matrix_physical_meas N).comp (measurable_pi_apply _))
  have hpair : Measurable (fun w : Fin (d+2)→Phase×Pos=>((w 0).1,(w 1).1)) :=
    (measurable_pi_apply _).fst.prodMk (measurable_pi_apply _).fst
  refine ⟨hm,fun w=>hQ₀ _,(hA.comp hpair |>.mul hm).ennreal_ofReal,?_⟩
  intro w ξ
  unfold hatMatrixCoarseMajor hatMatrixActualWeight
  rw [hat_matrix_physical_update]
  rw [hQf]
  simp [Function.update_of_ne]

theorem hat_matrix_major_dom (N d : ℕ) (A : Phase→Phase→ℝ) (Q : (Fin (d+2)→Phase)→ℝ)
    (w : Fin (d+2)→Phase×Pos) (h : A (w 0).1 (w 1).1=1 ∨ hatMatrixActualWeight N d Q w=0) :
    ENNReal.ofReal (hatMatrixActualWeight N d Q w)≤hatMatrixCoarseMajor N d A Q w := by
  unfold hatMatrixCoarseMajor
  rcases h with h|h <;> simp [h]

/-- On the varying-offset side, a coarse encounter guard and a
nonnegative physical three-label weight give a frozen majorant. -/
theorem hat_matrix_triple_major_facts {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hpad : scTau N≤pad/2) (z : ℝ) :
    let Q := fun w : Fin 3→Phase=>charge N/z^2*matrixTripleAux F L back w
    let A := matrixCoarseWeight F N (L.I.from' back) Cf
    Measurable (hatMatrixActualWeight N 1 Q) ∧ (∀ w,0≤hatMatrixActualWeight N 1 Q w) ∧
    Measurable (hatMatrixCoarseMajor N 1 A Q) ∧
    ∀ w (ξ : Pos),hatMatrixCoarseMajor N 1 A Q (Function.update w 1 ((w 1).1,ξ))=hatMatrixCoarseMajor N 1 A Q w := by
  intro Q A
  let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' back)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData (L.I.from' back)
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨hAm,_,_⟩ := matrix_coarse_weight_facts (L.I.from' back) P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  obtain ⟨hBm,hB₀,_⟩ := matrix_theta_facts (L.I.from' back) P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  obtain ⟨hQm,hQ₀,hQf⟩ := matrix_triple_weight_facts (logScale N^2) (matrixTheta F N (L.I.from' back)) hBm hB₀
  exact hat_matrix_major_facts N 1 A Q hAm (measurable_const.mul hQm)
    (fun w=>mul_nonneg (div_nonneg (by unfold charge; positivity) (sq_nonneg _)) (hQ₀ w))
    (fun w x=>congrArg (fun b=>charge N/z^2*b) (hQf w x))

/-- Five-label envelope: all physical auxiliary edges are unchanged
when only the partner offset is varied. -/
theorem hat_matrix_five_major_facts {N : ℕ} (F : Pred) (L : Restart N) (back third : Bool)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hpad : scTau N≤pad/2) (z : ℝ) :
    let Q := fun w : Fin 5→Phase=>charge N/z^2*matrixFiveAux F L back third w
    let A := matrixCoarseWeight F N (L.I.from' back) Cf
    Measurable (hatMatrixActualWeight N 3 Q) ∧ (∀ w,0≤hatMatrixActualWeight N 3 Q w) ∧
    Measurable (hatMatrixCoarseMajor N 3 A Q) ∧
    ∀ w (ξ : Pos),hatMatrixCoarseMajor N 3 A Q (Function.update w 1 ((w 1).1,ξ))=hatMatrixCoarseMajor N 3 A Q w := by
  intro Q A
  let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' back)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData (L.I.from' back)
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨hAm,_,_⟩ := matrix_coarse_weight_facts (L.I.from' back) P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  obtain ⟨hBm,hB₀,_⟩ := matrix_theta_facts (L.I.from' back) P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  obtain ⟨hCm,hC₀,_,_⟩ := matrix_step_kernel_facts L back P Bs T pad Cf cf Λ hF hL hpad (μ:=μ) rfl
  have ht : L.I.InTime F.E.T := ⟨hF.ok.start.trans hL.start,hL.order,hL.suffix.trans (hL.stop.trans hF.ok.stop),hL.len⟩
  have hDm := matrix_near_price_meas L.I F.E back hF.env ht
  obtain ⟨ht₀,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
  have hD₀ := matrix_near_price_nonneg L.I F.E back (ht₀.trans_le hth) hL.order
  obtain ⟨hQm,hQ₀,hQf⟩ := matrix_five_weight_facts (logScale N^2) (matrixTheta F N (L.I.from' back))
    (L.I.Bker F.E back L.I.d) (matrixNearPrice L.I F.E back) third hBm hCm hDm hB₀ (fun z w=>(hC₀ _ _).1) hD₀
  exact hat_matrix_major_facts N 3 A Q hAm (measurable_const.mul hQm)
    (fun w=>mul_nonneg (div_nonneg (by unfold charge; positivity) (sq_nonneg _)) (hQ₀ w))
    (fun w x=>congrArg (fun b=>charge N/z^2*b) (hQf w x))

end ChaosF.Proofs

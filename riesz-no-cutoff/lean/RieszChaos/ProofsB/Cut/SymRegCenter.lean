module
public import RieszChaos.ProofsB.Cut.SymRegRaw
public import RieszChaos.ProofsB.Cut.SymRegCenteredLaw

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

theorem cut_sym_pair_slice_cont {Z : ℝ → Phase×Phase → ℝ} (hZ : CutParam Z)
    (t : ℝ) (z : Phase) : Continuous (fun w => Z t (z,w)) := by
  let e (w : Phase) : ℝ×Phase×Phase := (t,z,w)
  have hE : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact hZ.cont.comp hE

theorem cut_sym_single_slice_cont {Z : ℝ → Phase → ℝ} (hZ : CutParam Z)
    (t : ℝ) : Continuous (Z t) := by
  let e (w : Phase) : ℝ×Phase := (t,w)
  have hE : Continuous e := continuous_const.prodMk continuous_id
  exact hZ.cont.comp hE

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 740000 in
theorem cut_sym_Q_reg (D : CutTrial) (R : ℕ → ℝ)
    (h : cut_sym_data D R) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    let Q (t : ℝ) (q : Phase×Phase) := cut_sym_Q D R N r (micClamp D.T t) q.1 q.2
    CutParam Q ∧ ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ t q,
      ‖Q t q‖ ≤ B ∧ ‖fderiv ℝ (Q t) q‖ ≤ C := by
  intro Q
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  let μ := vlasovMeasure D.g 0
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl,by linarith [D.hT]⟩
  let _ : IsProbabilityMeasure μ := h.base.isProbabilityMeasure_vlasovMeasure h.frame h0
  let Ψ (t : ℝ) (w : Phase) := D.flow.Φ (micClamp D.T t) 0 w
  have hmap : Continuous (fun q : ℝ × Phase => (micClamp D.T q.1,q.2)) :=
    ((micClamp_continuous D.T).comp continuous_fst).prodMk continuous_snd
  have hΨ : Continuous (Function.uncurry Ψ) := by
    change Continuous ((fun q : ℝ × Phase => D.flow.Φ q.1 0 q.2) ∘
      (fun q : ℝ × Phase => (micClamp D.T q.1,q.2)))
    exact h.frame.characteristics.contDiffOn.continuousOn.comp_continuous hmap
      (fun q => ⟨micClamp_mem D.hT _,mem_univ _⟩)
  let S := cut_sym_pre_kernel D R N r
  obtain ⟨hS,B,C,hB,hC,HB⟩ := cut_sym_pre_reg D R h N hr
  let M (t : ℝ) (z : Phase) := ∫ w,S t (z,Ψ t w) ∂μ
  obtain ⟨hM,HM⟩ := cut_sym_param_fixedlaw (μ:=μ) Ψ hΨ S hS
    (fun t q => (HB t q).1) (fun t q => (HB t q).2)
  have hM' : CutParam M := hM
  let J (t : ℝ) := ∫ w, M t (Ψ t w) ∂μ
  have hMt (t : ℝ) (z : Phase) : M t z =
      ∫ w,S t (z,w) ∂vlasovMeasure D.g (micClamp D.T t) := by
    have hp := h.frame.pushes_measure (micClamp D.T t) (micClamp_mem D.hT t)
    have hs' : CutParam S := hS
    have hc : Continuous (fun w : Phase => S t (z,w)) := cut_sym_pair_slice_cont hs' t z
    let V (w : Phase) := S t (z,w)
    change (∫ w,V (D.flow.Φ (micClamp D.T t) 0 w) ∂μ) = ∫ w,V w ∂vlasovMeasure D.g (micClamp D.T t)
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable]
  have hJt (t : ℝ) : J t =
      ∫ z, (∫ w,S t (z,w) ∂vlasovMeasure D.g (micClamp D.T t))
        ∂vlasovMeasure D.g (micClamp D.T t) := by
    have hp := h.frame.pushes_measure (micClamp D.T t) (micClamp_mem D.hT t)
    have hc : Continuous (M t) := cut_sym_single_slice_cont hM' t
    change (∫ w,M t (D.flow.Φ (micClamp D.T t) 0 w) ∂μ) = _
    calc
      _ = ∫ z,M t z ∂vlasovMeasure D.g (micClamp D.T t) := by
        rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable]
      _ = _ := by simp_rw [hMt]
  have he (t : ℝ) (q : Phase×Phase) :
      cut_sym_Q D R N r (micClamp D.T t) q.1 q.2 =
        S t q-M t q.1-M t q.2+J t := by
    rw [hMt t q.1,hMt t q.2,hJt]
    unfold cut_sym_Q cut_mid_Q separatelyCentredKernel
    have hsym : (∫ z,S t (z,q.2) ∂vlasovMeasure D.g (micClamp D.T t)) =
        ∫ z,S t (q.2,z) ∂vlasovMeasure D.g (micClamp D.T t) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => mthree_raw_symbol_shell_comm 2 D.χ r _ z q.2)
    change S t q - (∫ w,S t (q.1,w) ∂vlasovMeasure D.g (micClamp D.T t)) -
      (∫ z,S t (z,q.2) ∂vlasovMeasure D.g (micClamp D.T t)) +
      (∫ z, (∫ w,S t (z,w) ∂vlasovMeasure D.g (micClamp D.T t))
        ∂vlasovMeasure D.g (micClamp D.T t)) = _
    rw [hsym]
  have hEq : Q = fun t q => S t q-M t q.1-M t q.2+J t := funext fun t => funext (he t)
  rw [hEq]
  exact cut_sym_centered_fixedlaw (μ:=μ) Ψ hΨ S hS hB hC HB

theorem cut_sym_Q_param (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    (N : ℕ) {r : ℝ} (hr : 0 < r) :
    CutParam (fun t (q : Phase×Phase) => cut_sym_Q D R N r (micClamp D.T t) q.1 q.2) :=
  (cut_sym_Q_reg D R h N hr).1

theorem cut_sym_Q_comm (D : CutTrial) (R : ℕ → ℝ) (N : ℕ) (r s : ℝ) (z w : Phase) :
    cut_sym_Q D R N r s z w = cut_sym_Q D R N r s w z := by
  unfold cut_sym_Q cut_mid_Q separatelyCentredKernel
  let A := mthree_truncated_symbol D.χ (R N) (D.a 0) s
  let S := mthree_raw_symbol_shell 2 D.χ r A
  have hc (v : Phase) : (∫ x, S x v ∂vlasovMeasure D.g s) =
      ∫ x, S v x ∂vlasovMeasure D.g s :=
    integral_congr_ae (ae_of_all _ fun x => mthree_raw_symbol_shell_comm 2 D.χ r A x v)
  change S z w - (∫ x,S z x ∂vlasovMeasure D.g s) - (∫ x,S x w ∂vlasovMeasure D.g s) +
      (∫ y, (∫ x,S y x ∂vlasovMeasure D.g s) ∂vlasovMeasure D.g s) =
    S w z - (∫ x,S w x ∂vlasovMeasure D.g s) - (∫ x,S x z ∂vlasovMeasure D.g s) +
      (∫ y, (∫ x,S y x ∂vlasovMeasure D.g s) ∂vlasovMeasure D.g s)
  have he : S z w = S w z := mthree_raw_symbol_shell_comm 2 D.χ r A z w
  rw [hc w,hc z,he]
  ring

end RieszChaos.ProofsB

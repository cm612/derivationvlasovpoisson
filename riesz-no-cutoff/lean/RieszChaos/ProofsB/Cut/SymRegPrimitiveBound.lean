module
public import RieszChaos.ProofsB.Cut.SymRegPrimitive
public import RieszChaos.ProofsB.Cut.SymbolFlow
public import RieszChaos.ProofsB.Cut.SymRegPrimitiveLipschitz
public import RieszChaos.ProofsB.Cut.MixShiftMeas
@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Interval

theorem cut_sym_slice (P : ℝ → Phase → Phase → ℝ)
    (hp : ContDiff ℝ 1 (fun q : ℝ×Phase×Phase => P q.1 q.2.1 q.2.2)) (s : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (P s)) := by
  let e (q : Phase×Phase) : ℝ×Phase×Phase := (s,q)
  have he : ContDiff ℝ 1 e := contDiff_const.prodMk contDiff_id
  exact hp.comp he

theorem cut_sym_p_param_data (p : Phase → Phase → ℝ)
    (hP : ContDiff ℝ 1 (Function.uncurry p)) :
    (∀ x : Pos,∀ j : Phase,Differentiable ℝ (fun v : Pos=>p (x,v) j)) ∧
    Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry (midPrimitiveG p)) := by
  refine ⟨?_,hP.continuous.measurable,cut_mix_shift_grad_meas hP.continuous⟩
  intro x j
  let e (v : Pos) : Phase×Phase := ((x,v),j)
  have he : ContDiff ℝ 1 e := (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  exact (hP.comp he).differentiable one_ne_zero

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 760000 in
theorem cut_sym_p_bound (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) (N : ℕ)
    {r l s : ℝ} (hr : 0 < r) (hl : 0 < l) (hs : s ∈ Icc 0 D.T) :
    let p := cut_sym_p D R N r l s
    (∀ x : Pos,∀ j : Phase,Differentiable ℝ (fun v : Pos=>p (x,v) j)) ∧
    Measurable (Function.uncurry p) ∧
    Measurable (Function.uncurry (midPrimitiveG p)) ∧
    ∃ B ≥ 0, ∀ i j, |p i j| ≤ B ∧ ‖midPrimitiveG p i j‖ ≤ B := by
  intro p
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  obtain ⟨hQ,B,C,hB,hC,HB⟩ := cut_sym_Q_reg D R h N hr
  have hR : IsRieszExponent 2 := by simpa only [h.alpha] using D.hα
  obtain ⟨_,⟨F,hF,HF⟩,_⟩ := cut_symbol_flow_uniform hR h.base h.poly h.frame (m:=1) le_rfl
  let P := cut_sym_p D R N r l
  have hp' : ContDiff ℝ 1 (fun q : ℝ×Phase×Phase => P q.1 q.2.1 q.2.2) :=
    cut_sym_p_smooth D R h N hr l
  have hP : ContDiff ℝ 1 (Function.uncurry p) := cut_sym_slice P hp' s
  obtain ⟨hpd,hpm,hgm⟩ := cut_sym_p_param_data (p := p) hP
  refine ⟨hpd,hpm,hgm,max (B*l) (C*F*l),by positivity,?_⟩
  let β := fun t => cut_sym_Q D R N r (micClamp D.T t)
  have hβ : CutParam (fun t (q : Phase×Phase) => β t q.1 q.2) := hQ
  have hf (t : ℝ) (z : Phase) : ‖fderiv ℝ (D.flow.Φ (micClamp D.T t) s) z‖ ≤ F := by
    have H := HF (micClamp D.T t) (micClamp_mem D.hT t) s (profileTimeInterval_subset hs) 1 le_rfl le_rfl z
    rwa [norm_iteratedFDeriv_one] at H
  have Hb := cut_sym_triangular_bound β hβ
    D.flow.Φ (cut_path_flow_all D) (micClamp D.T) (micClamp_continuous D.T) hl hB hC hF HB hf
  have hpEq : p = fun i j => ∫ u in (0:ℝ)..l,(1-u/l)*β (s+u)
        (D.flow.Φ (micClamp D.T (s+u)) s i) (D.flow.Φ (micClamp D.T (s+u)) s j) := rfl
  rw [hpEq]
  exact Hb

end RieszChaos.ProofsB

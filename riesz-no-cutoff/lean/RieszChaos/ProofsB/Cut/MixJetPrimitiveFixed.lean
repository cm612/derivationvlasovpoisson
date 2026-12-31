module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetCanonicalCenter
public import RieszChaos.ProofsB.Mid.MidScalarDerivativeCenter

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
private theorem cut_mix_primitive_grad_bound {p E : Phase → Phase → ℝ} {A : ℝ}
    (H : mthree_primitive_jets p E A) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ i j, |p i j| ≤ B) ∧
      ∀ i j : Phase, ‖fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2‖ ≤ B := by
  obtain ⟨_,⟨B,hB,Hb⟩,Hd⟩ := H
  refine ⟨B,hB,fun i j => (Hb i j).1,?_⟩
  intro i j
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ (Pos × Pos) := Prod.continuousSMul
  let A : Pos →L[ℝ] Pos × Pos := ContinuousLinearMap.inl ℝ Pos Pos
  have hA : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
    simp [A, Prod.norm_def]
  have hL : HasFDerivAt (fun v : Pos => (v,j.2)) A i.2 :=
    (hasFDerivAt_id i.2).prodMk (hasFDerivAt_const j.2 i.2)
  let P (q : Pos × Pos) := p (i.1,q.1) (j.1,q.2)
  have hD : DifferentiableAt ℝ P (i.2,j.2) := (Hd i.1 j.1).1.differentiable (by norm_num) _
  have hF : fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2 = (fderiv ℝ P (i.2,j.2)).comp A := by
    have HH := (hD.hasFDerivAt.comp i.2 hL).fderiv
    change fderiv ℝ (fun v : Pos => p (i.1,v) (j.1,j.2)) i.2 = _ at HH
    exact HH
  have hb := (Hd i.1 j.1).2 i.2 j.2 0 (by omega)
  rw [zero_add, norm_iteratedFDeriv_one, pow_zero,one_mul] at hb
  rw [hF]
  calc
    _ ≤ ‖fderiv ℝ P (i.2,j.2)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ P (i.2,j.2)‖ := mul_le_of_le_one_right (norm_nonneg _) hA
    _ ≤ B := hb.trans (Hb i j).2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 530000 in
private theorem cut_mix_primitive_grad_center (μ : Measure Phase) [IsFiniteMeasure μ]
    (p : Phase → Phase → ℝ) {B : ℝ}
    (hp : ∀ x : Pos, ∀ j : Phase, Differentiable ℝ (fun v : Pos => p (x,v) j))
    (hPm : Measurable (Function.uncurry p))
    (hgM : Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => p (q.1.1,v) q.2) q.1.2))
    (hpb : ∀ i j, |p i j| ≤ B)
    (hgb : ∀ i j : Phase, ‖fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2‖ ≤ B)
    (hcent : ∀ i, (∫ j,p i j ∂μ) = 0) (i : Phase) :
    (∫ j,fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2 ∂μ) = 0 := by
  exact mid_scalar_derivative_center (fun v j => p (i.1,v) j)
    (fun v => hPm.comp (measurable_const.prodMk measurable_id))
    (fun v j => by rw [Real.norm_eq_abs]; exact hpb (i.1,v) j)
    (fun v j => hp i.1 j v)
    (fun v => hgM.comp ((measurable_const (a := (i.1,v))).prodMk measurable_id))
    (fun v j => hgb (i.1,v) j) (fun v => hcent (i.1,v)) i.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 780000 in
theorem cut_mix_primitive_fixed (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) {N : ℕ} (hN : 2 ≤ N)
    {r h s : ℝ} (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1) (hs : s ∈ Icc 0 D.T) :
    let p := cut_mix_p D h r N s
    let G (i j : Phase) := fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2
    Measurable (Function.uncurry G) →
    (∀ x : Pos, ∀ j : Phase, Differentiable ℝ (fun v : Pos => p (x,v) j)) ∧
      Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry G) ∧
      ∃ B : ℝ, 0 ≤ B ∧ (∀ i j, |p i j| ≤ B) ∧ (∀ i j, ‖G i j‖ ≤ B) ∧
        ∀ i, (∫ j, G i j ∂vlasovMeasure (D.F N) s) = 0 := by
  intro p G hgM
  have hN₁ : 1 ≤ N := by omega
  let _ : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN₁ s (profileTimeInterval_subset hs)
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  obtain ⟨_,_,HP⟩ := cut_mix_canonical_primitive_jets D hm ha one_pos
  have HJ := HP N hN r h s hr hrh hh1 hs
  have hPm : Measurable (Function.uncurry p) := HJ.1
  have hp (x : Pos) (j : Phase) : Differentiable ℝ (fun v : Pos => p (x,v) j) := by
    have H := (HJ.2.2 x j.1).1.differentiable (by norm_num)
    have hj : Differentiable ℝ (fun v : Pos => (v,j.2)) := differentiable_id.prodMk (differentiable_const j.2)
    have HH := H.comp hj
    change Differentiable ℝ (fun v : Pos => p (x,v) (j.1,j.2)) at HH
    exact HH
  obtain ⟨B,hB,hpb,hgb⟩ := cut_mix_primitive_grad_bound (p := p) HJ
  have hcent := (cut_mix_canonical_primitive_center D hm ha (N := N) (r := r) (h := h) (s := s) hN hr (hr.trans_le hrh) hh1 hs).1
  exact ⟨hp,hPm,hgM,B,hB,hpb,hgb,
    cut_mix_primitive_grad_center (vlasovMeasure (D.F N) s) p hp hPm hgM hpb hgb hcent⟩

end RieszChaos.ProofsB

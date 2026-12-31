module

public import RieszChaos.ProofsB.Cut.OuterMixResidual
public import RieszChaos.ProofsB.Mid.MidScalarDerivativeCenter
public import RieszChaos.ProofsB.IndDT01
public import RieszChaos.ProofsB.IndIntDeriv

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs

local instance : ContinuousSMul ℝ Phase := Prod.continuousSMul
local instance : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul

set_option maxHeartbeats 690000 in
set_option backward.isDefEq.respectTransparency false in
theorem cut_outer_mix_slice_reg (D : CutTrial) {N : ℕ} {a r h s : ℝ}
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) (hN : 1 ≤ N)
    (hp : 0 < a) (har : a ≤ r) :
    let p := micTriKernel D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ s
    let G (i j : Phase) := fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2
    (∀ x : Pos, ∀ j : Phase, Differentiable ℝ (fun v : Pos => p (x,v) j)) ∧
      Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry G) ∧
      G = cut_outer_soft_g D N a r h s := by
  intro p G
  let P := Function.uncurry p
  let I : Pos →L[ℝ] Phase × Phase := (ContinuousLinearMap.inr ℝ Pos Pos).prod 0
  have hQ := cut_outer_mix_soft_kernel_param D hm ha hN hp har
  let P₁ (q : ℝ × Phase × Phase) :=
    micTriKernel D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ q.1 q.2.1 q.2.2
  let E (q : Phase × Phase) := (s,q)
  have hP₁ : ContDiff ℝ 1 P₁ := cut_outer_mix_soft_primitive_smooth D (cut_path_flow_all D) (h := h) hQ
  have hE : ContDiff ℝ 1 E := contDiff_const.prodMk contDiff_id
  have heP : P = P₁ ∘ E := rfl
  have hP : ContDiff ℝ 1 P := heP ▸ hP₁.comp hE
  have hPd := hP.differentiable (by norm_num)
  have hL (i j : Phase) :
      HasFDerivAt (fun v : Pos => ((i.1,v),j)) I i.2 :=
    (hasFDerivAt_prodMk_right i.1 i.2).prodMk (hasFDerivAt_const _ _)
  have hF (i j : Phase) :
      HasFDerivAt (fun v : Pos => p (i.1,v) j) ((fderiv ℝ P (i,j)).comp I) i.2 := by
    have hD : HasFDerivAt P (fderiv ℝ P (i,j)) (i,j) := (hPd (i,j)).hasFDerivAt
    have H := hD.comp i.2 (hL i j)
    change HasFDerivAt (fun v : Pos => p (i.1,v) j) ((fderiv ℝ P (i,j)).comp I) i.2 at H
    exact H
  have hG (i j : Phase) : G i j = (fderiv ℝ P (i,j)).comp I := (hF i j).fderiv
  refine ⟨fun x j v => (hF (x,v) j).differentiableAt,hP.continuous.measurable,?_,?_⟩
  · have he : Function.uncurry G = fun q : Phase × Phase => (fderiv ℝ P q).comp I :=
      funext fun q => hG q.1 q.2
    rw [he]
    have hI : Continuous (fun _ : Phase × Phase => I) := continuous_const
    exact ((hP.continuous_fderiv (by norm_num)).clm_comp hI).measurable
  · funext i j
    ext v
    rw [hG]
    change fderiv ℝ P (i,j) ((0,v),0) = cut_outer_soft_g D N a r h s i j v
    exact (ind_fderiv_fst_eq hPd i j (0,v)).symm

set_option maxHeartbeats 630000 in
theorem cut_outer_mix_slice_center {μ : Measure Phase} [IsFiniteMeasure μ]
    (p : Phase → Phase → ℝ) {B G : ℝ}
    (hp : ∀ x : Pos, ∀ j : Phase, Differentiable ℝ (fun v : Pos => p (x,v) j))
    (hPm : Measurable (Function.uncurry p))
    (hgM : Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => p (q.1.1,v) q.2) q.1.2))
    (hpb : ∀ i j, |p i j| ≤ B)
    (hgb : ∀ i j : Phase, ‖fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2‖ ≤ G)
    (hcent : ∀ i, (∫ j,p i j ∂μ) = 0) (i : Phase) (v : Pos) :
    (∫ j,fderiv ℝ (fun w : Pos => p (i.1,w) j) i.2 v ∂μ) = 0 := by
  have hcg : (∫ j,fderiv ℝ (fun w : Pos => p (i.1,w) j) i.2 ∂μ) = 0 := by
    exact mid_scalar_derivative_center (fun w j => p (i.1,w) j)
      (fun w => hPm.comp (measurable_const.prodMk measurable_id))
      (fun w j => by rw [Real.norm_eq_abs]; exact hpb (i.1,w) j)
      (fun w j => hp i.1 j w)
      (fun w => hgM.comp ((measurable_const (a := (i.1,w))).prodMk measurable_id))
      (fun w j => hgb (i.1,w) j) (fun w => hcent (i.1,w)) i.2
  have hGi : Integrable (fun j => fderiv ℝ (fun w : Pos => p (i.1,w) j) i.2) μ :=
    Integrable.of_bound (hgM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      G (ae_of_all _ (hgb i))
  let L : (Pos →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  change (∫ j,L (fderiv ℝ (fun w : Pos => p (i.1,w) j) i.2) ∂μ) = 0
  rw [L.integral_comp_comm hGi,hcg,map_zero]

end RieszChaos.ProofsB

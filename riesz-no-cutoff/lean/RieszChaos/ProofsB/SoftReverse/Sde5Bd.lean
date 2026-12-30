module

public import RieszChaos.ProofsB.SoftReverse.Sde5Phys
public import RieszChaos.ProofsB.SoftReverse.SdkDiff1

/-! # Uniform bounds for the physical kernels (prefix `sde5_`, P1/P2 input)

Slice derivatives of a bounded-derivative kernel and the velocity gradient bound. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

set_option maxHeartbeats 400000 in
/-- Operator norm of a derivative precomposed with the first-slot inclusion. -/
lemma sde5_opnorm_comp_inl (D : Phase × Phase →L[ℝ] ℝ) {M : ℝ} (hM : ‖D‖ ≤ M) (h0 : 0 ≤ M) :
    ‖D.comp (ContinuousLinearMap.inl ℝ Phase Phase)‖ ≤ M := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have := ContinuousLinearMap.norm_inl_le_one ℝ Phase Phase
  nlinarith [norm_nonneg D]

set_option maxHeartbeats 400000 in
/-- Operator norm of a derivative precomposed with the velocity inclusion. -/
lemma sde5_opnorm_comp_inr (D : Phase →L[ℝ] ℝ) {M : ℝ} (hM : ‖D‖ ≤ M) (h0 : 0 ≤ M) :
    ‖D.comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ ≤ M := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have := ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
  nlinarith [norm_nonneg D]

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Derivative of the slice `a ↦ P a c` is bounded by the total derivative bound `M`. -/
lemma sde5_slice_fst_norm (P : Phase → Phase → ℝ)
    (hP : ContDiff ℝ 1 (fun p : Phase × Phase => P p.1 p.2)) {M : ℝ}
    (hM : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => P q.1 q.2) p‖ ≤ M)
    (c x : Phase) : ‖fderiv ℝ (fun a : Phase => P a c) x‖ ≤ M := by
  have hPd : DifferentiableAt ℝ (fun q : Phase × Phase => P q.1 q.2) (x, c) :=
    (hP.differentiable (by norm_num)) (x, c)
  have hσ : HasFDerivAt (fun a : Phase => (a, c)) (ContinuousLinearMap.inl ℝ Phase Phase) x :=
    hasFDerivAt_prodMk_left x c
  have hPd' : HasFDerivAt (fun q : Phase × Phase => P q.1 q.2)
      (fderiv ℝ (fun q : Phase × Phase => P q.1 q.2) (x, c)) (x, c) := hPd.hasFDerivAt
  have key : HasFDerivAt (fun a : Phase => P a c)
      ((fderiv ℝ (fun q : Phase × Phase => P q.1 q.2) (x, c)).comp
        (ContinuousLinearMap.inl ℝ Phase Phase)) x :=
    HasFDerivAt.comp (g := fun q : Phase × Phase => P q.1 q.2) x hPd' hσ
  rw [key.fderiv]
  exact sde5_opnorm_comp_inl _ (hM (x, c)) ((norm_nonneg _).trans (hM (x, c)))

set_option maxHeartbeats 400000 in
/-- The velocity gradient of `v ↦ P (z.1, v) c` is bounded by `M`. -/
lemma sde5_gradient_norm_le (P : Phase → Phase → ℝ)
    (hP : ContDiff ℝ 1 (fun p : Phase × Phase => P p.1 p.2)) {M : ℝ}
    (hM : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => P q.1 q.2) p‖ ≤ M)
    (c z : Phase) : ‖gradient (fun v : Pos => P (z.1, v) c) z.2‖ ≤ M := by
  have hcd : ContDiff ℝ 1 (fun a : Phase => P a c) := hP.comp (contDiff_id.prodMk contDiff_const)
  have hd : DifferentiableAt ℝ (fun a : Phase => P a c) z := hcd.differentiable (by norm_num) z
  have hd' : HasFDerivAt (fun a : Phase => P a c) (fderiv ℝ (fun a : Phase => P a c) z)
      (z.1, z.2) := hd.hasFDerivAt
  have key : HasFDerivAt (fun v : Pos => P (z.1, v) c)
      ((fderiv ℝ (fun a : Phase => P a c) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    hd'.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  unfold gradient
  rw [LinearIsometryEquiv.norm_map, key.fderiv]
  exact sde5_opnorm_comp_inr _ (sde5_slice_fst_norm P hP hM c z) ((norm_nonneg _).trans (hM (z, c)))

end RieszChaos.ProofsB

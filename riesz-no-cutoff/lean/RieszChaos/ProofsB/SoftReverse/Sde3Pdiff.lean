module

public import RieszChaos.ProofsB.SoftReverse.SdeDefs

/-! # Partial derivatives of a symmetric `C¹` kernel on `Phase × Phase` (prefix `sde3_`, step T6)

* `sde3_fderiv_inl`: the derivative in the direction `(w,0)` is the partial derivative `sdeD1`;
* `sde3_fderiv_swap`: for a symmetric kernel the derivative in the direction `(0,w)` at `(a,b)` is
  the partial derivative `sdeD1 Q b a w`;
* `sde3_sdeD1_norm_le`: a bound on the full derivative gives a bound on `sdeD1`. -/

@[expose] public section


open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- The derivative of a function of a pair in the first direction is the partial derivative. -/
lemma sde3_fderiv_inl (Q : Phase → Phase → ℝ) (hQ : Differentiable ℝ (fun p : Phase × Phase => Q p.1 p.2))
    (a b w : Phase) : fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (a, b) (w, 0) = sdeD1 Q a b w := by
  have hg : HasFDerivAt (fun p : Phase × Phase => Q p.1 p.2)
      (fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (a, b)) (a, b) :=
    (hQ (a, b)).hasFDerivAt
  have hf : HasFDerivAt (fun c : Phase => (c, b)) (ContinuousLinearMap.inl ℝ Phase Phase) a :=
    hasFDerivAt_prodMk_left a b
  have h1 := hg.comp a hf
  have e : (fun c : Phase => Q c b) = (fun p : Phase × Phase => Q p.1 p.2) ∘ (fun c : Phase => (c, b)) :=
    rfl
  unfold sdeD1
  rw [e, h1.fderiv]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- For a symmetric kernel, the derivative in the second direction is the partial derivative in
the swapped arguments. -/
lemma sde3_fderiv_swap (Q : Phase → Phase → ℝ) (hsym : ∀ a b, Q a b = Q b a)
    (hQ : Differentiable ℝ (fun p : Phase × Phase => Q p.1 p.2)) (a b w : Phase) :
    fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (a, b) (0, w) = sdeD1 Q b a w := by
  set f : Phase × Phase → ℝ := fun p => Q p.1 p.2 with hf
  have hswap : HasFDerivAt (fun p : Phase × Phase => (p.2, p.1))
      ((ContinuousLinearMap.snd ℝ Phase Phase).prod (ContinuousLinearMap.fst ℝ Phase Phase)) (a, b) :=
    (hasFDerivAt_snd).prodMk (hasFDerivAt_fst)
  have hc := HasFDerivAt.comp (a, b) (g := f) (f := fun p : Phase × Phase => (p.2, p.1))
    (hQ (b, a)).hasFDerivAt hswap
  have hfun : (f ∘ fun p : Phase × Phase => (p.2, p.1)) = f := by
    funext p
    simp only [Function.comp, hf]
    exact hsym p.2 p.1
  rw [hfun] at hc
  have heq := hc.unique (hQ (a, b)).hasFDerivAt
  have happ := congrArg (fun L : Phase × Phase →L[ℝ] ℝ => L (0, w)) heq
  have happ' : fderiv ℝ f (b, a) (w, 0) = fderiv ℝ f (a, b) (0, w) := by
    simpa using happ
  rw [← happ']
  exact sde3_fderiv_inl Q hQ b a w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- A bound on the full derivative of a pair function bounds its partial derivative. -/
lemma sde3_sdeD1_norm_le (Q : Phase → Phase → ℝ)
    (hQ : Differentiable ℝ (fun p : Phase × Phase => Q p.1 p.2)) (a b : Phase) {L : ℝ}
    (hL : ‖fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (a, b)‖ ≤ L) :
    ‖sdeD1 Q a b‖ ≤ L := by
  have hEq : sdeD1 Q a b = (fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (a, b)).comp
      (ContinuousLinearMap.inl ℝ Phase Phase) := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [← sde3_fderiv_inl Q hQ a b w]
    simp
  rw [hEq]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hi := ContinuousLinearMap.norm_inl_le_one (𝕜 := ℝ) (E := Phase) (F := Phase)
  have h0 : 0 ≤ ‖fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (a, b)‖ := norm_nonneg _
  nlinarith [hi, hL, h0]

end RieszChaos.ProofsB

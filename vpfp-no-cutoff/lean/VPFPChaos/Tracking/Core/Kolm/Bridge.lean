module

public import VPFPChaos.Tracking.Core.Kolm.Defs

/-!
# Bridge: the generator through `fderiv` and `iteratedFDeriv`

For `f : Phase → ℝ` of class `C²`, the generator `trkCK_Lop E ν s f z` is a combination of
`iteratedFDeriv 1 f z` and `iteratedFDeriv 2 f z` at fixed vectors.  This gives the joint
continuity in `(s,z)`-type arguments from the continuity of the iterated derivatives.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal InnerProductSpace

/-- The `x`-slice derivative: `D_x f(x, z₂) h = D f(z) (h, 0)`. -/
lemma trkCK_fderiv_slice_x (f : Phase → ℝ) (hf : Differentiable ℝ f) (z : Phase) (h : Pos) :
    fderiv ℝ (fun x : Pos => f (x, z.2)) z.1 h = fderiv ℝ f z (h, 0) := by
  obtain ⟨z1, z2⟩ := z
  have hA : HasFDerivAt (fun x : Pos => (x, z2))
      ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)) z1 :=
    (hasFDerivAt_id z1).prodMk (hasFDerivAt_const z2 z1)
  have hc : HasFDerivAt (fun x : Pos => f (x, z2))
      ((fderiv ℝ f (z1, z2)).comp ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos))) z1 :=
    (hf (z1, z2)).hasFDerivAt.comp z1 hA
  rw [hc.fderiv]
  simp

/-- The `v`-slice derivative: `D_v f(z₁, v) h = D f(z) (0, h)`. -/
lemma trkCK_fderiv_slice_v (f : Phase → ℝ) (hf : Differentiable ℝ f) (z : Phase) (h : Pos) :
    fderiv ℝ (fun v : Pos => f (z.1, v)) z.2 h = fderiv ℝ f z (0, h) := by
  obtain ⟨z1, z2⟩ := z
  have hA : HasFDerivAt (fun v : Pos => (z1, v))
      ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) z2 :=
    (hasFDerivAt_const z1 z2).prodMk (hasFDerivAt_id z2)
  have hc : HasFDerivAt (fun v : Pos => f (z1, v))
      ((fderiv ℝ f (z1, z2)).comp ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) z2 :=
    (hf (z1, z2)).hasFDerivAt.comp z2 hA
  rw [hc.fderiv]
  simp

/-- The inner product with a gradient is the directional derivative. -/
lemma trkCK_inner_gradient (g : Pos → ℝ) (x a : Pos) :
    inner ℝ a (gradient g x) = fderiv ℝ g x a := by
  unfold gradient
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- The directional derivative as an `iteratedFDeriv 1` evaluation. -/
lemma trkCK_fderiv_eq_iter1 (f : Phase → ℝ) (z : Phase) (h : Phase) :
    fderiv ℝ f z h = iteratedFDeriv ℝ 1 f z ![h] := by
  rw [iteratedFDeriv_one_apply]
  rfl

/-- The Laplacian of a `v`-slice as a sum of second iterated derivatives at fixed vectors. -/
lemma trkCK_lap_slice (f : Phase → ℝ) (hf : ContDiff ℝ 2 f) (z : Phase) :
    Laplacian.laplacian (fun v : Pos => f (z.1, v)) z.2 =
      ∑ i, iteratedFDeriv ℝ 2 f z
        ![(0, stdOrthonormalBasis ℝ Pos i), (0, stdOrthonormalBasis ℝ Pos i)] := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  obtain ⟨z1, z2⟩ := z
  set c : Phase := (z1, 0) with hc
  have hshift : ContDiff ℝ 2 (fun p : Phase => f (c + p)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have hg : (fun v : Pos => f (z1, v)) =
      (fun p : Phase => f (c + p)) ∘ (ContinuousLinearMap.inr ℝ Pos Pos) := by
    funext v
    simp [hc]
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
    (ContinuousLinearMap.inr ℝ Pos Pos) hshift z2 (i := 2) le_rfl
  have hcz : c + ContinuousLinearMap.inr ℝ Pos Pos z2 = (z1, z2) := by
    simp [hc]
  show (∑ i, iteratedFDeriv ℝ 2 (fun v : Pos => f (z1, v)) z2
      ![stdOrthonormalBasis ℝ Pos i, stdOrthonormalBasis ℝ Pos i]) = _
  rw [hg, hcomp, iteratedFDeriv_comp_add_left, hcz]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> simp

/-- The generator of a `C²` function in terms of iterated derivatives at the point `z`. -/
lemma trkCK_Lop_eq (E : ℝ → Pos → Pos) (ν s : ℝ) (f : Phase → ℝ) (hf : ContDiff ℝ 2 f)
    (z : Phase) :
    trkCK_Lop E ν s f z =
      iteratedFDeriv ℝ 1 f z ![(z.2, 0)] + iteratedFDeriv ℝ 1 f z ![(0, E s z.1)]
        + ν * ∑ i, iteratedFDeriv ℝ 2 f z
          ![(0, stdOrthonormalBasis ℝ Pos i), (0, stdOrthonormalBasis ℝ Pos i)] := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  unfold trkCK_Lop
  rw [trkCK_inner_gradient, trkCK_inner_gradient, trkCK_fderiv_slice_x f hd,
    trkCK_fderiv_slice_v f hd, trkCK_fderiv_eq_iter1, trkCK_fderiv_eq_iter1,
    trkCK_lap_slice f hf]

end VPFPChaos.Tracking.Core

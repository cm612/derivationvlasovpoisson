module

public import RepulsiveChaos.Stress.Rest.Removable.VelNorm
public import RepulsiveChaos.Stress.Rest.Removable.Slice

/-! # Velocity Hessian along the free flow (R2 helper): closed forms for affine slices. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open Set Filter Topology

/-- The linear part of the free coordinate in the velocity variable: `v ↦ (-(T⁻¹ τ) v, v)`. -/
noncomputable def sliceM (T τ : ℝ) : Pos →L[ℝ] Phase :=
  ((-(T⁻¹ * τ)) • ContinuousLinearMap.id ℝ Pos).prod (ContinuousLinearMap.id ℝ Pos)

theorem sliceM_apply (T τ : ℝ) (v : Pos) : sliceM T τ v = ((-(T⁻¹ * τ)) • v, v) := rfl

/-- The free coordinate of `(x, v)` shifted by `c` is affine in `v`. -/
theorem freeCoord_sub_eq_affine (T τ : ℝ) (x v : Pos) (c : Phase) :
    freeCoordinate T τ (x, v) - c = sliceM T τ v + ((T⁻¹ • x) - c.1, -c.2) := by
  rw [sliceM_apply]
  refine Prod.ext ?_ ?_
  · simp only [freeCoordinate, Prod.fst_sub, Prod.fst_add, Prod.mk_add_mk, Prod.fst, Prod.snd]
    module
  · simp only [freeCoordinate, Prod.snd_sub, Prod.snd_add, Prod.fst, Prod.snd]
    module

/-- Second derivative of `v ↦ b (M v + d)` at `v0` applied to `a`: a bilinear form in `M a`, `M ·`. -/
theorem fderiv_fderiv_affine (b : Phase → ℝ) (hb : ContDiff ℝ 2 b) (M : Pos →L[ℝ] Phase)
    (d : Phase) (v0 a : Pos) :
    fderiv ℝ (fderiv ℝ (fun v => b (M v + d))) v0 a =
      (fderiv ℝ (fderiv ℝ b) (M v0 + d) (M a)).comp M := by
  have hdb : ContDiff ℝ 1 (fderiv ℝ b) := hb.fderiv_right (m := 1) (by norm_num)
  have hF1 : ∀ v : Pos, HasFDerivAt (fun v => b (M v + d)) ((fderiv ℝ b (M v + d)).comp M) v := by
    intro v
    have hbd : DifferentiableAt ℝ b (M v + d) := (hb.differentiable (by norm_num)) _
    exact hbd.hasFDerivAt.comp v ((M.hasFDerivAt).add_const d)
  let R : (Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flip (ContinuousLinearMap.compL ℝ Pos Phase ℝ)) M
  have hR : ∀ X : Phase →L[ℝ] ℝ, R X = X.comp M := fun X => rfl
  have hF' : fderiv ℝ (fun w => b (M w + d)) = fun w => (fderiv ℝ b (M w + d)).comp M :=
    funext fun w => (hF1 w).fderiv
  have hfun : (fun w => (fderiv ℝ b (M w + d)).comp M) = fun w => R (fderiv ℝ b (M w + d)) := rfl
  have hG : HasFDerivAt (fun v => fderiv ℝ b (M v + d))
      ((fderiv ℝ (fderiv ℝ b) (M v0 + d)).comp M) v0 := by
    have hdbd : DifferentiableAt ℝ (fderiv ℝ b) (M v0 + d) := (hdb.differentiable (by norm_num)) _
    exact hdbd.hasFDerivAt.comp v0 ((M.hasFDerivAt).add_const d)
  have hcomp : HasFDerivAt (fun v => R (fderiv ℝ b (M v + d)))
      (R.comp ((fderiv ℝ (fderiv ℝ b) (M v0 + d)).comp M)) v0 :=
    R.hasFDerivAt.comp v0 hG
  rw [hF', hfun, hcomp.fderiv]
  rfl

/-- The `τ`-derivative of the linear part `sliceM`. -/
noncomputable def sliceN (T : ℝ) : Pos →L[ℝ] Phase :=
  ((-(T⁻¹)) • ContinuousLinearMap.id ℝ Pos).prod 0

theorem sliceN_apply (T : ℝ) (v : Pos) : sliceN T v = (-(T⁻¹) • v, 0) := rfl

theorem sliceM_add_smul (T t s : ℝ) : sliceM T (t + s) = sliceM T t + s • sliceN T := by
  ext1 v
  show ((-(T⁻¹ * (t + s))) • v, v) = sliceM T t v + s • sliceN T v
  rw [sliceM_apply, sliceN_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst]
    module
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]

theorem sliceM_hasDeriv (T t : ℝ) (a : Pos) :
    HasDerivAt (fun s : ℝ => sliceM T (t + s) a) (sliceN T a) 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const (sliceN T a)).const_add (sliceM T t a)
  have hf : (fun s : ℝ => sliceM T (t + s) a) =
      fun s => sliceM T t a + id s • sliceN T a := by
    funext s
    rw [sliceM_add_smul]
    simp
  rw [hf]
  simpa using h

theorem sliceM_hasDerivCLM (T t : ℝ) :
    HasDerivAt (fun s : ℝ => sliceM T (t + s)) (sliceN T) 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const (sliceN T)).const_add (sliceM T t)
  have hf : (fun s : ℝ => sliceM T (t + s)) = fun s => sliceM T t + id s • sliceN T := by
    funext s
    rw [sliceM_add_smul]
    simp
  rw [hf]
  simpa using h

/-- Derivative along the flow of the second derivative of one affine slice: the base point is
constant, only the linear part moves. -/
theorem curve_term_hasDeriv (b : Phase → ℝ) (hb : ContDiff ℝ 3 b) (T t : ℝ) (p : Phase) (a : Pos) :
    HasDerivAt (fun s : ℝ => (fderiv ℝ (fderiv ℝ b) p (sliceM T (t + s) a)).comp (sliceM T (t + s)))
      ((fderiv ℝ (fderiv ℝ b) p (sliceN T a)).comp (sliceM T t) +
        (fderiv ℝ (fderiv ℝ b) p (sliceM T t a)).comp (sliceN T)) 0 := by
  have hc : HasDerivAt (fun s : ℝ => fderiv ℝ (fderiv ℝ b) p (sliceM T (t + s) a))
      (fderiv ℝ (fderiv ℝ b) p (sliceN T a)) 0 :=
    (fderiv ℝ (fderiv ℝ b) p).hasFDerivAt.comp_hasDerivAt 0 (sliceM_hasDeriv T t a)
  have := hc.clm_comp (sliceM_hasDerivCLM T t)
  simpa using this

/-- Norm bound for the derivative of the curve term. -/
theorem curve_deriv_norm_le (B : Phase →L[ℝ] (Phase →L[ℝ] ℝ)) (T t : ℝ) (a : Pos) :
    ‖(B (sliceN T a)).comp (sliceM T t) + (B (sliceM T t a)).comp (sliceN T)‖ ≤
      2 * ‖B‖ * ‖sliceN T‖ * ‖sliceM T t‖ * ‖a‖ := by
  have hX : ‖(B (sliceN T a)).comp (sliceM T t)‖ ≤ ‖B‖ * ‖sliceN T‖ * ‖sliceM T t‖ * ‖a‖ := by
    calc ‖(B (sliceN T a)).comp (sliceM T t)‖ ≤ ‖B (sliceN T a)‖ * ‖sliceM T t‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖B‖ * ‖sliceN T a‖) * ‖sliceM T t‖ :=
          mul_le_mul_of_nonneg_right (B.le_opNorm _) (by positivity)
      _ ≤ (‖B‖ * (‖sliceN T‖ * ‖a‖)) * ‖sliceM T t‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((sliceN T).le_opNorm a) (by positivity)) (by positivity)
      _ = ‖B‖ * ‖sliceN T‖ * ‖sliceM T t‖ * ‖a‖ := by ring
  have hY : ‖(B (sliceM T t a)).comp (sliceN T)‖ ≤ ‖B‖ * ‖sliceM T t‖ * ‖sliceN T‖ * ‖a‖ := by
    calc ‖(B (sliceM T t a)).comp (sliceN T)‖ ≤ ‖B (sliceM T t a)‖ * ‖sliceN T‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖B‖ * ‖sliceM T t a‖) * ‖sliceN T‖ :=
          mul_le_mul_of_nonneg_right (B.le_opNorm _) (by positivity)
      _ ≤ (‖B‖ * (‖sliceM T t‖ * ‖a‖)) * ‖sliceN T‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((sliceM T t).le_opNorm a) (by positivity)) (by positivity)
      _ = ‖B‖ * ‖sliceM T t‖ * ‖sliceN T‖ * ‖a‖ := by ring
  calc _ ≤ ‖(B (sliceN T a)).comp (sliceM T t)‖ + ‖(B (sliceM T t a)).comp (sliceN T)‖ :=
        norm_add_le _ _
    _ ≤ _ := by nlinarith

theorem sliceN_norm_le (T : ℝ) (hT : 1 ≤ T) : ‖sliceN T‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have hTpos : 0 < T := by linarith
  have hinv0 : 0 ≤ T⁻¹ := (inv_nonneg.2 hTpos.le)
  have hinv1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have hTinv : ‖-(T⁻¹) • v‖ ≤ ‖v‖ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hinv0]
    exact mul_le_of_le_one_left (norm_nonneg v) hinv1
  rw [sliceN_apply, one_mul, Prod.norm_def]
  exact max_le (by simpa using hTinv) (by simp)

theorem sliceM_norm_le (T t : ℝ) (hT : 1 ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖sliceM T t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have hTpos : 0 < T := by linarith
  have hk0 : 0 ≤ T⁻¹ * t := mul_nonneg (inv_nonneg.2 hTpos.le) ht0
  have hk1 : T⁻¹ * t ≤ 1 := by
    rw [inv_mul_le_iff₀ hTpos]
    linarith
  have hfst : ‖-(T⁻¹ * t) • v‖ ≤ ‖v‖ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hk0]
    exact mul_le_of_le_one_left (norm_nonneg v) hk1
  rw [sliceM_apply, one_mul, Prod.norm_def]
  exact max_le (by simpa using hfst) (by simp)

/-- The gradient of a `C³` function is differentiable. -/
theorem differentiableAt_gradient (F : Pos → ℝ) (hF : ContDiff ℝ 3 F) (x : Pos) :
    DifferentiableAt ℝ (fun v => gradient F v) x := by
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) x := (hd.differentiable (by norm_num)) x
  have hfun : (fun v => gradient F v) = fun v => (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ F v) :=
    rfl
  rw [hfun]
  exact ((InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.differentiableAt).comp x hdiff

/-- Derivative of a finite sum of functions, written with a lambda. -/
theorem fderiv_lambda_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Finset ι)
    (A : ι → Pos → F) (x : Pos) (h : ∀ i ∈ S, DifferentiableAt ℝ (A i) x) :
    fderiv ℝ (fun y => ∑ i ∈ S, A i y) x = ∑ i ∈ S, fderiv ℝ (A i) x := by
  have e : (fun y => ∑ i ∈ S, A i y) = ∑ i ∈ S, A i := by
    funext y
    simp [Finset.sum_apply]
  rw [e]
  exact fderiv_sum h

/-- The velocity Hessian of a finite sum is the sum of the velocity Hessians. -/
theorem velHess_finset_sum {ι : Type*} (S : Finset ι) (h : ι → ℝ × Phase → ℝ) (τ : ℝ) (x z2 : Pos)
    (hs : ∀ i, ContDiff ℝ 3 (fun v : Pos => h i (τ, (x, v)))) :
    velHess (fun q => ∑ i ∈ S, h i q) τ (x, z2) = ∑ i ∈ S, velHess (h i) τ (x, z2) := by
  unfold velHess velGrad
  have hfun : (fun v => gradient (fun w : Pos => ∑ i ∈ S, h i (τ, (x, w))) v) =
      fun v => ∑ i ∈ S, gradient (fun w : Pos => h i (τ, (x, w))) v := by
    funext v
    have hdiff : ∀ i ∈ S, DifferentiableAt ℝ (fun w : Pos => h i (τ, (x, w))) v :=
      fun i _ => ((hs i).differentiable (by norm_num)) v
    have hsum : (fun w : Pos => ∑ i ∈ S, h i (τ, (x, w))) =
        fun w => ∑ i ∈ S, h i (τ, (x, w)) := rfl
    show (InnerProductSpace.toDual ℝ Pos).symm
      (fderiv ℝ (fun w : Pos => ∑ i ∈ S, h i (τ, (x, w))) v) = _
    rw [fderiv_lambda_sum S (fun i w => h i (τ, (x, w))) v hdiff, map_sum]
    rfl
  rw [hfun]
  exact fderiv_lambda_sum S (fun i v => gradient (fun w : Pos => h i (τ, (x, w))) v) z2
    (fun i _ => differentiableAt_gradient _ (hs i) z2)

/-- The isometric identification of functionals with vectors. -/
noncomputable def dualEcl : (Pos →L[ℝ] ℝ) →L[ℝ] Pos :=
  (InnerProductSpace.toDual ℝ Pos).symm.toLinearIsometry.toContinuousLinearMap

theorem dualEcl_apply (X : Pos →L[ℝ] ℝ) : dualEcl X = (InnerProductSpace.toDual ℝ Pos).symm X := rfl

theorem norm_dualEcl (X : Pos →L[ℝ] ℝ) : ‖dualEcl X‖ = ‖X‖ := by
  rw [dualEcl_apply, LinearIsometryEquiv.norm_map]

/-- The free coordinate is invariant under the free flow. -/
theorem freeCoord_flow_invariant (T t s : ℝ) (z1 z2 : Pos) :
    freeCoordinate T (t + s) (z1 + s • z2, z2) = freeCoordinate T t (z1, z2) := by
  refine Prod.ext ?_ ?_
  · simp only [freeCoordinate]
    module
  · rfl

/-- `velHess` only depends on the slice of the function at the given time. -/
theorem velHess_congr_slice (g g' : ℝ × Phase → ℝ) (τ : ℝ) (z : Phase)
    (h : ∀ w : Phase, g (τ, w) = g' (τ, w)) : velHess g τ z = velHess g' τ z := by
  unfold velHess velGrad
  have : (fun v : Pos => g (τ, (z.1, v))) = fun v => g' (τ, (z.1, v)) := by
    funext v
    exact h (z.1, v)
  have hv : (fun v : Pos => gradient (fun w : Pos => g (τ, (z.1, w))) v) =
      fun v => gradient (fun w : Pos => g' (τ, (z.1, w))) v := by
    funext v
    unfold gradient
    rw [show (fun w : Pos => g (τ, (z.1, w))) = fun w => g' (τ, (z.1, w)) from this]
  rw [hv]

/-- Closed form of the velocity Hessian of one free-coordinate bump along the flow. -/
theorem velHess_flow_closed (f : Phase → ℝ) (hf : ContDiff ℝ 3 f) (T t s : ℝ) (c z1 z2 : Pos) (a : Pos)
    (cc : Phase) :
    velHess (fun q : ℝ × Phase => f (freeCoordinate T q.1 q.2 - cc)) (t + s) (z1 + s • z2, z2) a =
      dualEcl ((fderiv ℝ (fderiv ℝ f) (freeCoordinate T t (z1, z2) - cc) (sliceM T (t + s) a)).comp
        (sliceM T (t + s))) := by
  have hA : (fun w : Pos => f (freeCoordinate T (t + s) (z1 + s • z2, w) - cc)) =
      fun w => f (sliceM T (t + s) w + ((T⁻¹ • (z1 + s • z2)) - cc.1, -cc.2)) := by
    funext w
    rw [freeCoord_sub_eq_affine]
  have hbase : sliceM T (t + s) z2 + ((T⁻¹ • (z1 + s • z2)) - cc.1, -cc.2) =
      freeCoordinate T t (z1, z2) - cc := by
    rw [← freeCoord_sub_eq_affine, freeCoord_flow_invariant]
  have hvel : velHess (fun q : ℝ × Phase => f (freeCoordinate T q.1 q.2 - cc)) (t + s)
      (z1 + s • z2, z2) =
      dualEcl.comp (fderiv ℝ (fderiv ℝ (fun w : Pos =>
        f (sliceM T (t + s) w + ((T⁻¹ • (z1 + s • z2)) - cc.1, -cc.2)))) z2) := by
    unfold velHess velGrad
    have hv : (fun v : Pos => gradient (fun w : Pos =>
        (fun q : ℝ × Phase => f (freeCoordinate T q.1 q.2 - cc)) (t + s, (z1 + s • z2, w))) v) =
        fun v => gradient (fun w : Pos =>
          f (sliceM T (t + s) w + ((T⁻¹ • (z1 + s • z2)) - cc.1, -cc.2))) v := by
      funext v
      rw [hA]
    rw [hv, fderiv_gradient_eq]
    rfl
  rw [hvel]
  show dualEcl ((fderiv ℝ (fderiv ℝ (fun w : Pos =>
    f (sliceM T (t + s) w + ((T⁻¹ • (z1 + s • z2)) - cc.1, -cc.2)))) z2) a) = _
  rw [fderiv_fderiv_affine f (hf.of_le (by norm_num)) (sliceM T (t + s)) _ z2 a, hbase]

end RepulsiveChaos

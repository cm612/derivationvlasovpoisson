module
public import ChaosF.Section7.Proofs.SignedIncrQuarterPush
public import ChaosF.Section7.Proofs.SignedIncrCancelError
public import ChaosF.Section7.Proofs.SignedIncrRankOne
public import ChaosF.Section6.Proofs.FrozenMeanRescale

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric S6
open scoped NNReal RealInnerProductSpace

/-- The rank-one amplitude before the physical affine rescaling.
The smooth source weight and inverse Jacobian are both retained. -/
noncomputable def signedIncrTransported (φ : Pos → Pos) (b : Pos → ℝ)
    (Q V : Pos → Pos) : Pos → Pos →L[ℝ] Pos :=
  let S := ball (0:Pos) 3
  let I := Function.invFunOn φ S
  (ball (0:Pos) 2).indicator (fun y =>
    frozenPushDensity φ S b y • ((innerSL ℝ (Q (I y))).smulRight (V (I y))))

private theorem signedIncrTrace_smul (A B : Pos →L[ℝ] Pos) (c : ℝ) :
    signedIncrTrace A (c • B) = c*signedIncrTrace A B := by
  unfold signedIncrTrace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [show (c • B) (EuclideanSpace.single m 1)=c • B (EuclideanSpace.single m 1) by rfl,
    real_inner_smul_right]

/-- Push the scalar linearized increment to physical space, with
the exact inverse cubic factor. This step does not differentiate any
density, marker, multiplier, or score. -/
theorem signed_incr_signed_spatial_exact (φ : Pos → Pos)
    (ha : ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/4:ℝ≥0))
    (hc : dist (φ 0) 0 ≤ 1/8)
    (hd : ∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ φ x)
    (hdet : ∀ x ∈ ball (0:Pos) 3, (fderiv ℝ φ x).det ≠ 0)
    (b : Pos → ℝ) (hb : ∀ x, 1<‖x‖ → b x=0)
    (Q V D : Pos → Pos) (a : Pos) (R : ℝ) (hR : 0<R) :
    (∫ x,b x*inner ℝ (fderiv ℝ D (a-R • φ x) (Q x)) (V x)) =
      (R^3)⁻¹ * ∫ y,signedIncrTrace (fderiv ℝ D y)
        (signedIncrTransported φ b Q V ((-R)⁻¹ • (y-a))) := by
  let S := ball (0:Pos) 3
  let B := ball (0:Pos) 2
  let U := signedIncrTransported φ b Q V
  let I := Function.invFunOn φ S
  let H := fun y => signedIncrTrace (fderiv ℝ D y) (U ((-R)⁻¹ • (y-a)))
  let T := fun x y => inner ℝ (fderiv ℝ D (a-R • y) (Q x)) (V x)
  have hc₁ : ∀ x : Pos, (-R)⁻¹ • ((-R) • x+a-a)=x := by
    intro x
    rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ (neg_ne_zero.mpr hR.ne'),one_smul]
  calc
    _ = ∫ y in B, frozenPushDensity φ S b y*T (I y) y :=
      signed_incr_quarter_push_amplitude φ 0 ha hc hd hdet b hb T
    _ = ∫ y, H ((-R) • y+a) := by
      rw [←integral_indicator measurableSet_ball]
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      have he : (-R) • y+a=a-R • y := by rw [neg_smul,sub_eq_add_neg,add_comm]
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy]
        unfold H
        dsimp only
        rw [hc₁,he]
        unfold U signedIncrTransported
        rw [indicator_of_mem hy,signedIncrTrace_smul]
        congr 1
        exact signed_incr_rank_one _ _ _
      · rw [indicator_of_notMem hy]
        unfold H
        dsimp only
        rw [hc₁]
        unfold U signedIncrTransported
        rw [indicator_of_notMem hy]
        simp [signedIncrTrace]
    _ = |((-R)^3)⁻¹| • ∫ y, H (y+a) := by
      have hh := MeasureTheory.Measure.integral_comp_smul (volume : Measure Pos)
        (fun y => H (y+a)) (-R)
      simpa only [finrank_euclideanSpace_fin] using hh
    _ = _ := by
      rw [integral_add_right_eq_self H a,smul_eq_mul,abs_inv,abs_pow,abs_neg,abs_of_pos hR]

end ChaosF.S7

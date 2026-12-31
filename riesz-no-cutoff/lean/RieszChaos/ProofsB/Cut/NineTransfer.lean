module
public import RieszChaos.ProofsB.Cut.NineSlice
public import RieszChaos.ProofsB.Mid.MidTransferMeas

public import RieszChaos.ProofsB.Mid.MidVectorVelocityIBP

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Finset
open scoped InnerProduct InnerProductSpace
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 750000 in
theorem cut_nine_velocity_transfer_bound {f : ℝ→Phase→ℝ} {s K : ℝ} (L : cut_nine_slice f s K) :
    ∀ U : Phase→Pos,∀ z : Phase,
       |midVelocityTransfer f s U z|≤3*(K+1)*(‖U z‖+‖fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2‖) := by
  have hK := L.nonneg
  intro U z
  let e := midVelocityBasis
  let D := fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2
  have he (j : Fin 3) : ‖e j‖=1 := e.orthonormal.norm_eq_one j
  unfold midVelocityTransfer
  rw [abs_neg,←Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  have hrow (j : Fin 3) : ‖⟪velocityScore f s z,e j⟫_ℝ * ⟪e j,U z⟫_ℝ +
    ⟪e j,D (e j)⟫_ℝ‖ ≤ K*‖U z‖+‖D‖ := by
    have h1 : ‖⟪velocityScore f s z,e j⟫_ℝ‖≤K := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [he,mul_one]
      exact L.bound z
    have h2 : ‖⟪e j,U z⟫_ℝ‖≤‖U z‖ := by
      refine (norm_inner_le_norm _ _).trans_eq ?_
      rw [he,one_mul]
    have h3 : ‖⟪e j,D (e j)⟫_ℝ‖≤‖D‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [he,one_mul]
      exact (D.le_opNorm (e j)).trans_eq (by rw [he,mul_one])
    exact (norm_add_le _ _).trans (add_le_add ((norm_mul _ _).trans_le (mul_le_mul h1 h2 (norm_nonneg _) hK)) h3)
  refine (Finset.sum_le_sum (fun j _=>hrow j)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  change 3*(K*‖U z‖+‖D‖)≤3*(K+1)*(‖U z‖+‖D‖)
  nlinarith [norm_nonneg (U z),norm_nonneg D,mul_nonneg hK (norm_nonneg D)]

set_option maxHeartbeats 750000 in
theorem cut_nine_velocity_transfer_measurable {f : ℝ→Phase→ℝ} {s K : ℝ} (L : cut_nine_slice f s K)
    (U : Phase→Phase→Pos) (hU : Measurable (Function.uncurry U))
    (hD : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>U (q.1.1,v) q.2) q.1.2)) :
    Measurable (fun q : Phase×Phase=>midVelocityTransfer f s (fun z=>U z q.2) q.1) := by
  let D (q : Phase×Phase) := fderiv ℝ (fun v : Pos=>U (q.1.1,v) q.2) q.1.2
  let e := midVelocityBasis
  have hψ : Measurable (fun q : Phase×Phase=>velocityScore f s q.1) :=
    L.meas.comp measurable_fst
  have hcoord (j : Fin 3) : Measurable (fun q : Phase×Phase=>
       ⟪velocityScore f s q.1,e j⟫_ℝ * ⟪e j,U q.1 q.2⟫_ℝ + ⟪e j,D q (e j)⟫_ℝ) := by
    have h1 : Measurable (fun q : Phase×Phase=>⟪velocityScore f s q.1,e j⟫_ℝ) := hψ.inner measurable_const
    have h2 : Measurable (fun q : Phase×Phase=>⟪e j,U q.1 q.2⟫_ℝ) := measurable_const.inner hU
    have h3 : Measurable (fun q : Phase×Phase=>D q (e j)) := (continuous_id.clm_apply continuous_const).measurable.comp hD
    exact (h1.mul h2).add (measurable_const.inner h3)
  exact (Finset.measurable_sum _ (fun j _=>hcoord j)).neg

end RieszChaos.ProofsB

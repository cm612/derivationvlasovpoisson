module

public import ChaosF.Final.Proofs.AdjOpT1
public import ChaosF.Final.Proofs.AdjOpA

/-! # ADJ-OP (T2): continuity in the time parameter of the current `J_{φ,u}` and of `G_φ(u,x)`

Hypotheses on the time-dependent test `φ` (`adj_PhiT`): `C^1` in the phase, derivatives continuous in
`u` (on the window), first derivatives bounded by `M`. The datum `f` enters through `adj_op_decay`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- Hypotheses on `φ` used in ADJ-OP (T2). -/
structure adj_PhiT (T pad : ℝ) (φ : ℝ → Phase → ℝ) (M : ℝ) : Prop where
  M0 : 0 ≤ M
  d1 : ∀ u ∈ adj_I T pad, ContDiff ℝ 1 (φ u)
  c1 : ∀ z : Phase, ContinuousOn (fun u => fderiv ℝ (φ u) z) (adj_I T pad)
  b1 : ∀ u ∈ adj_I T pad, ∀ z : Phase, ‖fderiv ℝ (φ u) z‖ ≤ M

theorem adj_opT_vgrad_eq {φ : ℝ → Phase → ℝ} {t : ℝ} (h1 : ContDiff ℝ 1 (φ t)) (z : Phase) :
    adj_velocityGrad φ t z = (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (φ t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
  have hA : HasFDerivAt (fun v : Pos => (z.1, v)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hB : HasFDerivAt (φ t) (fderiv ℝ (φ t) (z.1, z.2)) (z.1, z.2) :=
    ((h1.differentiable (by norm_num)) (z.1, z.2)).hasFDerivAt
  have hd : fderiv ℝ (fun v : Pos => φ t (z.1, v)) z.2 =
      (fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos) :=
    (hB.comp z.2 hA).fderiv
  simp only [adj_velocityGrad, gradient]
  rw [hd]

theorem adj_opT_vgrad_cont {φ : ℝ → Phase → ℝ} {t : ℝ} (h1 : ContDiff ℝ 1 (φ t)) :
    Continuous (fun z : Phase => adj_velocityGrad φ t z) := by
  have : (fun z : Phase => adj_velocityGrad φ t z) = fun z : Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (φ t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    funext (adj_opT_vgrad_eq h1)
  rw [this]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp
    ((h1.continuous_fderiv (by norm_num)).clm_comp continuous_const)

theorem adj_opT_vgrad_cont_u {φ : ℝ → Phase → ℝ} {I : Set ℝ} {z : Phase}
    (hc : ContinuousOn (fun u => fderiv ℝ (φ u) z) I) (h1 : ∀ u ∈ I, ContDiff ℝ 1 (φ u)) :
    ContinuousOn (fun u => adj_velocityGrad φ u z) I := by
  refine ContinuousOn.congr ?_ (fun u hu => adj_opT_vgrad_eq (h1 u hu) z)
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn
    (hc.clm_comp continuousOn_const)

theorem adj_opT_vgrad_bound {φ : ℝ → Phase → ℝ} {t M : ℝ} (hM0 : 0 ≤ M) (h1 : ContDiff ℝ 1 (φ t))
    (hM : ∀ z : Phase, ‖fderiv ℝ (φ t) z‖ ≤ M) (z : Phase) : ‖adj_velocityGrad φ t z‖ ≤ M := by
  rw [adj_opT_vgrad_eq h1 z, LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc ‖fderiv ℝ (φ t) z‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖
      ≤ M * 1 := mul_le_mul (hM z) (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos) (norm_nonneg _) hM0
    _ = M := mul_one M

theorem adj_opT_f_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : adj_Data T pad f) (hpad : 0 < pad)
    (z : Phase) : ContinuousOn (fun u => f u z) (adj_I T pad) := by
  have hS : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hD.smooth.continuousOn
  exact hS.comp (continuousOn_id.prodMk continuousOn_const)
    (fun u hu => ⟨adj_op_Ioo_of_mem hpad hu, mem_univ z⟩)

theorem adj_opT_f_bound {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : adj_Data T pad f) (hpad : 0 < pad) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ u ∈ adj_I T pad, ∀ y v : Pos,
      ‖f u (y, v)‖ ≤ C * (Real.exp (-(a * ‖y‖)) * Real.exp (-(a * ‖v‖))) := by
  obtain ⟨C, c, hC, hc, hb⟩ := adj_op_decay hD hpad
  refine ⟨C, c / 2, hC, by positivity, fun u hu y v => ?_⟩
  have h0 := hb u hu (y, v) 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero] at h0
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  unfold expW
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  rw [Prod.norm_def]
  have hy := norm_nonneg y
  have hv := norm_nonneg v
  nlinarith [mul_nonneg hc.le (sub_nonneg.2 (le_max_left ‖y‖ ‖v‖)),
    mul_nonneg hc.le (sub_nonneg.2 (le_max_right ‖y‖ ‖v‖))]

/-- Pointwise bound of the integrand of `J_{φ,u}(y)` in `v`. -/
theorem adj_opT_F_bound {T pad : ℝ} {f φ : ℝ → Phase → ℝ} {M : ℝ} (hD : adj_Data T pad f) (hpad : 0 < pad)
    (hP : adj_PhiT T pad φ M) {C a : ℝ} (hC : 0 < C) (hfb : ∀ u ∈ adj_I T pad, ∀ y v : Pos,
      ‖f u (y, v)‖ ≤ C * (Real.exp (-(a * ‖y‖)) * Real.exp (-(a * ‖v‖))))
    {u : ℝ} (hu : u ∈ adj_I T pad) (y v : Pos) :
    ‖f u (y, v) • adj_velocityGrad φ u (y, v)‖ ≤
      (C * M * Real.exp (-(a * ‖y‖))) * Real.exp (-(a * ‖v‖)) := by
  rw [norm_smul]
  have h2 := adj_opT_vgrad_bound hP.M0 (hP.d1 u hu) (hP.b1 u hu) (y, v)
  have h1 := hfb u hu y v
  have e1 := Real.exp_pos (-(a * ‖y‖))
  have e2 := Real.exp_pos (-(a * ‖v‖))
  calc ‖f u (y, v)‖ * ‖adj_velocityGrad φ u (y, v)‖
      ≤ (C * (Real.exp (-(a * ‖y‖)) * Real.exp (-(a * ‖v‖)))) * M :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC.le (mul_nonneg e1.le e2.le))
    _ = (C * M * Real.exp (-(a * ‖y‖))) * Real.exp (-(a * ‖v‖)) := by ring

/-- `J_{φ,u}(y)` is continuous in `u` on the window. -/
theorem adj_opT_J_cont_u {T pad : ℝ} {f φ : ℝ → Phase → ℝ} {M : ℝ} (hD : adj_Data T pad f) (hpad : 0 < pad)
    (hP : adj_PhiT T pad φ M) (y : Pos) :
    ContinuousOn (fun u => adj_testCurrent f φ u y) (adj_I T pad) := by
  obtain ⟨C, a, hC, ha, hfb⟩ := adj_opT_f_bound hD hpad
  have hint : Integrable (fun v : Pos => (C * M) * Real.exp (-(a * ‖v‖))) :=
    (CoulombCutoff.integrable_exp_neg_const_mul_norm ha).const_mul _
  have hbd : ∀ u ∈ adj_I T pad, ∀ v : Pos, ‖f u (y, v) • adj_velocityGrad φ u (y, v)‖ ≤
      (C * M) * Real.exp (-(a * ‖v‖)) := by
    intro u hu v
    refine (adj_opT_F_bound hD hpad hP hC hfb hu y v).trans ?_
    have h3 : Real.exp (-(a * ‖y‖)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg y])
    have e2 := Real.exp_pos (-(a * ‖v‖))
    calc (C * M * Real.exp (-(a * ‖y‖))) * Real.exp (-(a * ‖v‖))
        = (C * M * Real.exp (-(a * ‖v‖))) * Real.exp (-(a * ‖y‖)) := by ring
      _ ≤ (C * M * Real.exp (-(a * ‖v‖))) * 1 :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hC.le hP.M0) e2.le)
      _ = (C * M) * Real.exp (-(a * ‖v‖)) := by ring
  unfold adj_testCurrent
  refine continuousOn_of_dominated (bound := fun v : Pos => (C * M) * Real.exp (-(a * ‖v‖)))
    (fun u hu => ?_) (fun u hu => Filter.Eventually.of_forall (fun v => hbd u hu v)) hint
    (Filter.Eventually.of_forall (fun v => ?_))
  · exact ((((adj_op_contDiff hD hpad hu).continuous.comp (continuous_const.prodMk continuous_id)).smul
      ((adj_opT_vgrad_cont (hP.d1 u hu)).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
  · exact (adj_opT_f_cont hD hpad (y, v)).smul
      (adj_opT_vgrad_cont_u (hP.c1 (y, v)) hP.d1)

end ChaosF.Proofs

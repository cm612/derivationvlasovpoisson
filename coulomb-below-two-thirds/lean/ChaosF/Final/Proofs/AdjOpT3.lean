module

public import ChaosF.Final.Proofs.AdjOpT2

/-! # ADJ-OP (T3): bounds and continuity of `J_{φ,u}` in `y`, and continuity of `G_φ(u,x)` in `u`

`G_φ(u,x) = ∫ ⟪K(x-y), J_{φ,u}(y)⟫ dy` is continuous in `u` by dominated convergence, with the
integrable majorant `D e^{-a‖y‖} ‖K(x-·)‖`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

theorem adj_opT_F_bound1 {T pad : ℝ} {f φ : ℝ → Phase → ℝ} {M : ℝ} (hD : adj_Data T pad f) (hpad : 0 < pad)
    (hP : adj_PhiT T pad φ M) {C a : ℝ} (hC : 0 < C) (ha : 0 < a) (hfb : ∀ u ∈ adj_I T pad, ∀ y v : Pos,
      ‖f u (y, v)‖ ≤ C * (Real.exp (-(a * ‖y‖)) * Real.exp (-(a * ‖v‖))))
    {u : ℝ} (hu : u ∈ adj_I T pad) (y v : Pos) :
    ‖f u (y, v) • adj_velocityGrad φ u (y, v)‖ ≤ (C * M) * Real.exp (-(a * ‖v‖)) := by
  refine (adj_opT_F_bound hD hpad hP hC hfb hu y v).trans ?_
  have h3 : Real.exp (-(a * ‖y‖)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha.le (norm_nonneg y)))
  have e2 := Real.exp_pos (-(a * ‖v‖))
  calc (C * M * Real.exp (-(a * ‖y‖))) * Real.exp (-(a * ‖v‖))
      = (C * M * Real.exp (-(a * ‖v‖))) * Real.exp (-(a * ‖y‖)) := by ring
    _ ≤ (C * M * Real.exp (-(a * ‖v‖))) * 1 :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hC.le hP.M0) e2.le)
    _ = (C * M) * Real.exp (-(a * ‖v‖)) := by ring

theorem adj_opT_J_cont_y {T pad : ℝ} {f φ : ℝ → Phase → ℝ} {M : ℝ} (hD : adj_Data T pad f) (hpad : 0 < pad)
    (hP : adj_PhiT T pad φ M) {u : ℝ} (hu : u ∈ adj_I T pad) :
    Continuous (fun y : Pos => adj_testCurrent f φ u y) := by
  obtain ⟨C, a, hC, ha, hfb⟩ := adj_opT_f_bound hD hpad
  have hint : Integrable (fun v : Pos => (C * M) * Real.exp (-(a * ‖v‖))) :=
    (CoulombCutoff.integrable_exp_neg_const_mul_norm ha).const_mul _
  unfold adj_testCurrent
  refine continuous_of_dominated (bound := fun v : Pos => (C * M) * Real.exp (-(a * ‖v‖)))
    (fun y => ?_) (fun y => Filter.Eventually.of_forall (fun v => adj_opT_F_bound1 hD hpad hP hC ha hfb hu y v))
    hint (Filter.Eventually.of_forall (fun v => ?_))
  · exact (((adj_op_contDiff hD hpad hu).continuous.comp (continuous_const.prodMk continuous_id)).smul
      ((adj_opT_vgrad_cont (hP.d1 u hu)).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · exact ((adj_op_contDiff hD hpad hu).continuous.comp (continuous_id.prodMk continuous_const)).smul
      ((adj_opT_vgrad_cont (hP.d1 u hu)).comp (continuous_id.prodMk continuous_const))

theorem adj_opT_J_bound {T pad : ℝ} {f φ : ℝ → Phase → ℝ} {M : ℝ} (hD : adj_Data T pad f) (hpad : 0 < pad)
    (hP : adj_PhiT T pad φ M) :
    ∃ D a : ℝ, 0 < a ∧ 0 ≤ D ∧ ∀ u ∈ adj_I T pad, ∀ y : Pos,
      ‖adj_testCurrent f φ u y‖ ≤ D * Real.exp (-(a * ‖y‖)) := by
  obtain ⟨C, a, hC, ha, hfb⟩ := adj_opT_f_bound hD hpad
  have hI : Integrable (fun v : Pos => Real.exp (-(a * ‖v‖))) :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm ha
  refine ⟨C * M * ∫ v : Pos, Real.exp (-(a * ‖v‖)), a, ha,
    mul_nonneg (mul_nonneg hC.le hP.M0) (integral_nonneg (fun v : Pos => (Real.exp_pos _).le)), fun u hu y => ?_⟩
  unfold adj_testCurrent
  have e1 := Real.exp_pos (-(a * ‖y‖))
  have hg : Integrable (fun v : Pos => (C * M * Real.exp (-(a * ‖y‖))) * Real.exp (-(a * ‖v‖))) :=
    hI.const_mul _
  have hle := norm_integral_le_of_norm_le hg
    (Filter.Eventually.of_forall (fun v => adj_opT_F_bound hD hpad hP hC hfb hu y v))
  rw [integral_const_mul] at hle
  calc _ ≤ _ := hle
    _ = (C * M * ∫ v : Pos, Real.exp (-(a * ‖v‖))) * Real.exp (-(a * ‖y‖)) := by ring

/-- Continuity in `u` of the kernel convolution `G_φ(u,x)`, uniformly on the window (dominated convergence). -/
theorem adj_opT_G_cont_u {T pad : ℝ} {f φ : ℝ → Phase → ℝ} {M : ℝ} (hD : adj_Data T pad f) (hpad : 0 < pad)
    (hP : adj_PhiT T pad φ M) (x : Pos) :
    ContinuousOn (fun u => adj_kernelConvolution (adj_testCurrent f φ u) x) (adj_I T pad) := by
  obtain ⟨D, a, ha, hD0, hJ⟩ := adj_opT_J_bound hD hpad hP
  have hρ : Integrable (fun y : Pos => Real.exp (-(a * ‖y‖))) :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm ha
  have hK : Integrable (fun y : Pos => Real.exp (-(a * ‖y‖)) • CoulombCutoff.coulombKernel 1 (x - y)) :=
    CoulombCutoff.integrable_kernelConv_integrand 1 hρ (R := 1) (fun y => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha.le (norm_nonneg y)))) x
  have hint := hK.norm.const_mul D
  unfold adj_kernelConvolution
  refine continuousOn_of_dominated
    (bound := fun y : Pos => D * ‖Real.exp (-(a * ‖y‖)) • CoulombCutoff.coulombKernel 1 (x - y)‖)
    (fun u hu => ?_) (fun u hu => Filter.Eventually.of_forall (fun y => ?_)) hint
    (Filter.Eventually.of_forall (fun y => ?_))
  · exact ((((CoulombCutoff.measurable_coulombKernel 1).comp (measurable_const.sub measurable_id)).inner
      (adj_opT_J_cont_y hD hpad hP hu).measurable).aestronglyMeasurable)
  · calc ‖inner ℝ (CoulombCutoff.coulombKernel 1 (x - y)) (adj_testCurrent f φ u y)‖
        ≤ ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * ‖adj_testCurrent f φ u y‖ := norm_inner_le_norm _ _
      _ ≤ ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * (D * Real.exp (-(a * ‖y‖))) :=
          mul_le_mul_of_nonneg_left (hJ u hu y) (norm_nonneg _)
      _ = D * ‖Real.exp (-(a * ‖y‖)) • CoulombCutoff.coulombKernel 1 (x - y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; ring
  · exact continuousOn_const.inner (adj_opT_J_cont_u hD hpad hP y)

end ChaosF.Proofs

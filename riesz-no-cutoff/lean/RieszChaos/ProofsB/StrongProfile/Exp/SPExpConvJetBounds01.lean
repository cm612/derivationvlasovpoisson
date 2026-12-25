module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvJetBase

/-!
# Bounds and regularisation errors for convolution jets
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos

/-! ## Bounds and uniform regularisation errors -/

lemma exists_spRegKernel_bound {α R : ℝ} (hα : 1 < α) (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Pos, ‖spRegKernel α R z‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := RieszChaos.ProofsB.exists_bound_rkFar hα
  refine ⟨R ^ (-α) * B, mul_nonneg (Real.rpow_nonneg hR.le _) hB0, fun z => ?_⟩
  unfold spRegKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hR _)]
  exact mul_le_mul_of_nonneg_left (hB (R⁻¹ • z)) (Real.rpow_pos_of_pos hR _).le

/-- The exponential-weight kernel integral constant for the power kernel. -/
noncomputable def spConvPowC (α c : ℝ) (hα : 1 < α) (hα2 : α < 2) (hc : 0 < c) : ℝ :=
  Classical.choose (spExpKernelPowExpBound (α := α) (a := c) hα hα2 hc)

lemma spConvPowC_spec (α c : ℝ) (hα : 1 < α) (hα2 : α < 2) (hc : 0 < c) :
    0 ≤ spConvPowC α c hα hα2 hc ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖))) volume) ∧
      (∀ x : Pos,
        (∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖))) ≤
          spConvPowC α c hα hα2 hc) :=
  Classical.choose_spec (spExpKernelPowExpBound (α := α) (a := c) hα hα2 hc)

lemma norm_convJet_le {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦd : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) (x : Pos) :
    ‖convJet α j Φ x‖ ≤
      C * (spConvPowC α c hα hα2 hc + ∫ y : Pos, Real.exp (-(c * ‖y‖))) := by
  let CK := spConvPowC α c hα hα2 hc
  have hCK0 : 0 ≤ CK := (spConvPowC_spec α c hα hα2 hc).1
  have hKint : ∀ x : Pos, Integrable (fun y : Pos =>
      ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖))) volume :=
    (spConvPowC_spec α c hα hα2 hc).2.1
  have hKbound : ∀ x : Pos,
      (∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖))) ≤ CK :=
    (spConvPowC_spec α c hα hα2 hc).2.2
  have hint := integrable_jetSmul_kernel hα hα2 hC0 hc hΦc hΦd x
  have hmajor : Integrable (fun y : Pos => C * (‖x - y‖ ^ (-(1 + α)) *
      Real.exp (-(c * ‖y‖)) + Real.exp (-(c * ‖y‖)))) volume :=
    ((hKint x).add (spExp_integrable_exp_neg_norm hc)).const_mul C
  have hbound : ∀ y : Pos, ‖jetSmul j (Φ y) (rieszKernel α (x - y))‖ ≤
      C * (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖)) + Real.exp (-(c * ‖y‖))) := by
    intro y
    rw [norm_jetSmul]
    have hKy := norm_rieszKernel_le_pow_add_one (by linarith : (0 : ℝ) < α) (x - y)
    have hpow0 : 0 ≤ ‖x - y‖ ^ (-(1 + α)) := Real.rpow_nonneg (norm_nonneg _) _
    have hexp0 : 0 ≤ Real.exp (-(c * ‖y‖)) := (Real.exp_pos _).le
    calc ‖Φ y‖ * ‖rieszKernel α (x - y)‖
        ≤ (C * Real.exp (-(c * ‖y‖))) * (‖x - y‖ ^ (-(1 + α)) + 1) :=
          mul_le_mul (hΦd y) hKy (norm_nonneg _) (by positivity)
      _ = C * (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖)) +
            Real.exp (-(c * ‖y‖))) := by ring
  calc ‖convJet α j Φ x‖
      ≤ ∫ y : Pos, ‖jetSmul j (Φ y) (rieszKernel α (x - y))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : Pos, C * (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖)) +
          Real.exp (-(c * ‖y‖))) := integral_mono hint.norm hmajor hbound
    _ = C * ((∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖))) +
          ∫ y : Pos, Real.exp (-(c * ‖y‖))) := by
        rw [← integral_add (hKint x) (spExp_integrable_exp_neg_norm hc),
          integral_const_mul]
    _ ≤ C * (spConvPowC α c hα hα2 hc + ∫ y : Pos, Real.exp (-(c * ‖y‖))) := by
        gcongr
        exact hKbound x

lemma norm_dConvJetML_le {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦd : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) (x : Pos) :
    ‖dConvJetML α j Φ x‖ ≤ C * (2 + α) * (spConvPowC α c hα hα2 hc) := by
  let CK := spConvPowC α c hα hα2 hc
  have hCK0 : 0 ≤ CK := (spConvPowC_spec α c hα hα2 hc).1
  have hKint : ∀ x : Pos, Integrable (fun y : Pos =>
      ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖))) volume :=
    (spConvPowC_spec α c hα hα2 hc).2.1
  have hKbound : ∀ x : Pos,
      (∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖))) ≤ CK :=
    (spConvPowC_spec α c hα hα2 hc).2.2
  have hint := integrable_kernelJetDeriv_fderiv hα hα2 hC0 hc hΦc hΦd x
  have hmajor : Integrable (fun y : Pos =>
      C * (2 + α) * (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖)))) volume :=
    (hKint x).const_mul (C * (2 + α))
  have hne : ∀ᵐ y : Pos ∂(volume : Measure Pos), y ≠ x := by
    rw [MeasureTheory.ae_iff]
    simp
  have hbound : ∀ᵐ y : Pos ∂(volume : Measure Pos),
      ‖kernelJetDeriv j (Φ y) (fderiv ℝ (rieszKernel α) (x - y))‖ ≤
        C * (2 + α) * (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖))) := by
    filter_upwards [hne] with y hy
    have hz : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    have hKd := RieszChaos.ProofsB.norm_fderiv_rieszKernel_le hα hz
    have hexp0 : 0 ≤ Real.exp (-(c * ‖y‖)) := (Real.exp_pos _).le
    calc ‖kernelJetDeriv j (Φ y) (fderiv ℝ (rieszKernel α) (x - y))‖
        ≤ ‖Φ y‖ * ‖fderiv ℝ (rieszKernel α) (x - y)‖ := norm_kernelJetDeriv_le _ _
      _ ≤ (C * Real.exp (-(c * ‖y‖))) * ((2 + α) * ‖x - y‖ ^ (-(1 + α))) :=
          mul_le_mul (hΦd y) hKd (norm_nonneg _) (by positivity)
      _ = C * (2 + α) * (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖))) := by ring
  calc ‖dConvJetML α j Φ x‖
      ≤ ∫ y : Pos, ‖kernelJetDeriv j (Φ y) (fderiv ℝ (rieszKernel α) (x - y))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : Pos, C * (2 + α) * (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖))) :=
        integral_mono_ae hint.norm hmajor hbound
    _ = C * (2 + α) * (∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖))) :=
        integral_const_mul _ _
    _ ≤ C * (2 + α) * (spConvPowC α c hα hα2 hc) :=
        mul_le_mul_of_nonneg_left (hKbound x) (mul_nonneg hC0 (by linarith [hα]))


lemma integrable_jetSmul_spRegKernel {α R : ℝ} (hα : 1 < α) (hα2 : α < 2) (hR : 0 < R)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦ : ∀ y, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) (x : Pos) :
    Integrable (fun y : Pos => jetSmul j (Φ y) (spRegKernel α R (x - y))) volume := by
  obtain ⟨CK, hCK0, hKint, hKbound⟩ := spExpKernelPowExpBound (α := α) (a := c) hα hα2 hc
  let bound : Pos → ℝ := fun y =>
    C * (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(c * ‖y‖)) + Real.exp (-(c * ‖y‖)))
  have hb_int : Integrable bound volume :=
    ((hKint x).add (spExp_integrable_exp_neg_norm hc)).const_mul C
  have hcont : Continuous (fun y : Pos => jetSmul j (Φ y) (spRegKernel α R (x - y))) := by
    have hKc : Continuous (fun y : Pos => spRegKernel α R (x - y)) :=
      (spRegKernel_contDiff (α := α) (R := R) hα).continuous.comp
        (continuous_const.sub continuous_id)
    exact (continuous_jetSmul j).comp (hΦc.prodMk hKc)
  refine hb_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_jetSmul]
  have hKy : ‖spRegKernel α R (x - y)‖ ≤ ‖rieszKernel α (x - y)‖ := spRegKernel_norm_le hR _
  have hKpow : ‖rieszKernel α (x - y)‖ ≤ ‖x - y‖ ^ (-(1 + α)) + 1 :=
    norm_rieszKernel_le_pow_add_one (by linarith : (0 : ℝ) < α) _
  have hpow0 : 0 ≤ ‖x - y‖ ^ (-(1 + α)) := Real.rpow_nonneg (norm_nonneg _) _
  have hexp0 : 0 ≤ Real.exp (-(c * ‖y‖)) := (Real.exp_pos _).le
  calc ‖Φ y‖ * ‖spRegKernel α R (x - y)‖
      ≤ (C * Real.exp (-(c * ‖y‖))) * (‖x - y‖ ^ (-(1 + α)) + 1) :=
        mul_le_mul (hΦ y) (hKy.trans hKpow) (norm_nonneg _) (by positivity)
    _ = bound y := by
        simp only [bound]; ring

lemma jetSmul_sub (j : ℕ) (L : Pos [×j]→L[ℝ] ℝ) (v w : Pos) :
    jetSmul j L v - jetSmul j L w = jetSmul j L (v - w) := by
  change jetSmulL j L v - jetSmulL j L w = jetSmulL j L (v - w)
  rw [← map_sub]

lemma convJet_sub_regConvJet_bound {α R C c : ℝ} (hα : 1 < α) (hα2 : α < 2) (hR : 0 < R)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} (hΦc : Continuous Φ)
    (hΦ : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) (x : Pos) :
    ‖convJet α j Φ x - regConvJet α R j Φ x‖ ≤
      C * 2 * (4 * Real.pi * (3 * R) ^ (3 - α) / (3 - α)) := by
  have hR3 : 0 < 3 * R := by positivity
  have hα3 : α < 3 := by linarith
  have hαpos : 0 < α := by linarith
  let K : Pos → Pos → (Pos [×j]→L[ℝ] Pos) := fun x y =>
    jetSmul j (Φ y) (rieszKernel α (x - y))
  let Kr : Pos → Pos → (Pos [×j]→L[ℝ] Pos) := fun x y =>
    jetSmul j (Φ y) (spRegKernel α R (x - y))
  have hKint' : Integrable (K x) (volume : Measure Pos) :=
    integrable_jetSmul_kernel hα hα2 hC0 hc hΦc hΦ x
  have hKrint' : Integrable (Kr x) (volume : Measure Pos) :=
    integrable_jetSmul_spRegKernel hα hα2 hR hC0 hc hΦc hΦ x
  have hdiff_eq : convJet α j Φ x - regConvJet α R j Φ x =
      ∫ y : Pos, (K x y - Kr x y) := by
    rw [show convJet α j Φ x = ∫ y, K x y from rfl,
      show regConvJet α R j Φ x = ∫ y, Kr x y from rfl]
    exact (integral_sub hKint' hKrint').symm
  let base : Pos → ℝ := (Metric.ball (0 : Pos) (3 * R)).indicator
    (fun z : Pos => ‖z‖ ^ (-α))
  let Ind : Pos → ℝ := fun y => base (x - y)
  have hbase_int : Integrable base (volume : Measure Pos) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (CoulombCutoff.integrableOn_rpow_norm_ball (s := α) hα3 hR3)
  have hInd_int : Integrable Ind (volume : Measure Pos) :=
    hbase_int.comp_sub_left x
  have hInd_val : ∀ y : Pos, Ind y =
      (Metric.ball x (3 * R)).indicator (fun w : Pos => ‖x - w‖ ^ (-α)) y := by
    intro y
    have hmem : y ∈ Metric.ball x (3 * R) ↔ x - y ∈ Metric.ball (0 : Pos) (3 * R) := by
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero]
      rw [show y - x = -(x - y) by abel, norm_neg]
    simp only [Ind, base]
    by_cases hy : y ∈ Metric.ball x (3 * R)
    · rw [Set.indicator_of_mem (hmem.mp hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (mt hmem.mpr hy), Set.indicator_of_notMem hy]
  have hpoint : ∀ y : Pos, ‖K x y - Kr x y‖ ≤ C * 2 * Ind y := by
    intro y
    by_cases hyx : y = x
    · subst y
      have hK0 : K x x = 0 := by
        change jetSmul j (Φ x) (rieszKernel α (x - x)) = 0
        rw [show x - x = (0 : Pos) by abel, rieszKernel_zero]
        apply ContinuousMultilinearMap.ext; intro w
        simp [jetSmul_apply]
      have hzero : RieszChaos.ProofsB.rkFar α (R⁻¹ • (0 : Pos)) = 0 := by
        simp [RieszChaos.ProofsB.rkFar, RieszChaos.ProofsB.rkcut, rieszKernel_zero]
      have hS0 : spRegKernel α R (x - x) = 0 := by
        rw [show x - x = (0 : Pos) by abel, spRegKernel, hzero, smul_zero]
      have hKr0 : Kr x x = 0 := by
        change jetSmul j (Φ x) (spRegKernel α R (x - x)) = 0
        rw [hS0]
        apply ContinuousMultilinearMap.ext; intro w
        simp [jetSmul_apply]
      have hInd0 : Ind x = 0 := by
        rw [hInd_val x, Set.indicator_of_mem (Metric.mem_ball_self hR3)]
        simp [Real.zero_rpow (show -α ≠ 0 by linarith)]
      rw [hK0, hKr0, sub_self, norm_zero, hInd0, mul_zero]
    · have hz : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
      have hzN : ‖rieszKernel α (x - y)‖ = ‖x - y‖ ^ (-α) := norm_rieszKernel α hz
      have hKdiff : ‖rieszKernel α (x - y) - spRegKernel α R (x - y)‖ ≤
          2 * ‖rieszKernel α (x - y)‖ := by
        rw [norm_sub_rev]
        exact spRegKernel_sub_le_two hR (x - y)
      have h1 : ‖K x y - Kr x y‖ = ‖Φ y‖ *
          ‖rieszKernel α (x - y) - spRegKernel α R (x - y)‖ := by
        change ‖jetSmul j (Φ y) (rieszKernel α (x - y)) -
          jetSmul j (Φ y) (spRegKernel α R (x - y))‖ = _
        rw [jetSmul_sub, norm_jetSmul]
      have h2 : ‖K x y - Kr x y‖ ≤ C * (2 * ‖x - y‖ ^ (-α)) := by
        rw [h1, ← hzN]
        calc ‖Φ y‖ * ‖rieszKernel α (x - y) - spRegKernel α R (x - y)‖
            ≤ ‖Φ y‖ * (2 * ‖rieszKernel α (x - y)‖) :=
              mul_le_mul_of_nonneg_left hKdiff (norm_nonneg _)
          _ ≤ C * (2 * ‖rieszKernel α (x - y)‖) := by
              have hΦle : ‖Φ y‖ ≤ C := by
                calc ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖)) := hΦ y
                  _ ≤ C * 1 := by
                      gcongr
                      exact Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg y])
                  _ = C := mul_one C
              exact mul_le_mul_of_nonneg_right hΦle (by positivity)
      by_cases hyball : y ∈ Metric.ball x (3 * R)
      · have hInd : Ind y = ‖x - y‖ ^ (-α) := by
          rw [hInd_val y, Set.indicator_of_mem hyball]
        rw [hInd]
        calc ‖K x y - Kr x y‖ ≤ C * (2 * ‖x - y‖ ^ (-α)) := h2
          _ = C * 2 * ‖x - y‖ ^ (-α) := by ring
      · have hfar : 3 * R ≤ ‖x - y‖ := by
          have hnot : ¬ dist y x < 3 * R := by simpa [Metric.mem_ball] using hyball
          rw [dist_eq_norm, norm_sub_rev] at hnot
          exact le_of_not_gt hnot
        have hbig : 2 * R < ‖x - y‖ := by linarith
        have heq : spRegKernel α R (x - y) = rieszKernel α (x - y) :=
          spRegKernel_eq_rieszKernel_of_two_mul_le hα hR (by linarith)
        have hInd : Ind y = 0 := by
          rw [hInd_val y, Set.indicator_of_notMem hyball]
        rw [hInd, mul_zero]
        have hzero : K x y - Kr x y = 0 := by
          change jetSmul j (Φ y) (rieszKernel α (x - y)) -
            jetSmul j (Φ y) (spRegKernel α R (x - y)) = 0
          rw [jetSmul_sub, heq, sub_self]
          apply ContinuousMultilinearMap.ext; intro w
          simp [jetSmul_apply]
        rw [hzero, norm_zero]
  rw [hdiff_eq]
  have hmono : (∫ y : Pos, ‖K x y - Kr x y‖) ≤ ∫ y : Pos, C * 2 * Ind y :=
    integral_mono (hKint'.sub hKrint').norm (hInd_int.const_mul (C * 2)) hpoint
  have hint_eq : (∫ y : Pos, C * 2 * Ind y) =
      C * 2 * (4 * Real.pi * (3 * R) ^ (3 - α) / (3 - α)) := by
    rw [integral_const_mul]
    congr 1
    have hIntEq : (∫ y : Pos, Ind y) =
        ∫ y : Pos, (Metric.ball x (3 * R)).indicator
          (fun w : Pos => ‖x - w‖ ^ (-α)) y := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => hInd_val y)
    rw [hIntEq, sp_ball_integral_rpow hα3 hR3 x]
  calc ‖∫ y : Pos, (K x y - Kr x y)‖
      ≤ ∫ y : Pos, ‖K x y - Kr x y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Pos, C * 2 * Ind y := hmono
    _ = C * 2 * (4 * Real.pi * (3 * R) ^ (3 - α) / (3 - α)) := hint_eq



end RieszChaos.I1

module

public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.Proofs.Centring
public import RieszChaos.Proofs.VlasovFrame
public import RieszChaos.ProofsB.RieszFlowPotential
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Continuity in time of the pulled-back operator (frozen node `continuousOn_pulledBackOperator`)

Near/far splitting of the pulled-back kernel at scale `R` with a smooth cutoff.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos RieszChaos.ProofsB

namespace RieszChaos.Proofs

/-- A smooth cutoff: `χ(r) = 1 - smoothTransition (r - 1)`. -/
theorem pr_cutoff_exists : ∃ χ : ℝ → ℝ, SmoothCutoff χ := by
  refine ⟨fun r => 1 - Real.smoothTransition (r - 1), ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const))).contDiffOn
  · intro a _ b hb hab
    simp only
    linarith [Real.smoothTransition.monotone (show a - 1 ≤ b - 1 by linarith)]
  · intro r _ hr1
    have : Real.smoothTransition (r - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [this]
  · intro r hr
    have : Real.smoothTransition (r - 1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [this]

/-- The regularised kernel `(1 - χ(‖x‖/R)) K(x)` is continuous for `R > 0`. -/
theorem pr_regKernel_continuous {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    Continuous (regularisedKernel α χ R) := by
  have hfun : regularisedKernel α χ R = fun x : Pos => (1 - χ (‖x‖ / R)) • rieszKernel α x :=
    funext (regularisedKernel_of_pos hR)
  rw [hfun]
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst hx
    have hev : (fun y : Pos => (1 - χ (‖y‖ / R)) • rieszKernel α y) =ᶠ[𝓝 0]
        fun _ => (0 : Pos) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Pos) hR] with y hy
      have hy1 : ‖y‖ / R ≤ 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hy
        rw [div_le_one hR]
        exact hy.le
      have hχ1 := hχ.eq_one (‖y‖ / R) (div_nonneg (norm_nonneg _) hR.le) hy1
      simp [hχ1]
    exact (continuousAt_const).congr hev.symm
  · have hcutC : ContinuousAt (fun y : Pos => 1 - χ (‖y‖ / R)) x := by
      have hs : 0 < ‖x‖ / R := div_pos (norm_pos_iff.2 hx) hR
      have hcd := hχ.contDiffOn.contDiffAt (Ici_mem_nhds hs)
      have hg : ContinuousAt (fun y : Pos => χ (‖y‖ / R)) x :=
        hcd.continuousAt.comp (f := fun y : Pos => ‖y‖ / R)
          ((continuous_norm.div_const R).continuousAt)
      exact continuousAt_const.sub hg
    have hK : ContinuousAt (rieszKernel α) x :=
      (contDiffAt_rieszKernel_one hα.one_lt hx).continuousAt
    exact hcutC.smul hK

/-- The tail mass of the Riesz kernel near the origin tends to zero. -/
theorem pr_tail_tendsto {α : ℝ} (hα : IsRieszExponent α) :
    Tendsto (fun R : ℝ => ∫⁻ h in Metric.closedBall (0 : Pos) (2 * R),
      ENNReal.ofReal ‖rieszKernel α h‖) (𝓝[>] 0) (𝓝 0) := by
  have hfin : ∫⁻ h, ENNReal.ofReal (pr_q α h) ∂(volume : Measure Pos) ≠ ⊤ :=
    (pr_weight_lintegral_lt_top (pr_q_integrable hα) (pr_q_nonneg α)).ne
  have hmeas : Tendsto (fun R : ℝ => (volume : Measure Pos) (Metric.closedBall (0 : Pos) (2 * R)))
      (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun R : ℝ => ENNReal.ofReal ((2 * R) ^ (3 : ℕ))) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun R : ℝ => (2 * R) ^ (3 : ℕ)) := by fun_prop
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have h00 : ((2 : ℝ) * 0) ^ (3 : ℕ) = 0 := by norm_num
      rw [h00] at h0
      simpa using ENNReal.tendsto_ofReal h0
    have hmul := ENNReal.Tendsto.mul_const hpow (b := (volume : Measure Pos) (Metric.ball (0 : Pos) 1))
      (Or.inr (measure_ball_lt_top (μ := (volume : Measure Pos)) (x := (0 : Pos)) (r := 1)).ne)
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R hR
    rw [Measure.addHaar_closedBall _ _ (by linarith [show (0 : ℝ) < R from hR]),
      finrank_euclideanSpace_fin]
  refine (tendsto_setLIntegral_zero (μ := (volume : Measure Pos)) hfin hmeas).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with R hR
  apply setLIntegral_congr_fun measurableSet_closedBall
  intro h hh
  have hn : ‖h‖ ≤ 2 * R := by
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    exact hh
  have hin : h ∈ Metric.ball (0 : Pos) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hR.2]
  simp [pr_q, Set.indicator_of_mem hin]

/-- The velocity score is jointly continuous in `(t, z)` on `[0,T+1] × Phase`. -/
theorem pr_score_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (B : BaseProfile α T f) :
    ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  set S := profileTimeInterval T ×ˢ (univ : Set Phase) with hS
  have hSdiff : UniqueDiffOn ℝ S := by
    apply UniqueDiffOn.prod
    · exact uniqueDiffOn_Icc (by linarith [B.hT])
    · exact uniqueDiffOn_univ
  have hF : ContDiffOn ℝ 1 (fun q : ℝ × Phase => f q.1 q.2) S := B.classical.contDiffOn
  let J : Pos →L[ℝ] ℝ × Phase :=
    (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)
  let D : ℝ × Phase → (Pos →L[ℝ] ℝ) := fun p =>
    (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S p).comp J
  have hD : ContinuousOn D S :=
    (hF.continuousOn_fderivWithin hSdiff (by norm_num)).clm_comp continuousOn_const
  have hkey : ∀ p ∈ S, velocityScore f p.1 p.2 =
      (f p.1 p.2)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm (D p) := by
    rintro ⟨t, z⟩ hp
    have ht : t ∈ profileTimeInterval T := hp.1
    have hpos : 0 < f t z := B.positive t ht z
    have hQ : HasFDerivAt (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)) J z.2 := by
      have h1 : HasFDerivAt (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase))
          ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)))
          z.2 :=
        (hasFDerivAt_const t z.2).prodMk ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
      convert h1 using 1
      ext w
      simp [J]
    have hQS : ∀ w : Pos, ((t, (z.1, w)) : ℝ × Phase) ∈ S := fun w => ⟨ht, mem_univ _⟩
    have hFd : HasFDerivWithinAt (fun q : ℝ × Phase => f q.1 q.2)
        (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)) S (t, z) :=
      (hF.differentiableOn (by norm_num) (t, z) hp).hasFDerivWithinAt
    have hcomp : HasFDerivWithinAt ((fun q : ℝ × Phase => f q.1 q.2) ∘
        (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)))
        ((fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J) univ z.2 :=
      HasFDerivWithinAt.comp z.2 hFd hQ.hasFDerivWithinAt (fun w _ => hQS w)
    have hG : HasFDerivAt (fun w : Pos => f t (z.1, w))
        ((fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J) z.2 :=
      hasFDerivWithinAt_univ.1 hcomp
    have hlog := hG.log (show f t (z.1, z.2) ≠ 0 from hpos.ne')
    rw [velocityScore_of_pos f t z hpos]
    unfold gradient
    have hfd : fderiv ℝ (fun w : Pos => Real.log (f t (z.1, w))) z.2 =
        (f t z)⁻¹ • (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J :=
      hlog.fderiv
    rw [hfd, map_smul]
    rfl
  have hcont : ContinuousOn (fun p : ℝ × Phase =>
      (f p.1 p.2)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm (D p)) S :=
    ((hF.continuousOn.inv₀ (fun p hp => (B.positive p.1 hp.1 p.2).ne')).smul
      ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hD))
  exact hcont.congr (fun p hp => hkey p hp)

end RieszChaos.Proofs

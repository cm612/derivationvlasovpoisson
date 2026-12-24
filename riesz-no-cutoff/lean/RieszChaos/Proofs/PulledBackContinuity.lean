module

public import RieszChaos.Setting.C2Profile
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
theorem pr_score_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (B : C2Profile α T f) :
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
      refine ContinuousLinearMap.ext fun w => ?_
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
  have hcont : ContinuousOn (fun p : ℝ × Phase =>
      (f p.1 p.2)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm (D p)) S :=
    ((hF.continuousOn.inv₀ (fun p hp => (B.positive p.1 hp.1 p.2).ne')).smul
      ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hD))
  exact hcont.congr (fun p hp => hkey p hp)

/-- Squared Cauchy–Schwarz for lintegrals. -/
theorem pr_cs_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ≥0∞}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ^ 2 ∂μ) * ∫⁻ x, b x ^ 2 ∂μ := by
  have hpq : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq ha hb
  have hA : ∀ A : ℝ≥0∞, (A ^ (1 / 2 : ℝ)) ^ 2 = A := fun A => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [ENNReal.rpow_two] at h
  calc (∫⁻ x, a x * b x ∂μ) ^ 2
      ≤ ((∫⁻ x, a x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, b x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ zero_le (by simpa using h) 2
    _ = (∫⁻ x, a x ^ 2 ∂μ) * ∫⁻ x, b x ^ 2 ∂μ := by
        rw [mul_pow, hA, hA]

/-- Hilbert–Schmidt bound: `∫⁻ |∫ K(x,y) f(y)|² dx ≤ (∫∫ |K|²) ∫ |f|²`. -/
theorem pr_hs_sq {μ : Measure Phase} {K : Phase → Phase → ℝ}
    (hKm : Measurable (Function.uncurry K)) (f : Phase → ℝ) (hf : AEMeasurable f μ)
    (hfin : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ ≠ ⊤) :
    ∫⁻ x, ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ∂μ ≤
      (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ) ∂μ) * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  have hpt : ∀ x : Phase, ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ≤
      (∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ) * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
    intro x
    have hmx : AEMeasurable (fun y => ‖K x y‖ₑ) μ :=
      ((hKm.comp (measurable_const.prodMk measurable_id)).enorm).aemeasurable
    have hnorm : ‖∫ y, K x y * f y ∂μ‖ₑ ≤ ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ :=
      (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => eNorm_mul _ _)
    calc ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2
        ≤ (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 := pow_le_pow_left₀ zero_le hnorm 2
      _ ≤ (∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ) * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := pr_cs_sq hmx hf.enorm
  calc ∫⁻ x, ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ) * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ ∂μ := lintegral_mono hpt
    _ = (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ) ∂μ) * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ :=
        lintegral_mul_const' (μ := μ) (∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) (fun x => ∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ) hfin

/-- Norm bound from a squared `L²` estimate: `‖T‖ ≤ √Λ`. -/
theorem pr_norm_le_of_sq {μ : Measure Phase} (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    {K : Phase → Phase → ℝ}
    (hT : ∀ f : Lp ℝ 2 μ, ∀ᵐ x ∂μ, (T f : Phase → ℝ) x = ∫ y, K x y * (f : Phase → ℝ) y ∂μ)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ f : Lp ℝ 2 μ, ∫⁻ x, ‖∫ y, K x y * (f : Phase → ℝ) y ∂μ‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal Λ * ∫⁻ y, ‖(f : Phase → ℝ) y‖ₑ ^ 2 ∂μ) :
    ‖T‖ ≤ Real.sqrt Λ := by
  refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun f => ?_
  have hsq : ‖T f‖ ^ 2 ≤ (Real.sqrt Λ * ‖f‖) ^ 2 := by
    have e1 : ‖T f‖ = (eLpNorm (⇑(T f)) 2 μ).toReal := Lp.norm_def _
    have e2 : ‖f‖ = (eLpNorm (⇑f) 2 μ).toReal := Lp.norm_def f
    have hTf : (∫⁻ x, ‖(T f : Phase → ℝ) x‖ₑ ^ 2 ∂μ) =
        ∫⁻ x, ‖∫ y, K x y * (f : Phase → ℝ) y ∂μ‖ₑ ^ 2 ∂μ :=
      lintegral_congr_ae (by filter_upwards [hT f] with x hx; rw [hx])
    have hfin : ∫⁻ y, ‖(f : Phase → ℝ) y‖ₑ ^ 2 ∂μ ≠ ⊤ := by
      have := pr_lp_sq_lt_top f
      exact this.ne
    have hΛf : ENNReal.ofReal Λ * ∫⁻ y, ‖(f : Phase → ℝ) y‖ₑ ^ 2 ∂μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    rw [e1, e2, pr_eLpNorm_sq _ (Lp.memLp (T f)), mul_pow, Real.sq_sqrt hΛ0,
      pr_eLpNorm_sq _ (Lp.memLp f), hTf]
    calc (∫⁻ x, ‖∫ y, K x y * (f : Phase → ℝ) y ∂μ‖ₑ ^ 2 ∂μ).toReal
        ≤ (ENNReal.ofReal Λ * ∫⁻ y, ‖(f : Phase → ℝ) y‖ₑ ^ 2 ∂μ).toReal :=
          ENNReal.toReal_mono hΛf (hΛ f)
      _ = Λ * (∫⁻ y, ‖(f : Phase → ℝ) y‖ₑ ^ 2 ∂μ).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hΛ0]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Uniform phase-space mass bound: `∫ G(w.1) dμ_t(w) ≤ c ∫ G dy` for measurable `G ≥ 0`. -/
theorem pr_phase_spatial {α T : ℝ} {f : ℝ → Phase → ℝ} (B : C2Profile α T f) :
    ∃ c : ENNReal, c < ⊤ ∧ ∀ t ∈ profileTimeInterval T, ∀ G : Pos → ENNReal, Measurable G →
      ∫⁻ w, G w.1 ∂(vlasovMeasure f t) ≤ c * ∫⁻ y, G y ∂(volume : Measure Pos) := by
  obtain ⟨C, hC0, hC⟩ := pr_decay_value B
  have hA0 : ∀ y : Pos, 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := fun y => Real.rpow_nonneg (by positivity) _
  have hA1 : ∀ y : Pos, (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ 1 := fun y =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
  have hc0 : 0 ≤ C * 2 ^ 8 := mul_nonneg hC0 (by positivity)
  have hpt : ∀ t ∈ profileTimeInterval T, ∀ w : Phase, f t w ≤ C * 2 ^ 8 *
      ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
    intro t ht w
    calc f t w ≤ ‖f t w‖ := Real.le_norm_self _
      _ ≤ C * (2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
          (hC t ht w).trans (mul_le_mul_of_nonneg_left (pr_jb_pow_bound w) hC0)
      _ = C * 2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ))) := by ring
  refine ⟨ENNReal.ofReal (C * 2 ^ 8) *
      ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (pr_weight_lintegral_lt_top pr_ipow4_integrable hA0), fun t ht G hG => ?_⟩
  have hGm : Measurable (fun w : Phase => G w.1) := hG.comp measurable_fst
  have hpt' := hpt t ht
  rw [vlasovMeasure, lintegral_withDensity_eq_lintegral_mul _ (pr_density_measurable B ht) hGm]
  have hpw : ∀ w : Phase, (ENNReal.ofReal (f t w) * G w.1) ≤
      (G w.1 * ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
        ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
    intro w
    have hp : 0 ≤ C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)) := mul_nonneg hc0 (hA0 w.1)
    calc ENNReal.ofReal (f t w) * G w.1 ≤ ENNReal.ofReal (C * 2 ^ 8 *
          ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) * G w.1 :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hpt' w)) zero_le
      _ = (G w.1 * ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
          rw [show C * 2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ))) =
            C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)) by ring,
            ENNReal.ofReal_mul hp]
          ring
  have hX : ∫⁻ y, G y * ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ)))
      ∂(volume : Measure Pos) ≤ (∫⁻ y, G y ∂(volume : Measure Pos)) * ENNReal.ofReal (C * 2 ^ 8) := by
    calc ∫⁻ y, G y * ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ)))
          ∂(volume : Measure Pos)
        ≤ ∫⁻ y, G y * ENNReal.ofReal (C * 2 ^ 8) ∂(volume : Measure Pos) :=
          lintegral_mono fun y => mul_le_mul_of_nonneg_left
            (ENNReal.ofReal_le_ofReal (by
              have := hA1 y
              have hy0 : 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := hA0 y
              nlinarith)) zero_le
      _ = (∫⁻ y, G y ∂(volume : Measure Pos)) * ENNReal.ofReal (C * 2 ^ 8) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  calc ∫⁻ w, ENNReal.ofReal (f t w) * G w.1 ∂(volume : Measure Phase)
      ≤ ∫⁻ w, (G w.1 * ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) ∂(volume : Measure Phase) := lintegral_mono hpw
    _ = (∫⁻ y, G y * ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) *
          ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) :=
        lintegral_prod_mul (f := fun y : Pos => G y * ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ))))
          (g := fun v : Pos => ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))))
          ((hG.mul ((measurable_const.mul ((measurable_const.add measurable_norm).pow_const _)).ennreal_ofReal)).aemeasurable)
          (((measurable_const.add measurable_norm).pow_const _).ennreal_ofReal.aemeasurable)
    _ ≤ ((∫⁻ y, G y ∂(volume : Measure Pos)) * ENNReal.ofReal (C * 2 ^ 8)) *
          ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) :=
        mul_le_mul_of_nonneg_right hX zero_le
    _ = (ENNReal.ofReal (C * 2 ^ 8) *
          ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) *
          ∫⁻ y, G y ∂(volume : Measure Pos) := by ring

end RieszChaos.Proofs

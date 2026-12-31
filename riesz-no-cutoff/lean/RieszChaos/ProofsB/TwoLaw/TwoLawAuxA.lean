module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.TwoLaw.ProofsMass
public import RieszChaos.ProofsB.TwoLaw.IndBPair

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB.TwoLaw

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- The profile `f` has mass one at each time of the profile interval (lower integral form). -/
lemma gaA_fs_lintegral_one {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPath α T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    ∫⁻ z : Phase, ENNReal.ofReal (f s z) ∂(volume : Measure Phase) = 1 := by
  have hint : Integrable (f s) (volume : Measure Phase) := hbase.classical.integrable s hs
  have hnn : 0 ≤ᵐ[(volume : Measure Phase)] f s :=
    Filter.Eventually.of_forall fun z => hbase.nonnegative s hs z
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, pr_mass_one_gen hbase s hs]
  simp

/-- Spatial-marginal form: `∫⁻ x', ∫⁻ v', f_s(x', v') = 1`. -/
lemma gaA_R_lintegral_one {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPath α T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    ∫⁻ x' : Pos, ∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v')) = 1 := by
  have hfm : Measurable (fun z : Phase => ENNReal.ofReal (f s z)) :=
    ENNReal.measurable_ofReal.comp (hbase.schwartz.contDiff s hs).continuous.measurable
  rw [← gaA_fs_lintegral_one hbase hs, Measure.volume_eq_prod]
  exact (lintegral_prod _ (hfm.aemeasurable)).symm

/-- The inner integral of the Riesz kernel against the Vlasov measure of `f`. -/
lemma gaA_inner_eq_f {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPath α T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (x : Pos) :
    ∫⁻ z : Phase, ENNReal.ofReal (‖x - z.1‖ ^ (-α)) ∂(vlasovMeasure f s)
      = ∫⁻ x' : Pos, (∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v'))) *
          ENNReal.ofReal (‖x - x'‖ ^ (-α)) := by
  have hfm : Measurable (fun z : Phase => ENNReal.ofReal (f s z)) :=
    ENNReal.measurable_ofReal.comp (hbase.schwartz.contDiff s hs).continuous.measurable
  have hgm : Measurable (fun z : Phase => ENNReal.ofReal (‖x - z.1‖ ^ (-α))) :=
    ENNReal.measurable_ofReal.comp
      ((indb_kernel_norm_measurable α).comp (measurable_const.sub measurable_fst))
  unfold vlasovMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hfm hgm, Measure.volume_eq_prod]
  rw [lintegral_prod _ ((hfm.mul hgm).aemeasurable)]
  refine lintegral_congr fun x' => ?_
  simp only [Pi.mul_apply]
  have hae : AEMeasurable (fun v' : Pos => ENNReal.ofReal (f s (x', v'))) volume :=
    (hfm.comp measurable_prodMk_left).aemeasurable
  rw [lintegral_mul_const'' _ hae]

/-- A lower integral against the sampling law `lawN N` is bounded by the bound against `lawD`. -/
lemma gaA_lintegral_lawN_le {α T : ℝ} {f : ℝ → Phase → ℝ} {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    (hbase : GPack α T f lawN lawD) (N : ℕ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {g : Phase → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∫⁻ z : Phase, g z ∂(vlasovMeasure lawD s) ≤ B) :
    ∫⁻ z : Phase, g z ∂(vlasovMeasure (lawN N) s) ≤ B :=
  (hbase.lintegral_lawN_le N hs g).trans h

/-- The Riesz field kernel of `f` is integrable uniformly: the kernel integral against the Vlasov
measure of `f` is bounded in `x` and `s`. -/
lemma gaA_mu_kernel_bound_f {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hbase : GPath α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos,
      ∫⁻ z : Phase, ENNReal.ofReal (‖rieszKernel α (x - position z)‖) ∂(vlasovMeasure f s)
        ≤ ENNReal.ofReal C := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hd : (Module.finrank ℝ Pos : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨M, hMne, hMx⟩ := indb_spatial_lintegral_le_gen hbase hs hd
  have hI := indb_loc_lintegral_lt_top (α := α) hα.2
  have hM' : M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hMne hI.ne, ENNReal.one_ne_top⟩
  refine ⟨(M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) + 1).toReal, ENNReal.toReal_nonneg, fun x => ?_⟩
  rw [ENNReal.ofReal_toReal hM']
  have hkey : ∀ z : Phase, ENNReal.ofReal (‖rieszKernel α (x - position z)‖) =
      ENNReal.ofReal (‖x - z.1‖ ^ (-α)) := by
    intro z
    rw [indb_kernel_norm_eq hα0]
    rfl
  simp_rw [hkey]
  rw [gaA_inner_eq_f hbase hs x]
  calc _ ≤ M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
          (fun u : Pos => ‖u‖ ^ (-α)) u)) +
        ∫⁻ x' : Pos, ∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v')) :=
        indb_inner_le hα0 hMne (R := fun x' => ∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v')))
          (fun x' => hMx x') x
    _ = _ := by rw [gaA_R_lintegral_one hbase hs]

/-- The kernel is integrable against the Vlasov measure of `f`. -/
lemma gaA_kernel_integrable_f {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hbase : GPath α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun z : Phase => rieszKernel α (x - position z)) (vlasovMeasure f s) := by
  obtain ⟨C, hC0, hC⟩ := gaA_mu_kernel_bound_f hα hbase hs
  have hmeasK : Measurable (fun z : Phase => rieszKernel α (x - position z)) :=
    (indd_kernel_meas α).comp (measurable_const.sub measurable_fst)
  refine (integrable_norm_iff hmeasK.aestronglyMeasurable).mp ⟨hmeasK.norm.aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => norm_nonneg _)).mpr
    (lt_of_le_of_lt (hC x) ENNReal.ofReal_lt_top)

/-- The total mass of the sampling density `lawD` is bounded uniformly in the time. -/
lemma gaA_lawD_mass_bound {α T : ℝ} {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPack α T f lawN lawD) :
    ∃ MD : ℝ, 0 ≤ MD ∧ ∀ t ∈ profileTimeInterval T, ∫ z : Phase, lawD t z ≤ MD := by
  obtain ⟨C, hC, hb⟩ := gp_lawD_bound_prod hbase
  refine ⟨C * ∫ z : Phase, ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)), ?_, fun t ht => ?_⟩
  · exact mul_nonneg hC (integral_nonneg fun z => by positivity)
  · calc ∫ z : Phase, lawD t z
        ≤ ∫ z : Phase, C * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) :=
          integral_mono (hbase.lawD_integrable ht) (gp_phase_majorant_integrable C)
            (fun z => hb t ht z.1 z.2)
      _ = C * ∫ z : Phase, ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) :=
          integral_const_mul _ _

/-- The spatial marginal of `f` is bounded uniformly in the time of the profile interval. -/
lemma gaA_spatial_uniform {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPath α T f)
    (hd : (Module.finrank ℝ Pos : ℝ) < 4) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ v : Pos, ENNReal.ofReal (f t (x, v)) ≤ M := by
  obtain ⟨C, hC0, hC⟩ := hbase.schwartz.bound 0 4
  have hg : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)) (volume : Measure Pos) :=
    integrable_rpow_neg_one_add_norm_sq hd
  have hrp : ∀ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
    intro v
    rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  have hbound : ∀ t ∈ profileTimeInterval T, ∀ x v : Pos,
      f t (x, v) ≤ C * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
    intro t ht x v
    have h := hC t ht (x, v)
    rw [norm_iteratedFDeriv_zero] at h
    have hJ : japaneseBracket (x, v) ^ 4 = (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by
      unfold japaneseBracket phaseNormSq
      have hsq : Real.sqrt (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 = 1 + (‖x‖ ^ 2 + ‖v‖ ^ 2) :=
        Real.sq_sqrt (by positivity)
      calc Real.sqrt (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 4
          = (Real.sqrt (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2) ^ 2 := by ring
        _ = (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by rw [hsq]
    rw [hJ] at h
    have hP : 0 < (1 + ‖v‖ ^ 2) ^ 2 := by positivity
    have hle : (1 + ‖v‖ ^ 2) ^ 2 ≤ (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [sq_nonneg ‖x‖]
    have hfnn : 0 ≤ ‖f t (x, v)‖ := norm_nonneg _
    have hprod : ‖f t (x, v)‖ * (1 + ‖v‖ ^ 2) ^ 2 ≤ C := by
      have h2 : ‖f t (x, v)‖ * (1 + ‖v‖ ^ 2) ^ 2
          ≤ ‖f t (x, v)‖ * (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hle hfnn
      have h3 : ‖f t (x, v)‖ * (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 ≤ C := by
        rw [mul_comm]; exact h
      exact h2.trans h3
    rw [hrp v]
    have hfle : f t (x, v) ≤ ‖f t (x, v)‖ := Real.le_norm_self _
    have : ‖f t (x, v)‖ ≤ C * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hP]
      linarith [hprod]
    linarith [this, mul_comm C (((1 + ‖v‖ ^ 2) ^ 2)⁻¹)]
  refine ⟨∫⁻ v : Pos, ENNReal.ofReal (C * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)), ?_,
    fun t ht x => lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hbound t ht x v)⟩
  exact (hg.const_mul C).lintegral_lt_top.ne

/-- The Riesz kernel integral against the Vlasov measure of `f` is bounded uniformly in time. -/
lemma gaA_mu_kernel_bound_f_uniform {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : GPath α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ z : Phase, ENNReal.ofReal (‖rieszKernel α (x - position z)‖) ∂(vlasovMeasure f s)
        ≤ ENNReal.ofReal C := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hd : (Module.finrank ℝ Pos : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨M, hMne, hMx⟩ := gaA_spatial_uniform hbase hd
  have hI := indb_loc_lintegral_lt_top (α := α) hα.2
  have hM' : M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hMne hI.ne, ENNReal.one_ne_top⟩
  refine ⟨(M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) + 1).toReal, ENNReal.toReal_nonneg, fun s hs x => ?_⟩
  rw [ENNReal.ofReal_toReal hM']
  have hkey : ∀ z : Phase, ENNReal.ofReal (‖rieszKernel α (x - position z)‖) =
      ENNReal.ofReal (‖x - z.1‖ ^ (-α)) := by
    intro z
    rw [indb_kernel_norm_eq hα0]
    rfl
  simp_rw [hkey]
  rw [gaA_inner_eq_f hbase hs x]
  calc _ ≤ M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
          (fun u : Pos => ‖u‖ ^ (-α)) u)) +
        ∫⁻ x' : Pos, ∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v')) :=
        indb_inner_le hα0 hMne (R := fun x' => ∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v')))
          (fun x' => hMx s hs x') x
    _ = _ := by rw [gaA_R_lintegral_one hbase hs]

/-- The difference `predictionQ - rieszKernel` is integrable against the sampling density `lawD`
(its pointwise bound is the one of the volume estimate, times the bounded density `lawD`). -/
lemma gaA_Q_diff_integrable_lawD {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ}
    {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) {N : ℕ} (hN1 : 1 ≤ N) {lval : ℝ} (hlpos : 0 < lval)
    (hlh : lval < signH row N) {t : ℝ} (ht : t ∈ profileTimeInterval T) (ξ : Phase) :
    Integrable (fun z : Phase =>
      ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖)
      (vlasovMeasure lawD t) := by
  have hd1 : (row.d : ℝ) < 1 := by
    have := (s2_row_d_nonneg_and_lt_half hrow).2
    linarith
  obtain ⟨Cdiff, hCdiff0, hCdiff⟩ := s2_Q_sub_kernel_uniform hα hχ row hd1
  obtain ⟨C, hC0, hb⟩ := gp_lawD_bound_prod hbase
  have hθ0 : 0 < predictionTheta row N lval := s2_predictionTheta_pos row hN1 hlpos
  have hθ1 : predictionTheta row N lval ≤ 1 :=
    (s2_predictionTheta_lt_one hrow hN1 hlpos hlh).le
  have hh1 : signH row N ≤ 1 := s2_signH_le_one hrow hN1
  have hBpos : ∀ W : Pos, 0 < predictionRadius row N lval W :=
    fun W => s2_predictionRadius_pos row hN1 hlpos W
  have hBle1 : ∀ W : Pos, predictionRadius row N lval W ≤ 1 := by
    intro W
    have h1 := s2_predictionRadius_le_h_theta hrow hN1 hlpos hlh W
    calc predictionRadius row N lval W
        ≤ signH row N * predictionTheta row N lval := h1
      _ ≤ 1 * predictionTheta row N lval :=
          mul_le_mul_of_nonneg_right hh1 hθ0.le
      _ = predictionTheta row N lval := one_mul _
      _ ≤ 1 := hθ1
  let g : Phase → ℝ := fun z =>
    ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2) - rieszKernel α (ξ.1 - z.1)‖
  have hYmap_meas : Measurable (fun z : Phase => ξ.1 - z.1) :=
    measurable_const.sub measurable_fst
  have hWmap_meas : Measurable (fun z : Phase => ξ.2 - z.2) :=
    measurable_const.sub measurable_snd
  let Qpair : Pos × Pos → Pos := fun p => predictionQ α χ row N lval p.1 p.2
  have hQpair_meas : Measurable Qpair := measurable_predictionQ hχ row N lval
  have hQz_meas : Measurable (fun z : Phase =>
      predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2)) := by
    have hpair : Measurable (fun z : Phase => (ξ.1 - z.1, ξ.2 - z.2)) :=
      hYmap_meas.prodMk hWmap_meas
    have h1 : Measurable (fun z : Phase => Qpair (ξ.1 - z.1, ξ.2 - z.2)) :=
      hQpair_meas.comp hpair
    convert h1 using 1
  have hKz_meas : Measurable (fun z : Phase => rieszKernel α (ξ.1 - z.1)) :=
    (ProofsB.measurable_rieszKernel α).comp hYmap_meas
  have hg_meas : Measurable g := (hQz_meas.sub hKz_meas).norm
  have hg_wide : ∀ z : Phase, g z ≤ Cdiff *
      ((Metric.closedBall ξ.1 2).indicator (fun x : Pos => ‖ξ.1 - x‖ ^ (-α)) z.1) := by
    intro z
    have h1 := hCdiff hN1 hlpos hlh.le (ξ.1 - z.1) (ξ.2 - z.2)
    by_cases hc : ‖ξ.1 - z.1‖ ≤ 2 * predictionRadius row N lval (ξ.2 - z.2)
    · have h2 : ‖ξ.1 - z.1‖ ≤ 2 := by
        have := hBle1 (ξ.2 - z.2); linarith
      have hmem : z.1 ∈ Metric.closedBall ξ.1 2 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using h2
      have hxval : (Metric.closedBall ξ.1 2).indicator
          (fun x : Pos => ‖ξ.1 - x‖ ^ (-α)) z.1 = ‖ξ.1 - z.1‖ ^ (-α) := by
        rw [Set.indicator_of_mem hmem]
      rw [if_pos hc] at h1
      rw [hxval]
      simpa [g] using h1
    · rw [if_neg hc] at h1
      have hg0 : g z = 0 := le_antisymm (by simpa [g] using h1) (norm_nonneg _)
      rw [hg0]
      have hxnonneg : 0 ≤ (Metric.closedBall ξ.1 2).indicator
          (fun x : Pos => ‖ξ.1 - x‖ ^ (-α)) z.1 :=
        Set.indicator_nonneg (fun x _ => Real.rpow_nonneg (norm_nonneg _) _) _
      exact mul_nonneg hCdiff0 hxnonneg
  
  have hx_int : Integrable (fun x : Pos =>
      (Metric.closedBall ξ.1 2).indicator (fun x : Pos => ‖ξ.1 - x‖ ^ (-α)) x)
      (volume : Measure Pos) :=
    s2_shifted_closedBall_rpow_integrable hα.lt_three ξ.1 2 (by norm_num)
  have hv_int : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  let hx : Pos → ℝ := fun x =>
    (Metric.closedBall ξ.1 2).indicator (fun x : Pos => ‖ξ.1 - x‖ ^ (-α)) x
  have hM : Integrable (fun z : Phase => (C * Cdiff) * (hx z.1 * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)))
      (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod Pos Pos]
    exact (hx_int.mul_prod hv_int).const_mul (C * Cdiff)
  have hgi : Integrable (fun z : Phase => lawD t z * g z) (volume : Measure Phase) := by
    refine hM.mono' ((hbase.lawD_cont t ht).measurable.mul hg_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    have hg0 : 0 ≤ g z := norm_nonneg _
    have hl0 : 0 ≤ lawD t z := hbase.lawD_nonneg ht z
    rw [Real.norm_of_nonneg (mul_nonneg hl0 hg0)]
    have hxnn : 0 ≤ hx z.1 :=
      Set.indicator_nonneg (fun x _ => Real.rpow_nonneg (norm_nonneg _) _) _
    have hb0 : 0 ≤ (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ) := Real.rpow_nonneg (by positivity) _
    have ha0 : 0 ≤ (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) := Real.rpow_nonneg (by positivity) _
    have ha1 : (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖z.1‖ ^ 2 := by nlinarith [sq_nonneg ‖z.1‖]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have hlz : lawD t z ≤ C * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) :=
      hb t ht z.1 z.2
    have hgw : g z ≤ Cdiff * hx z.1 := hg_wide z
    calc lawD t z * g z
        ≤ (C * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ))) * (Cdiff * hx z.1) :=
          mul_le_mul hlz hgw hg0 (mul_nonneg hC0 (mul_nonneg ha0 hb0))
      _ ≤ (C * (1 * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ))) * (Cdiff * hx z.1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha1 hb0) hC0)
            (mul_nonneg hCdiff0 hxnn)
      _ = (C * Cdiff) * (hx z.1 * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) := by ring
  have hdens : Measurable (fun z : Phase => ENNReal.ofReal (lawD t z)) :=
    (hbase.lawD_cont t ht).measurable.ennreal_ofReal
  have hfin : ∀ᵐ z : Phase ∂(volume : Measure Phase), ENNReal.ofReal (lawD t z) < ⊤ :=
    Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' hdens hfin]
  refine hgi.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal (hbase.lawD_nonneg ht z), smul_eq_mul]
  rfl


end RieszChaos.ProofsB.TwoLaw

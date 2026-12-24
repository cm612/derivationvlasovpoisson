module

public import RieszChaos.ProofsB.VBE2
public import RieszChaos.ProofsB.BackwardValueContinuity
public import RieszChaos.ProofsB.KernelBridge
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

lemma norm_rieszKernel_pow_eq {p : ℝ} {u : Pos} (hu : u ≠ 0) :
    ‖rieszKernel 2 u‖ ^ p = ‖u‖ ^ (-(2 * p)) := by
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  rw [norm_rieszKernel 2 hu]
  rw [← Real.rpow_mul hu0]
  congr 1
  ring

lemma integrableOn_norm_rieszKernel_pow_ball {p : ℝ} (hp0 : 0 < p) (hp3 : 2 * p < 3) :
    IntegrableOn (fun u : Pos => ‖rieszKernel 2 u‖ ^ p) (Metric.ball (0 : Pos) 1)
      (volume : Measure Pos) := by
  have hfin : Module.finrank ℝ Pos = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]
    simp
  have hdim : 1 ≤ Module.finrank ℝ Pos := by rw [hfin]; norm_num
  have hα : 2 * p < Module.finrank ℝ Pos := by rw [hfin]; exact hp3
  have hmeas : AEStronglyMeasurable (fun u : Pos => ‖rieszKernel 2 u‖ ^ p)
      (volume : Measure Pos) := by
    have hKm := (pr_rieszKernel_measurable 2).norm
    exact (hKm.pow_const p).aestronglyMeasurable
  refine integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure Pos)) (f := fun u : Pos =>
      ‖rieszKernel 2 u‖ ^ p) (C := 1) (α := 2 * p) (r := 1) hdim hα ?_ hmeas
  filter_upwards with u
  by_cases hu : u = 0
  · subst u
    have hzp : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp0.ne'
    have hzm : (0 : ℝ) ^ (-(2 * p)) = 0 := Real.zero_rpow (by linarith : -(2 * p) ≠ 0)
    simp [rieszKernel_zero, hzp, hzm]
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    rw [norm_rieszKernel_pow_eq hu]
    rw [one_mul]

/-- Translation-invariant bound for the `p`-th power of the Riesz kernel on a unit
ball around any spatial point. -/
lemma integral_ball_rieszKernel_pow_le {p : ℝ} (hp0 : 0 < p) (hp3 : 2 * p < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos,
      (∫ y in Metric.ball x 1, ‖rieszKernel 2 (x - y)‖ ^ p
        ∂(volume : Measure Pos)) ≤ C := by
  let C : ℝ := ∫ u in Metric.ball (0 : Pos) 1, ‖rieszKernel 2 u‖ ^ p
  have hC0 : 0 ≤ C := integral_nonneg fun u => Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨C, hC0, fun x => ?_⟩
  have hmp : MeasurePreserving (fun y : Pos => x - y) (volume : Measure Pos) volume :=
    Measure.measurePreserving_sub_left volume x
  have emb : MeasurableEmbedding (fun y : Pos => x - y) :=
    (Homeomorph.subLeft x).measurableEmbedding
  have hpre : (fun y : Pos => x - y) ⁻¹' (Metric.ball (0 : Pos) 1) = Metric.ball x 1 := by
    ext y
    simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have h := hmp.setIntegral_preimage_emb emb (fun u : Pos => ‖rieszKernel 2 u‖ ^ p)
    (Metric.ball (0 : Pos) 1)
  rw [hpre] at h
  have hfun : (fun y : Pos => ‖rieszKernel 2 (x - y)‖ ^ p) =
      (fun u : Pos => ‖rieszKernel 2 u‖ ^ p) ∘ (fun y : Pos => x - y) := rfl
  have h' : (∫ y in Metric.ball x 1, ‖rieszKernel 2 (x - y)‖ ^ p) = C := by
    rw [hfun]
    exact h
  rw [h']


lemma measurable_spatialDensity_slice {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (spatialDensity f s) := by
  have hcont : Continuous (spatialDensity f s) := by
    have hc := m6_spatialDensity_joint_continuousOn h
    have hmap : ContinuousOn (fun y : Pos => (s, y)) Set.univ :=
      continuousOn_const.prodMk continuousOn_id
    have hcomp := hc.comp hmap (fun y _ => ⟨hs, Set.mem_univ _⟩)
    exact continuousOn_univ.mp hcomp
  exact hcont.measurable

lemma spatialDensity_mul_rieszKernel_pow_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {p : ℝ} (hp0 : 0 < p) (hp3 : 2 * p < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun y : Pos => spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p)
        (volume : Measure Pos) ∧
      (∫ y : Pos, spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p
        ∂(volume : Measure Pos)) ≤ C := by
  obtain ⟨Cρ, hCρ0, hρ_bound⟩ := m6_spatialDensity_decay h
  obtain ⟨Cball, hCball0, hCball⟩ := integral_ball_rieszKernel_pow_le (p := p) hp0 hp3
  let W : Pos → ℝ := fun y : Pos => (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)
  have hW_int : Integrable W (volume : Measure Pos) :=
    m6_integrable_one_add_norm_sq_neg_two
  let Cdecay : ℝ := ∫ y : Pos, W y ∂(volume : Measure Pos)
  have hCdecay0 : 0 ≤ Cdecay := integral_nonneg fun y => Real.rpow_nonneg (by positivity) _
  refine ⟨Cρ * (Cball + Cdecay), mul_nonneg hCρ0 (add_nonneg hCball0 hCdecay0), ?_⟩
  intro s hs x
  have hρ_meas : Measurable (spatialDensity f s) := measurable_spatialDensity_slice h hs
  have hρ_nonneg : ∀ y : Pos, 0 ≤ spatialDensity f s y := fun y =>
    integral_nonneg fun v => (h.positive s hs (y, v)).le
  have hK_meas : Measurable (fun y : Pos => ‖rieszKernel 2 (x - y)‖ ^ p) := by
    exact (((pr_rieszKernel_measurable 2).comp (measurable_const.sub measurable_id)).norm).pow_const p
  have hprod_meas : Measurable (fun y : Pos =>
      spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p) :=
    hρ_meas.mul hK_meas
  let B : Set Pos := Metric.ball x 1
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hK_int_ball : IntegrableOn (fun y : Pos => ‖rieszKernel 2 (x - y)‖ ^ p) B volume := by
    have hball := integrableOn_norm_rieszKernel_pow_ball (p := p) hp0 hp3
    have hqI : Integrable
        (Set.indicator (Metric.ball (0 : Pos) 1) (fun u : Pos => ‖rieszKernel 2 u‖ ^ p))
        (volume : Measure Pos) :=
      (integrable_indicator_iff measurableSet_ball).2 hball
    have hshift := hqI.comp_sub_right x
    have hEq : (fun t : Pos => Set.indicator (Metric.ball (0 : Pos) 1)
          (fun u : Pos => ‖rieszKernel 2 u‖ ^ p) (t - x)) =
        Set.indicator B (fun t : Pos => ‖rieszKernel 2 (x - t)‖ ^ p) := by
      funext t
      by_cases ht : t ∈ B
      · have htx : t - x ∈ Metric.ball (0 : Pos) 1 := by
          simpa [B, Metric.mem_ball, dist_eq_norm] using ht
        rw [Set.indicator_of_mem htx, Set.indicator_of_mem ht]
        congr 1
        rw [show x - t = -(t - x) by abel, rieszKernel_neg, norm_neg]
      · have htx : t - x ∉ Metric.ball (0 : Pos) 1 := by
          simpa [B, Metric.mem_ball, dist_eq_norm] using ht
        rw [Set.indicator_of_notMem htx, Set.indicator_of_notMem ht]
    rw [hEq] at hshift
    exact (integrable_indicator_iff hBmeas).1 hshift
  let M : Pos → ℝ := fun y : Pos =>
    Cρ * (Set.indicator B (fun y : Pos => ‖rieszKernel 2 (x - y)‖ ^ p) y + W y)
  have hM_int : Integrable M (volume : Measure Pos) := by
    have hind : Integrable (Set.indicator B (fun y : Pos => ‖rieszKernel 2 (x - y)‖ ^ p))
        (volume : Measure Pos) :=
      (integrable_indicator_iff hBmeas).2 hK_int_ball
    exact (hind.add hW_int).const_mul Cρ
  have hpoint : ∀ y : Pos, ‖spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p‖ ≤ M y := by
    intro y
    have hρnn : 0 ≤ spatialDensity f s y := hρ_nonneg y
    have hKnn : 0 ≤ ‖rieszKernel 2 (x - y)‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρnn hKnn)]
    have hWle1 : W y ≤ 1 := by
      have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
      exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖y‖]) (by norm_num)
    have hρle : spatialDensity f s y ≤ Cρ * W y := by
      have := hρ_bound s hs y
      rw [abs_of_nonneg hρnn] at this
      exact this
    by_cases hy : y ∈ B
    · simp only [M, Set.indicator_of_mem hy]
      have hWnonneg : 0 ≤ W y := Real.rpow_nonneg (by positivity) _
      have hKle : spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p ≤
          Cρ * ‖rieszKernel 2 (x - y)‖ ^ p := by
        have : spatialDensity f s y ≤ Cρ := by
          calc spatialDensity f s y ≤ Cρ * W y := hρle
            _ ≤ Cρ * 1 := mul_le_mul_of_nonneg_left hWle1 hCρ0
            _ = Cρ := mul_one _
        exact mul_le_mul_of_nonneg_right this hKnn
      have hle2 : Cρ * ‖rieszKernel 2 (x - y)‖ ^ p ≤
          Cρ * (‖rieszKernel 2 (x - y)‖ ^ p + W y) := by
        apply mul_le_mul_of_nonneg_left _ hCρ0
        linarith
      exact hKle.trans hle2
    · simp only [M, Set.indicator_of_notMem hy, zero_add]
      have hKle1 : ‖rieszKernel 2 (x - y)‖ ^ p ≤ 1 := by
        have hdist : 1 ≤ ‖x - y‖ := by
          have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
          have hdeq : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
          rw [hdeq] at hnot
          exact le_of_not_gt hnot
        have hne : x - y ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hdist
          norm_num at hdist
        rw [norm_rieszKernel 2 hne]
        have hle1 : ‖x - y‖ ^ (-2 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hdist (by norm_num)
        simpa using Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hle1 hp0.le
      calc spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p
          ≤ (Cρ * W y) * 1 := mul_le_mul hρle hKle1 hKnn (mul_nonneg hCρ0 (Real.rpow_nonneg (by positivity) _))
        _ = Cρ * W y := by ring
  have hprod_int : Integrable (fun y : Pos =>
      spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p) (volume : Measure Pos) :=
    Integrable.mono' hM_int hprod_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hpoint)
  have hleM : (fun y : Pos => spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p) ≤ M := by
    intro y
    have h := hpoint y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ_nonneg y)
      (Real.rpow_nonneg (norm_nonneg _) _))] at h
    exact h
  have hmono := integral_mono hprod_int hM_int hleM
  have hM_eval : (∫ y : Pos, M y ∂(volume : Measure Pos)) =
      Cρ * ((∫ y in B, ‖rieszKernel 2 (x - y)‖ ^ p ∂(volume : Measure Pos)) + Cdecay) := by
    simp only [M]
    rw [integral_const_mul, integral_add]
    · congr 1
      rw [integral_indicator hBmeas]
    · exact (integrable_indicator_iff hBmeas).2 hK_int_ball
    · exact hW_int
  have hbound : (∫ y : Pos, M y ∂(volume : Measure Pos)) ≤ Cρ * (Cball + Cdecay) := by
    rw [hM_eval]
    apply mul_le_mul_of_nonneg_left _ hCρ0
    have := hCball x
    linarith [this]
  exact ⟨hprod_int, hmono.trans (by simpa using hbound)⟩


lemma phase_rieszKernel_pow_integral_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {p : ℝ} (hp0 : 0 < p) (hp3 : 2 * p < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun z : Phase => f s z * ‖rieszKernel 2 (x - position z)‖ ^ p)
        (volume : Measure Phase) ∧
      (∫ z : Phase, f s z * ‖rieszKernel 2 (x - position z)‖ ^ p
        ∂(volume : Measure Phase)) ≤ C := by
  obtain ⟨C, hC0, hC⟩ := spatialDensity_mul_rieszKernel_pow_bound (f := f) h hp0 hp3
  refine ⟨C, hC0, fun s hs x => ?_⟩
  have hfs_meas : Measurable (f s) := (h.contDiff_two s hs).continuous.measurable
  have hK_meas : Measurable (fun z : Phase => ‖rieszKernel 2 (x - position z)‖ ^ p) := by
    have hsub : Measurable (fun z : Phase => x - position z) :=
      measurable_const.sub measurable_fst
    exact ((pr_rieszKernel_measurable 2).comp hsub).norm.pow_const p
  have hprod_meas : Measurable (fun z : Phase =>
      f s z * ‖rieszKernel 2 (x - position z)‖ ^ p) :=
    hfs_meas.mul hK_meas
  have hinner_int : ∀ᵐ y : Pos ∂(volume : Measure Pos),
      Integrable (fun v : Pos => f s (y, v) * ‖rieszKernel 2 (x - y)‖ ^ p)
        (volume : Measure Pos) := by
    filter_upwards with y
    exact (h.classical.spatialDensity_integrable s hs y).mul_const _
  have houter_fun : (fun y : Pos => ∫ v : Pos,
      ‖f s (y, v) * ‖rieszKernel 2 (x - y)‖ ^ p‖ ∂(volume : Measure Pos)) =
      fun y : Pos => spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p := by
    funext y
    have hnonneg : ∀ v : Pos, 0 ≤ f s (y, v) := fun v => (h.positive s hs (y, v)).le
    have hKnn : 0 ≤ ‖rieszKernel 2 (x - y)‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
    calc (∫ v : Pos, ‖f s (y, v) * ‖rieszKernel 2 (x - y)‖ ^ p‖ ∂(volume : Measure Pos))
        = ∫ v : Pos, f s (y, v) * ‖rieszKernel 2 (x - y)‖ ^ p ∂(volume : Measure Pos) := by
          apply integral_congr_ae
          filter_upwards with v
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnonneg v) hKnn)]
      _ = (∫ v : Pos, f s (y, v) ∂(volume : Measure Pos)) *
            ‖rieszKernel 2 (x - y)‖ ^ p := by
          rw [integral_mul_const]
      _ = spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p := rfl
  have houter_int : Integrable (fun y : Pos => ∫ v : Pos,
      ‖f s (y, v) * ‖rieszKernel 2 (x - y)‖ ^ p‖ ∂(volume : Measure Pos))
      (volume : Measure Pos) := by
    rw [houter_fun]
    exact (hC s hs x).1
  have hprod_int : Integrable (fun z : Phase =>
      f s z * ‖rieszKernel 2 (x - position z)‖ ^ p) (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod]
    exact (integrable_prod_iff hprod_meas.aestronglyMeasurable).mpr ⟨hinner_int, houter_int⟩
  refine ⟨hprod_int, ?_⟩
  have hval : (∫ z : Phase, f s z * ‖rieszKernel 2 (x - position z)‖ ^ p
        ∂(volume : Measure Phase))
      = ∫ y : Pos, spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p
          ∂(volume : Measure Pos) := by
    rw [Measure.volume_eq_prod]
    have hprod_int' : Integrable (fun q : Pos × Pos =>
        f s q * ‖rieszKernel 2 (x - position q)‖ ^ p)
        ((volume : Measure Pos).prod (volume : Measure Pos)) := by
      simpa [Measure.volume_eq_prod] using hprod_int
    rw [integral_prod _ hprod_int']
    congr 1
    funext y
    have hnonneg : ∀ v : Pos, 0 ≤ f s (y, v) := fun v => (h.positive s hs (y, v)).le
    have hKnn : 0 ≤ ‖rieszKernel 2 (x - y)‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
    calc (∫ v : Pos, f s (y, v) * ‖rieszKernel 2 (x - y)‖ ^ p
            ∂(volume : Measure Pos))
        = (∫ v : Pos, f s (y, v) ∂(volume : Measure Pos)) *
            ‖rieszKernel 2 (x - y)‖ ^ p := by rw [integral_mul_const]
      _ = spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p := rfl
  rw [hval]
  exact (hC s hs x).2


lemma riesz_force_kernel_pow_integral_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {p : ℝ} (hp1 : 1 ≤ p) (hp3 : 2 * p < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun z : Phase =>
        ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ^ p)
        (vlasovMeasure f s) ∧
      (∫ z : Phase,
        ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ^ p
        ∂(vlasovMeasure f s)) ≤ C := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  obtain ⟨Ck, hCk0, hCk⟩ := phase_rieszKernel_pow_integral_bound h hp0 hp3
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded h
  let Cf : ℝ := (2 : ℝ) ^ (p - 1) * (Ck + CE ^ p)
  have hCf0 : 0 ≤ Cf := by
    apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    exact add_nonneg hCk0 (Real.rpow_nonneg hCE0 p)
  refine ⟨Cf, hCf0, fun s hs x => ?_⟩
  have hfs_meas : Measurable (f s) := (h.contDiff_two s hs).continuous.measurable
  have hK_meas : Measurable (fun z : Phase => ‖rieszKernel 2 (x - position z)‖ ^ p) := by
    have hsub : Measurable (fun z : Phase => x - position z) :=
      measurable_const.sub measurable_fst
    exact ((pr_rieszKernel_measurable 2).comp hsub).norm.pow_const p
  have hEpow_nonneg : 0 ≤ ‖rieszField 2 f s x‖ ^ p :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hforce_meas : Measurable (fun z : Phase =>
      ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ^ p) := by
    have hsub : Measurable (fun z : Phase =>
        rieszKernel 2 (x - position z) - rieszField 2 f s x) :=
      (((pr_rieszKernel_measurable 2).comp (measurable_const.sub measurable_fst)).sub
        measurable_const)
    exact hsub.norm.pow_const p
  -- volume integrability
  have hK_int_vol := (hCk s hs x).1
  have hE_int_vol : Integrable (fun z : Phase => f s z * ‖rieszField 2 f s x‖ ^ p)
      (volume : Measure Phase) :=
    (h.classical.integrable s hs).mul_const _
  have hmajor_vol : Integrable (fun z : Phase =>
      (2 : ℝ) ^ (p - 1) * (f s z * ‖rieszKernel 2 (x - position z)‖ ^ p +
        f s z * ‖rieszField 2 f s x‖ ^ p)) (volume : Measure Phase) := by
    have hsum := hK_int_vol.add hE_int_vol
    exact hsum.const_mul _
  have hforce_vol_int : Integrable (fun z : Phase =>
      f s z * ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ^ p)
      (volume : Measure Phase) := by
    refine Integrable.mono' hmajor_vol ?_ ?_
    · exact (hfs_meas.mul hforce_meas).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.positive s hs z).le
        (Real.rpow_nonneg (norm_nonneg _) _))]
      have hle : ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ≤
          ‖rieszKernel 2 (x - position z)‖ + ‖rieszField 2 f s x‖ := norm_sub_le _ _
      have hpow := Real.rpow_le_rpow (norm_nonneg _) hle hp0.le
      have htwo := two_add_rpow_le (p := p) (x := ‖rieszKernel 2 (x - position z)‖) (y := ‖rieszField 2 f s x‖) hp1 (norm_nonneg _) (norm_nonneg _)
      have hmain := hpow.trans htwo
      have hfsnn : 0 ≤ f s z := (h.positive s hs z).le
      calc f s z * ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ^ p
          ≤ f s z * ((2 : ℝ) ^ (p - 1) *
              (‖rieszKernel 2 (x - position z)‖ ^ p + ‖rieszField 2 f s x‖ ^ p)) :=
            mul_le_mul_of_nonneg_left hmain hfsnn
        _ = (2 : ℝ) ^ (p - 1) * (f s z * ‖rieszKernel 2 (x - position z)‖ ^ p +
              f s z * ‖rieszField 2 f s x‖ ^ p) := by ring
  have hforce_int : Integrable (fun z : Phase =>
      ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ^ p)
      (vlasovMeasure f s) := by
    rw [pl_vlasov_integrable h hs]
    have hfun : (fun z : Phase => f s z •
        ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ^ p) =
        fun z : Phase => f s z *
          ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ^ p := by
      funext z; rw [smul_eq_mul]
    rwa [hfun]
  refine ⟨hforce_int, ?_⟩
  rw [pl_vlasov_integral h hs]
  have hfun : (fun z : Phase => f s z •
      ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ^ p) =
      fun z : Phase => f s z *
        ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ^ p := by
    funext z; rw [smul_eq_mul]
  rw [hfun]
  have hpoint : ∀ z : Phase,
      f s z * ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ^ p ≤
      (2 : ℝ) ^ (p - 1) * (f s z * ‖rieszKernel 2 (x - position z)‖ ^ p +
        f s z * ‖rieszField 2 f s x‖ ^ p) := by
    intro z
    have hle : ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ≤
        ‖rieszKernel 2 (x - position z)‖ + ‖rieszField 2 f s x‖ := norm_sub_le _ _
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hle hp0.le
    have htwo := two_add_rpow_le (p := p) (x := ‖rieszKernel 2 (x - position z)‖) (y := ‖rieszField 2 f s x‖) hp1 (norm_nonneg _) (norm_nonneg _)
    have hmain := hpow.trans htwo
    have hfsnn : 0 ≤ f s z := (h.positive s hs z).le
    calc f s z * ‖rieszKernel 2 (x - position z) - rieszField 2 f s x‖ ^ p
        ≤ f s z * ((2 : ℝ) ^ (p - 1) *
            (‖rieszKernel 2 (x - position z)‖ ^ p + ‖rieszField 2 f s x‖ ^ p)) :=
          mul_le_mul_of_nonneg_left hmain hfsnn
      _ = (2 : ℝ) ^ (p - 1) * (f s z * ‖rieszKernel 2 (x - position z)‖ ^ p +
            f s z * ‖rieszField 2 f s x‖ ^ p) := by ring
  have hmono := integral_mono hforce_vol_int hmajor_vol (fun z => hpoint z)
  have hmajor_eval : (∫ z : Phase,
      (2 : ℝ) ^ (p - 1) * (f s z * ‖rieszKernel 2 (x - position z)‖ ^ p +
        f s z * ‖rieszField 2 f s x‖ ^ p) ∂(volume : Measure Phase))
      ≤ Cf := by
    rw [integral_const_mul, integral_add hK_int_vol hE_int_vol]
    have hEval : (∫ z : Phase, f s z * ‖rieszField 2 f s x‖ ^ p
        ∂(volume : Measure Phase)) = ‖rieszField 2 f s x‖ ^ p := by
      rw [integral_mul_const]
      have hmass : (∫ z : Phase, f s z ∂(volume : Measure Phase)) = 1 :=
        pathLoss_integral_one_proof h hs
      rw [hmass, one_mul]
    rw [hEval]
    have hCk' : (∫ z : Phase, f s z * ‖rieszKernel 2 (x - position z)‖ ^ p
        ∂(volume : Measure Phase)) ≤ Ck := (hCk s hs x).2
    have hCE' : ‖rieszField 2 f s x‖ ^ p ≤ CE ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (hCE s hs x) hp0.le
    have hsum_le : (∫ z : Phase, f s z * ‖rieszKernel 2 (x - position z)‖ ^ p
          ∂(volume : Measure Phase)) + ‖rieszField 2 f s x‖ ^ p ≤ Ck + CE ^ p :=
      add_le_add hCk' hCE'
    calc (2 : ℝ) ^ (p - 1) * ((∫ z : Phase,
            f s z * ‖rieszKernel 2 (x - position z)‖ ^ p ∂(volume : Measure Phase)) +
            ‖rieszField 2 f s x‖ ^ p)
        ≤ (2 : ℝ) ^ (p - 1) * (Ck + CE ^ p) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (by norm_num) _)
      _ = Cf := rfl
  exact hmono.trans hmajor_eval

end RieszChaos.ProofsB
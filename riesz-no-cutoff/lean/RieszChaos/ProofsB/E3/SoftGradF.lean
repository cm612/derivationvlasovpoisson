module

public import RieszChaos.ProofsB.E3.SoftGradE
public import RieszChaos.ProofsB.SoftCrossBound
public import RieszChaos.ProofsB.SoftShortInterval
public import RieszChaos.ProofsB.M2L2Minkowski
public import RieszChaos.ProofsB.ECM1Pbound
public import RieszChaos.ProofsB.ECM1GradAll
public import RieszChaos.ProofsB.ShellTime
public import RieszChaos.Proofs.BeKernel
public import RieszChaos.Proofs.BeApplyKer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.SoftGrad

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
/-- Column `L²` bound of the full regularised pulled-back kernel. -/
lemma colL2_regPulled_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (hd : 0 < d) (hd1 : d < 1)
      (r : ℝ) (hr : r ∈ softTimeInterval T0) (z : Phase),
        Real.sqrt (∫ w : Phase,
            (regularisedPulledBackKernel 2 χ d f Φ r w z) ^ 2 ∂(vlasovMeasure f 0)) ≤
          C / Real.sqrt d := by
  obtain ⟨Craw, hCraw0, hCraw⟩ := colL2_regRaw_le (f := f) (Φ := Φ) hbase hframe hT0 hχ
  obtain ⟨B, hB0, hBscore⟩ := hbase.score_boundedLipschitz.bounded
  obtain ⟨CE, hCE0, hCE⟩ := ecm1_regField_bound (T0 := T0) (f := f) hbase hT0 hχ
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  refine ⟨Real.sqrt 2 * (Craw + B * CE), by positivity, ?_⟩
  intro d hd hd1 r hr z
  set μ0 := vlasovMeasure f 0 with hμ0def
  let raw : Phase → ℝ := fun w => regRawPulledBackKernel χ d f Φ r w z
  let cen : Phase → ℝ := fun w => regCentringPulledBackKernel χ d f Φ r w z
  let full : Phase → ℝ := fun w => regularisedPulledBackKernel 2 χ d f Φ r w z
  have hdecomp : full = fun w => raw w + cen w := by
    funext w
    exact regularisedPulledBackKernel_eq_regRaw_add_regCentring (χ := χ) (f := f) (Φ := Φ) d r w z
  have hscore : ∀ z : Phase, ‖velocityScore f r (Φ r 0 z)‖ ≤ B :=
    fun z => hBscore r hr (Φ r 0 z)
  have hraw_abs : ∀ w, |raw w| ≤ B / d ^ 2 := by
    intro w
    have hinner := abs_real_inner_le_norm (velocityScore f r (Φ r 0 w))
      (regularisedKernel 2 χ d (position (Φ r 0 w) - position (Φ r 0 z)))
    have h1 : |raw w| ≤ B * ‖regularisedKernel 2 χ d
        (position (Φ r 0 w) - position (Φ r 0 z))‖ := by
      have hraw_eq : raw w = ⟪velocityScore f r (Φ r 0 w),
          regularisedKernel 2 χ d (position (Φ r 0 w) - position (Φ r 0 z))⟫_ℝ := rfl
      rw [hraw_eq]
      exact hinner.trans (mul_le_mul (hBscore r hr (Φ r 0 w)) le_rfl (norm_nonneg _) hB0)
    have hK := pr_regKernel_bound (α := 2) ⟨by norm_num, by norm_num⟩ hχ hd
      (position (Φ r 0 w) - position (Φ r 0 z))
    have hK2 : ‖regularisedKernel 2 χ d
        (position (Φ r 0 w) - position (Φ r 0 z))‖ ≤ (d ^ 2)⁻¹ := by
      simpa [Real.rpow_neg hd.le, Real.rpow_natCast] using hK
    calc |raw w| ≤ B * (d ^ 2)⁻¹ := h1.trans (mul_le_mul_of_nonneg_left hK2 hB0)
      _ = B / d ^ 2 := by rw [div_eq_mul_inv]
  have hcen_abs : ∀ w, |cen w| ≤ B * CE := by
    intro w
    exact abs_regCentring_le hB0 hCE0 hscore (fun x => hCE d r hr x) w z
  have hrawf_meas : Measurable raw := by
    have hm := regRaw_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hd hr
    have hwmap : Measurable (fun w : Phase => (w, z)) := measurable_id.prodMk measurable_const
    have hcomp := hm.comp hwmap
    have hfun : raw = fun w => Function.uncurry (regRawPulledBackKernel χ d f Φ r) (w, z) := by
      funext w; rfl
    rw [hfun]; exact hcomp
  have hcenf_meas : Measurable cen := by
    have hm := regCentring_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hd hr
    have hwmap : Measurable (fun w : Phase => (w, z)) := measurable_id.prodMk measurable_const
    have hcomp := hm.comp hwmap
    have hfun : cen = fun w => Function.uncurry (regCentringPulledBackKernel χ d f Φ r) (w, z) := by
      funext w; rfl
    rw [hfun]; exact hcomp
  have hraw_meas : AEStronglyMeasurable (fun w => raw w ^ 2) μ0 :=
    (hrawf_meas.pow_const 2).aestronglyMeasurable
  have hcen_meas : AEStronglyMeasurable (fun w => cen w ^ 2) μ0 :=
    (hcenf_meas.pow_const 2).aestronglyMeasurable
  have hfull_meas : AEStronglyMeasurable (fun w => full w ^ 2) μ0 := by
    rw [hdecomp]
    exact ((hrawf_meas.add hcenf_meas).pow_const 2).aestronglyMeasurable
  have hraw_sq_int : Integrable (fun w => raw w ^ 2) μ0 := by
    refine Integrable.of_bound hraw_meas ((B / d ^ 2) ^ 2) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hraw_abs w) 2
  have hcen_sq_int : Integrable (fun w => cen w ^ 2) μ0 := by
    refine Integrable.of_bound hcen_meas ((B * CE) ^ 2) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcen_abs w) 2
  have hbound_sum : ∀ w, (raw w + cen w) ^ 2 ≤ 2 * raw w ^ 2 + 2 * cen w ^ 2 := by
    intro w; nlinarith [sq_nonneg (raw w - cen w)]
  have hfull_int : Integrable (fun w => full w ^ 2) μ0 := by
    have hmaj_int : Integrable (fun w => 2 * raw w ^ 2 + 2 * cen w ^ 2) μ0 :=
      (hraw_sq_int.const_mul 2).add (hcen_sq_int.const_mul 2)
    refine hmaj_int.mono' hfull_meas ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hdecomp]
    exact hbound_sum w
  have hfull_le : ∫ w : Phase, full w ^ 2 ∂μ0 ≤
      2 * ∫ w : Phase, raw w ^ 2 ∂μ0 + 2 * ∫ w : Phase, cen w ^ 2 ∂μ0 := by
    have hmaj_int : Integrable (fun w => 2 * raw w ^ 2 + 2 * cen w ^ 2) μ0 :=
      (hraw_sq_int.const_mul 2).add (hcen_sq_int.const_mul 2)
    have hmono : ∫ w : Phase, full w ^ 2 ∂μ0 ≤
        ∫ w : Phase, (2 * raw w ^ 2 + 2 * cen w ^ 2) ∂μ0 := by
      refine integral_mono_ae hfull_int hmaj_int (Filter.Eventually.of_forall fun w => ?_)
      rw [hdecomp]; exact hbound_sum w
    rw [integral_add (hraw_sq_int.const_mul 2) (hcen_sq_int.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hraw_sqrt := hCraw d hd hd1 r hr z
  have hraw_sq_le : ∫ w : Phase, raw w ^ 2 ∂μ0 ≤ (Craw / Real.sqrt d) ^ 2 := by
    have hnn : 0 ≤ ∫ w : Phase, raw w ^ 2 ∂μ0 := integral_nonneg fun w => sq_nonneg _
    have hsqeq : (Real.sqrt (∫ w : Phase, raw w ^ 2 ∂μ0)) ^ 2 =
        ∫ w : Phase, raw w ^ 2 ∂μ0 := Real.sq_sqrt hnn
    rw [← hsqeq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hraw_sqrt 2
  have hcen_sq_le : ∫ w : Phase, cen w ^ 2 ∂μ0 ≤ (B * CE) ^ 2 := by
    have hconst_int : Integrable (fun _ : Phase => (B * CE) ^ 2) μ0 := integrable_const _
    have hmono : ∫ w : Phase, cen w ^ 2 ∂μ0 ≤ ∫ _ : Phase, (B * CE) ^ 2 ∂μ0 := by
      refine integral_mono_ae hcen_sq_int hconst_int (Filter.Eventually.of_forall fun w => ?_)
      have hsq : cen w ^ 2 ≤ (B * CE) ^ 2 := by
        rw [← sq_abs (cen w)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcen_abs w) 2
      simpa using hsq
    simpa [μ0] using hmono
  have hnorm_sq_le : ∫ w : Phase, full w ^ 2 ∂μ0 ≤
      (2 * (Craw / Real.sqrt d) ^ 2 + 2 * (B * CE) ^ 2) := by
    refine hfull_le.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hraw_sq_le (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_left hcen_sq_le (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hnorm_sq_le' : ∫ w : Phase, full w ^ 2 ∂μ0 ≤
      (Real.sqrt 2 * (Craw + B * CE) / Real.sqrt d) ^ 2 := by
    have hdpos : 0 < d := hd
    have hsdpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
    have h1 : 2 * (Craw / Real.sqrt d) ^ 2 = 2 * Craw ^ 2 / d := by
      field_simp [hsdpos.ne']
      rw [Real.sq_sqrt hd.le]
    rw [h1] at hnorm_sq_le
    have h2 : 2 * (B * CE) ^ 2 ≤ 2 * (B * CE) ^ 2 / d := by
      have hd_le1 : d ≤ 1 := le_of_lt hd1
      have h1d : 1 ≤ 1 / d := by rw [le_div_iff₀ hdpos]; linarith
      have hnonneg : 0 ≤ 2 * (B * CE) ^ 2 := by positivity
      calc 2 * (B * CE) ^ 2 = 2 * (B * CE) ^ 2 * 1 := (mul_one _).symm
        _ ≤ 2 * (B * CE) ^ 2 * (1 / d) := mul_le_mul_of_nonneg_left h1d hnonneg
        _ = 2 * (B * CE) ^ 2 / d := by ring
    have hsum : 2 * Craw ^ 2 / d + 2 * (B * CE) ^ 2 / d =
        2 * (Craw ^ 2 + (B * CE) ^ 2) / d := by ring
    have htarget : (Real.sqrt 2 * (Craw + B * CE) / Real.sqrt d) ^ 2 =
        (Real.sqrt 2 * (Craw + B * CE)) ^ 2 / d := by
      rw [div_pow, Real.sq_sqrt hd.le]
    rw [htarget]
    have hsq2 : (Real.sqrt 2 * (Craw + B * CE)) ^ 2 = 2 * (Craw + B * CE) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [hsq2]
    have hcomb : Craw ^ 2 + (B * CE) ^ 2 ≤ (Craw + B * CE) ^ 2 := by
      have hCnonneg : 0 ≤ Craw := hCraw0
      have hBCnonneg : 0 ≤ B * CE := mul_nonneg hB0 hCE0
      nlinarith [mul_nonneg hCnonneg hBCnonneg]
    have hle_num : 2 * (Craw ^ 2 + (B * CE) ^ 2) ≤ 2 * (Craw + B * CE) ^ 2 := by linarith
    have step1 : 2 * Craw ^ 2 / d + 2 * (B * CE) ^ 2 ≤
        2 * Craw ^ 2 / d + 2 * (B * CE) ^ 2 / d := by linarith [h2]
    have step2 : 2 * Craw ^ 2 / d + 2 * (B * CE) ^ 2 / d ≤
        2 * (Craw + B * CE) ^ 2 / d := by
      rw [hsum]
      refine div_le_div_of_nonneg_right ?_ hd.le
      linarith
    calc ∫ w : Phase, full w ^ 2 ∂μ0
        ≤ 2 * Craw ^ 2 / d + 2 * (B * CE) ^ 2 := hnorm_sq_le
      _ ≤ 2 * Craw ^ 2 / d + 2 * (B * CE) ^ 2 / d := step1
      _ ≤ 2 * (Craw + B * CE) ^ 2 / d := step2
  refine (Real.sqrt_le_sqrt hnorm_sq_le').trans ?_
  have hRHS0 : 0 ≤ Real.sqrt 2 * (Craw + B * CE) / Real.sqrt d := by positivity
  rw [Real.sqrt_sq hRHS0]

/-- Joint measurability over an interval for a continuous function on
`[0,T0] × X`. -/
lemma aeStronglyMeasurable_interval_prod_gen {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [SFinite ν] {g : ℝ × X → ℝ} {a b : ℝ}
    {T0 : ℝ}
    (hg : ContinuousOn g (softTimeInterval T0 ×ˢ (Set.univ : Set X)))
    (ha : 0 ≤ a) (hb : b ≤ T0) (hab : a ≤ b) :
    AEStronglyMeasurable g ((volume.restrict (Set.uIoc a b)).prod ν) := by
  let S3 : Set (ℝ × X) := softTimeInterval T0 ×ˢ (Set.univ : Set X)
  have hS3meas : MeasurableSet S3 := measurableSet_Icc.prod MeasurableSet.univ
  have hAE : AEStronglyMeasurable g ((volume.prod ν).restrict S3) :=
    hg.aestronglyMeasurable hS3meas
  have htarget : (volume.restrict (Set.uIoc a b)).prod ν =
      (volume.prod ν).restrict ((Set.uIoc a b) ×ˢ (Set.univ : Set X)) := by
    simpa only using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := ν) (Set.uIoc a b))
  have hsub : ((Set.uIoc a b) ×ˢ (Set.univ : Set X)) ⊆ S3 := by
    intro q hq
    rw [Set.uIoc_of_le hab, Set.mem_prod] at hq
    exact ⟨⟨le_trans ha (le_of_lt hq.1.1), le_trans hq.1.2 hb⟩, mem_univ _⟩
  rw [htarget]
  exact hAE.mono_measure (Measure.restrict_mono_set _ hsub)

lemma regPulled_pointwise_bound_const
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      |regularisedPulledBackKernel 2 χ R f Φ t z z'| ≤ C := by
  obtain ⟨C1, hC10, hC1⟩ := M6.m4_Kx_bound (T0 := T0) (f := f)
    hbase hframe hT0 (χ := χ) hχ
  refine ⟨C1 / R ^ 2, by positivity, fun t ht z z' => ?_⟩
  exact hC1 R hR0 (le_of_lt hR1) t ht z z'

/-- Cross-time integral bound for the symmetrised regularised generator
kernel `b_v = K_v + K_v^T` at a fixed first phase point. -/
lemma regPulled_b_product_int_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hBscore : ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore f t z‖ ≤ B)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    (Cb Cc Cr : ℝ) (hCb0 : 0 ≤ Cb) (hCc0 : 0 ≤ Cc) (hCr0 : 0 ≤ Cr)
    (hCb : ∀ r ∈ softTimeInterval T0, ∀ a : ℝ, 0 < a → ∀ z : Phase,
      (vlasovMeasure f 0) {z' : Phase | relDistance Φ r (z, z') ≤ a} ≤
        ENNReal.ofReal (Cb * a ^ 3))
    (hCc : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → ∀ z : Phase,
        (vlasovMeasure f 0) {z' : Phase |
            relDistance Φ r (z, z') ≤ a ∧ relDistance Φ r' (z, z') ≤ b} ≤
          ENNReal.ofReal (Cc * min (a ^ 3) (b ^ 3)))
    (hCr : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ z : Phase,
        (vlasovMeasure f 0) {z' : Phase |
            relDistance Φ r (z, z') ≤ a ∧ relDistance Φ r' (z, z') ≤ b} ≤
          ENNReal.ofReal (Cr * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)))
    {Cfull : ℝ} (hCfull0 : 0 ≤ Cfull)
    (hCross : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      r ≠ r' → L * |r - r'| ^ 2 ≤ 1 →
      ∀ (b1 b2 : Bool) (z : Phase),
        ∫ z' : Phase,
            |(if b1 then regularisedPulledBackKernel 2 χ R f Φ r z' z
              else regularisedPulledBackKernel 2 χ R f Φ r z z') *
             (if b2 then regularisedPulledBackKernel 2 χ R f Φ r' z' z
              else regularisedPulledBackKernel 2 χ R f Φ r' z z')|
          ∂(vlasovMeasure f 0) ≤
          Cfull / (R + |r - r'|)) :
    ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0, r ≠ r' →
      L * |r - r'| ^ 2 ≤ 1 → ∀ z : Phase,
        ∫ z' : Phase,
            |(regularisedPulledBackKernel 2 χ R f Φ r z z' +
                regularisedPulledBackKernel 2 χ R f Φ r z' z) *
              (regularisedPulledBackKernel 2 χ R f Φ r' z z' +
                regularisedPulledBackKernel 2 χ R f Φ r' z' z)|
          ∂(vlasovMeasure f 0) ≤
          4 * Cfull / (R + |r - r'|) := by
  classical
  set μ0 := vlasovMeasure f 0 with hμ0def
  haveI hprob0 : IsProbabilityMeasure μ0 :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  obtain ⟨Cker, hCker0, hCker⟩ := regPulled_pointwise_bound_const
    (T0 := T0) (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hR1
  intro r hr r' hr' hne hshort z
  let K1 : Phase → ℝ := fun z' => regularisedPulledBackKernel 2 χ R f Φ r z z'
  let K2 : Phase → ℝ := fun z' => regularisedPulledBackKernel 2 χ R f Φ r z' z
  let K1' : Phase → ℝ := fun z' => regularisedPulledBackKernel 2 χ R f Φ r' z z'
  let K2' : Phase → ℝ := fun z' => regularisedPulledBackKernel 2 χ R f Φ r' z' z
  -- measurability
  have hmeas_ff : ∀ (t : ℝ) (ht : t ∈ softTimeInterval T0),
      Measurable (fun z' : Phase => regularisedPulledBackKernel 2 χ R f Φ t z z') := by
    intro t ht
    have hm := regPulled_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 ht
    have hzmap : Measurable (fun z' : Phase => (z, z')) := measurable_const.prodMk measurable_id
    have hcomp := hm.comp hzmap
    have hfun : (fun z' : Phase => regularisedPulledBackKernel 2 χ R f Φ t z z') =
        fun z' => Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ t) (z, z') := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hmeas_bf : ∀ (t : ℝ) (ht : t ∈ softTimeInterval T0),
      Measurable (fun z' : Phase => regularisedPulledBackKernel 2 χ R f Φ t z' z) := by
    intro t ht
    have hm := regPulled_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 ht
    have hzmap : Measurable (fun z' : Phase => (z', z)) := measurable_id.prodMk measurable_const
    have hcomp := hm.comp hzmap
    have hfun : (fun z' : Phase => regularisedPulledBackKernel 2 χ R f Φ t z' z) =
        fun z' => Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ t) (z', z) := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hK1_meas : Measurable K1 := hmeas_ff r hr
  have hK2_meas : Measurable K2 := hmeas_bf r hr
  have hK1'_meas : Measurable K1' := hmeas_ff r' hr'
  have hK2'_meas : Measurable K2' := hmeas_bf r' hr'
  have hK1_bd : ∀ z', |K1 z'| ≤ Cker := fun z' => hCker r hr z z'
  have hK2_bd : ∀ z', |K2 z'| ≤ Cker := fun z' => hCker r hr z' z
  have hK1'_bd : ∀ z', |K1' z'| ≤ Cker := fun z' => hCker r' hr' z z'
  have hK2'_bd : ∀ z', |K2' z'| ≤ Cker := fun z' => hCker r' hr' z' z
  -- integrability of the four products
  have int_bdd : ∀ (C : ℝ) {g : Phase → ℝ} (hm : Measurable g) (hC0 : 0 ≤ C)
      (hb : ∀ z', |g z'| ≤ C), Integrable g μ0 := by
    intro C g hm hC0 hb
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z' => by rw [Real.norm_eq_abs]; exact hb z')
  have hint_prod : ∀ (A B : Phase → ℝ), Measurable A → Measurable B →
      (∀ z', |A z'| ≤ Cker) → (∀ z', |B z'| ≤ Cker) →
      Integrable (fun z' : Phase => |A z' * B z'|) μ0 := by
    intro A B hA hB hAb hBb
    refine int_bdd (Cker * Cker) (hA.mul hB).abs (mul_nonneg hCker0 hCker0) fun z' => ?_
    rw [abs_abs, abs_mul]
    exact mul_le_mul (hAb z') (hBb z') (abs_nonneg _) hCker0
  have hint11 := hint_prod K1 K1' hK1_meas hK1'_meas hK1_bd hK1'_bd
  have hint12 := hint_prod K1 K2' hK1_meas hK2'_meas hK1_bd hK2'_bd
  have hint21 := hint_prod K2 K1' hK2_meas hK1'_meas hK2_bd hK1'_bd
  have hint22 := hint_prod K2 K2' hK2_meas hK2'_meas hK2_bd hK2'_bd
  -- integrability of the full product
  have hfull_meas : Measurable (fun z' : Phase =>
      (K1 z' + K2 z') * (K1' z' + K2' z')) :=
    (hK1_meas.add hK2_meas).mul (hK1'_meas.add hK2'_meas)
  have hfull_bd : ∀ z', |(K1 z' + K2 z') * (K1' z' + K2' z')| ≤
      (Cker + Cker) * (Cker + Cker) := by
    intro z'
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · calc |K1 z' + K2 z'| ≤ |K1 z'| + |K2 z'| := abs_add_le _ _
        _ ≤ Cker + Cker := add_le_add (hK1_bd z') (hK2_bd z')
    · calc |K1' z' + K2' z'| ≤ |K1' z'| + |K2' z'| := abs_add_le _ _
        _ ≤ Cker + Cker := add_le_add (hK1'_bd z') (hK2'_bd z')
  have hint_full : Integrable (fun z' : Phase =>
      |(K1 z' + K2 z') * (K1' z' + K2' z')|) μ0 := by
    refine int_bdd ((Cker + Cker) * (Cker + Cker)) hfull_meas.abs (by positivity) fun z' => ?_
    rw [abs_abs]; exact hfull_bd z'
  -- pointwise fourth expansion
  have hpt : ∀ z',
      |(K1 z' + K2 z') * (K1' z' + K2' z')| ≤
        |K1 z' * K1' z'| + |K1 z' * K2' z'| +
          |K2 z' * K1' z'| + |K2 z' * K2' z'| := by
    intro z'
    rw [show (K1 z' + K2 z') * (K1' z' + K2' z') =
      K1 z' * K1' z' + K1 z' * K2' z' + K2 z' * K1' z' + K2 z' * K2' z' by ring]
    calc |K1 z' * K1' z' + K1 z' * K2' z' + K2 z' * K1' z' + K2 z' * K2' z'|
        = |(K1 z' * K1' z' + K1 z' * K2' z') +
            (K2 z' * K1' z' + K2 z' * K2' z')| := by ring_nf
      _ ≤ |K1 z' * K1' z' + K1 z' * K2' z'| +
            |K2 z' * K1' z' + K2 z' * K2' z'| := abs_add_le _ _
      _ ≤ (|K1 z' * K1' z'| + |K1 z' * K2' z'|) +
            (|K2 z' * K1' z'| + |K2 z' * K2' z'|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = |K1 z' * K1' z'| + |K1 z' * K2' z'| +
            |K2 z' * K1' z'| + |K2 z' * K2' z'| := by ring
  -- apply the four orientation bounds
  have hbound11 := hCross r hr r' hr' hne hshort false false z
  have hbound12 := hCross r hr r' hr' hne hshort false true z
  have hbound21 := hCross r hr r' hr' hne hshort true false z
  have hbound22 := hCross r hr r' hr' hne hshort true true z
  have hsum_int : Integrable (fun z' : Phase =>
      |K1 z' * K1' z'| + |K1 z' * K2' z'| +
        |K2 z' * K1' z'| + |K2 z' * K2' z'|) (vlasovMeasure f 0) :=
    ((hint11.add hint12).add hint21).add hint22
  have hmono : ∫ z' : Phase,
        |(K1 z' + K2 z') * (K1' z' + K2' z')| ∂(vlasovMeasure f 0) ≤
      ∫ z' : Phase, (|K1 z' * K1' z'| + |K1 z' * K2' z'| +
        |K2 z' * K1' z'| + |K2 z' * K2' z'|) ∂(vlasovMeasure f 0) :=
    integral_mono_ae hint_full hsum_int (Filter.Eventually.of_forall hpt)
  have hsum_eval : ∫ z' : Phase, (|K1 z' * K1' z'| + |K1 z' * K2' z'| +
        |K2 z' * K1' z'| + |K2 z' * K2' z'|) ∂(vlasovMeasure f 0) =
      (∫ z' : Phase, |K1 z' * K1' z'| ∂(vlasovMeasure f 0)) +
        (∫ z' : Phase, |K1 z' * K2' z'| ∂(vlasovMeasure f 0)) +
        (∫ z' : Phase, |K2 z' * K1' z'| ∂(vlasovMeasure f 0)) +
        (∫ z' : Phase, |K2 z' * K2' z'| ∂(vlasovMeasure f 0)) := by
    have h12 : ∫ z' : Phase, (|K1 z' * K1' z'| + |K1 z' * K2' z'| +
          |K2 z' * K1' z'| + |K2 z' * K2' z'|) ∂(vlasovMeasure f 0) =
        ∫ z' : Phase, ((|K1 z' * K1' z'| + |K1 z' * K2' z'|) +
          (|K2 z' * K1' z'| + |K2 z' * K2' z'|)) ∂(vlasovMeasure f 0) := by
      apply integral_congr_ae; filter_upwards with z'; ring
    rw [h12]
    have e12 : ∫ z' : Phase, ((|K1 z' * K1' z'| + |K1 z' * K2' z'|) +
          (|K2 z' * K1' z'| + |K2 z' * K2' z'|)) ∂(vlasovMeasure f 0) =
        ∫ z' : Phase, (|K1 z' * K1' z'| + |K1 z' * K2' z'|) ∂(vlasovMeasure f 0) +
          ∫ z' : Phase, (|K2 z' * K1' z'| + |K2 z' * K2' z'|) ∂(vlasovMeasure f 0) :=
      integral_add (hint11.add hint12) (hint21.add hint22)
    rw [e12]
    have e1 : ∫ z' : Phase, (|K1 z' * K1' z'| + |K1 z' * K2' z'|) ∂(vlasovMeasure f 0) =
        ∫ z' : Phase, |K1 z' * K1' z'| ∂(vlasovMeasure f 0) +
          ∫ z' : Phase, |K1 z' * K2' z'| ∂(vlasovMeasure f 0) :=
      integral_add hint11 hint12
    have e2 : ∫ z' : Phase, (|K2 z' * K1' z'| + |K2 z' * K2' z'|) ∂(vlasovMeasure f 0) =
        ∫ z' : Phase, |K2 z' * K1' z'| ∂(vlasovMeasure f 0) +
          ∫ z' : Phase, |K2 z' * K2' z'| ∂(vlasovMeasure f 0) :=
      integral_add hint21 hint22
    rw [e1, e2]
    ring
  -- identify the four bounds with the `hCross` expressions
  have h11_eq : ∫ z' : Phase, |K1 z' * K1' z'| ∂(vlasovMeasure f 0) =
      ∫ z' : Phase,
        |(if (false : Bool) then regularisedPulledBackKernel 2 χ R f Φ r z' z
          else regularisedPulledBackKernel 2 χ R f Φ r z z') *
         (if (false : Bool) then regularisedPulledBackKernel 2 χ R f Φ r' z' z
          else regularisedPulledBackKernel 2 χ R f Φ r' z z')|
        ∂(vlasovMeasure f 0) := by
    apply integral_congr_ae; filter_upwards with z'; rfl
  have h12_eq : ∫ z' : Phase, |K1 z' * K2' z'| ∂(vlasovMeasure f 0) =
      ∫ z' : Phase,
        |(if (false : Bool) then regularisedPulledBackKernel 2 χ R f Φ r z' z
          else regularisedPulledBackKernel 2 χ R f Φ r z z') *
         (if (true : Bool) then regularisedPulledBackKernel 2 χ R f Φ r' z' z
          else regularisedPulledBackKernel 2 χ R f Φ r' z z')|
        ∂(vlasovMeasure f 0) := by
    apply integral_congr_ae; filter_upwards with z'; rfl
  have h21_eq : ∫ z' : Phase, |K2 z' * K1' z'| ∂(vlasovMeasure f 0) =
      ∫ z' : Phase,
        |(if (true : Bool) then regularisedPulledBackKernel 2 χ R f Φ r z' z
          else regularisedPulledBackKernel 2 χ R f Φ r z z') *
         (if (false : Bool) then regularisedPulledBackKernel 2 χ R f Φ r' z' z
          else regularisedPulledBackKernel 2 χ R f Φ r' z z')|
        ∂(vlasovMeasure f 0) := by
    apply integral_congr_ae; filter_upwards with z'; rfl
  have h22_eq : ∫ z' : Phase, |K2 z' * K2' z'| ∂(vlasovMeasure f 0) =
      ∫ z' : Phase,
        |(if (true : Bool) then regularisedPulledBackKernel 2 χ R f Φ r z' z
          else regularisedPulledBackKernel 2 χ R f Φ r z z') *
         (if (true : Bool) then regularisedPulledBackKernel 2 χ R f Φ r' z' z
          else regularisedPulledBackKernel 2 χ R f Φ r' z z')|
        ∂(vlasovMeasure f 0) := by
    apply integral_congr_ae; filter_upwards with z'; rfl
  refine hmono.trans ?_
  rw [hsum_eval, h11_eq, h12_eq, h21_eq, h22_eq]
  have hsum_le : (∫ z' : Phase, |K1 z' * K1' z'| ∂(vlasovMeasure f 0)) +
        (∫ z' : Phase, |K1 z' * K2' z'| ∂(vlasovMeasure f 0)) +
        (∫ z' : Phase, |K2 z' * K1' z'| ∂(vlasovMeasure f 0)) +
        (∫ z' : Phase, |K2 z' * K2' z'| ∂(vlasovMeasure f 0)) ≤
      4 * (Cfull / (R + |r - r'|)) := by
    have hsum4 := add_le_add (add_le_add (add_le_add hbound11 hbound12) hbound21) hbound22
    have hrhs : ((Cfull / (R + |r - r'|) + Cfull / (R + |r - r'|)) +
          Cfull / (R + |r - r'|)) + Cfull / (R + |r - r'|) =
        4 * (Cfull / (R + |r - r'|)) := by ring
    simpa [hrhs] using hsum4
  have hfinal : 4 * (Cfull / (R + |r - r'|)) = 4 * Cfull / (R + |r - r'|) := by ring
  simpa [hfinal] using hsum_le

/-- Short-interval row `L²` bound for the time integral of the symmetrised
regularised generator `b_v = K_v + K_v^T`, at a fixed first phase point. -/
lemma rowL2_b_source_short_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (hd : 0 < d) (hd1 : d < 1)
      (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T0),
      L * (b - a) ^ 2 ≤ 1 → ∀ z : Phase,
        rowL2 (vlasovMeasure f 0)
          (fun z z' => ∫ v in a..b,
            (regularisedPulledBackKernel 2 χ d f Φ v z z' +
              regularisedPulledBackKernel 2 χ d f Φ v z' z)) z ≤
          C * Real.sqrt ((b - a) * (1 + Real.log ((d + (b - a)) / d))) := by
  classical
  set μ0 := vlasovMeasure f 0 with hμ0def
  haveI hprob0 : IsProbabilityMeasure μ0 :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  obtain ⟨B, hB0, hBscore⟩ := hbase.score_boundedLipschitz.bounded
  obtain ⟨Cb, Cc, Cr, hCb0, hCc0, hCr0, hCb, hCc, hCr⟩ :=
    fixed_z_visit_bounds (T0 := T0) (f := f) (Φ := Φ) hbase hframe L hL0 hTaylor
  obtain ⟨Cfull, hCfull0, hCross⟩ :=
    regPulled_cross_fixed_z_le (T0 := T0) (f := f) (Φ := Φ)
      hbase hframe hT0 hχ B hB0 hBscore L hL0 hTaylor
      Cb Cc Cr hCb0 hCc0 hCr0 hCb hCc hCr
  refine ⟨Real.sqrt (8 * Cfull), Real.sqrt_nonneg _, ?_⟩
  intro d hd hd1
  have hBP := regPulled_b_product_int_le (T0 := T0) (f := f) (Φ := Φ)
    hbase hframe hT0 hχ hd hd1 B hB0 hBscore L hL0 hTaylor
    Cb Cc Cr hCb0 hCc0 hCr0 hCb hCc hCr (Cfull := Cfull) hCfull0
    (fun r hr r' hr' hne hshort b1 b2 z =>
      hCross d hd hd1 r hr r' hr' hne hshort b1 b2 z)
  obtain ⟨Cker, hCker0, hCker⟩ := regPulled_pointwise_bound_const
    (T0 := T0) (f := f) (Φ := Φ) hbase hframe hT0 hχ hd hd1
  intro a b ha hab hbT hshort z
  set Δ : ℝ := b - a with hΔdef
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr hab
  let g : ℝ → Phase → ℝ := fun v z' =>
    regularisedPulledBackKernel 2 χ d f Φ v z z' +
      regularisedPulledBackKernel 2 χ d f Φ v z' z
  let Kf : ℝ → Phase → Phase → ℝ := fun v _ z' => g v z'
  -- joint continuity and measurability of `g`
  have hcontP := regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ)
    hbase hframe hT0 hχ hd
  let m1 : ℝ × Phase → ℝ × (Phase × Phase) := fun q => (q.1, (z, q.2))
  have hm1 : Continuous m1 := by fun_prop
  have hmap1 : Set.MapsTo m1 (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    intro q hq; exact ⟨hq.1, mem_univ _⟩
  have hcont1 : ContinuousOn (fun q : ℝ × Phase => regularisedPulledBackKernel 2 χ d f Φ q.1 z q.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    have := hcontP.comp hm1.continuousOn hmap1
    simpa [m1, Function.comp_def] using this
  let m2 : ℝ × Phase → ℝ × (Phase × Phase) := fun q => (q.1, (q.2, z))
  have hm2 : Continuous m2 := by fun_prop
  have hmap2 : Set.MapsTo m2 (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    intro q hq; exact ⟨hq.1, mem_univ _⟩
  have hcont2 : ContinuousOn (fun q : ℝ × Phase => regularisedPulledBackKernel 2 χ d f Φ q.1 q.2 z)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    have := hcontP.comp hm2.continuousOn hmap2
    simpa [m2, Function.comp_def] using this
  have hg_cont : ContinuousOn (fun q : ℝ × Phase => g q.1 q.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    change ContinuousOn (fun q : ℝ × Phase =>
      regularisedPulledBackKernel 2 χ d f Φ q.1 z q.2 +
        regularisedPulledBackKernel 2 χ d f Φ q.1 q.2 z)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
    exact hcont1.add hcont2
  have hmeas_g : AEStronglyMeasurable (fun q : ℝ × Phase => g q.1 q.2)
      ((volume.restrict (Set.uIoc a b)).prod μ0) :=
    aeStronglyMeasurable_interval_prod_gen (T0 := T0) hg_cont ha hbT hab
  -- lift this to the product measure on phase pairs, ignoring the first phase variable
  have hqmp : QuasiMeasurePreserving
      (fun q : ℝ × (Phase × Phase) => (q.1, q.2.2))
      ((volume.restrict (Set.uIoc a b)).prod (μ0.prod μ0))
      ((volume.restrict (Set.uIoc a b)).prod μ0) :=
    (QuasiMeasurePreserving.id (volume.restrict (Set.uIoc a b))).prodMap
      (Measure.quasiMeasurePreserving_snd (μ := μ0) (ν := μ0))
  have hmeasK : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => Kf q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod (μ0.prod μ0)) := by
    have h := hmeas_g.comp_quasiMeasurePreserving hqmp
    simpa [Function.comp_def, Kf] using h
  -- time-integrability / bounds
  have hmeas_per_time : ∀ t ∈ Set.uIcc a b, Measurable (fun z' : Phase => g t z') := by
    intro t ht
    have htI : t ∈ softTimeInterval T0 := by
      rw [Set.uIcc_of_le hab] at ht
      exact ⟨le_trans ha ht.1, le_trans ht.2 hbT⟩
    have hm := regPulled_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hd htI
    have hcomp1 : Measurable (fun z' : Phase =>
        regularisedPulledBackKernel 2 χ d f Φ t z z') := by
      have hzmap : Measurable (fun z' : Phase => (z, z')) := measurable_const.prodMk measurable_id
      have hc := hm.comp hzmap
      have hfun : (fun z' : Phase => regularisedPulledBackKernel 2 χ d f Φ t z z') =
          fun z' => Function.uncurry (regularisedPulledBackKernel 2 χ d f Φ t) (z, z') := by
        funext z'; rfl
      rw [hfun]; exact hc
    have hcomp2 : Measurable (fun z' : Phase =>
        regularisedPulledBackKernel 2 χ d f Φ t z' z) := by
      have hzmap : Measurable (fun z' : Phase => (z', z)) := measurable_id.prodMk measurable_const
      have hc := hm.comp hzmap
      have hfun : (fun z' : Phase => regularisedPulledBackKernel 2 χ d f Φ t z' z) =
          fun z' => Function.uncurry (regularisedPulledBackKernel 2 χ d f Φ t) (z', z) := by
        funext z'; rfl
      rw [hfun]; exact hc
    have hsum : Measurable (fun z' : Phase =>
        regularisedPulledBackKernel 2 χ d f Φ t z z' +
          regularisedPulledBackKernel 2 χ d f Φ t z' z) := hcomp1.add hcomp2
    simpa [g] using hsum
  have hg_bound : ∀ t ∈ Set.uIcc a b, ∀ z' : Phase, |g t z'| ≤ 2 * Cker := by
    intro t ht z'
    have htI : t ∈ softTimeInterval T0 := by
      rw [Set.uIcc_of_le hab] at ht
      exact ⟨le_trans ha ht.1, le_trans ht.2 hbT⟩
    have h1 := hCker t htI z z'
    have h2 := hCker t htI z' z
    calc |g t z'| ≤ |regularisedPulledBackKernel 2 χ d f Φ t z z'| +
          |regularisedPulledBackKernel 2 χ d f Φ t z' z| := by
          dsimp [g]
          exact abs_add_le _ _
      _ ≤ Cker + Cker := add_le_add h1 h2
      _ = 2 * Cker := by ring
  -- majorant on the time square
  let gmajor : ℝ × ℝ → ℝ := fun s => 4 * Cfull / (d + |s.1 - s.2|)
  have hgmajor0 : ∀ s, 0 ≤ gmajor s := by
    intro s
    have hden : 0 < d + |s.1 - s.2| := by linarith [hd, abs_nonneg (s.1 - s.2)]
    exact div_nonneg (mul_nonneg (by norm_num) hCfull0) hden.le
  have hgmajor_int : Integrable gmajor
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.uIoc a b))) := by
    have h1 := integrable_inv_add_abs_uIoc (d := d) hd hab
    have h2 := h1.const_mul (4 * Cfull)
    refine h2.congr (Filter.Eventually.of_forall fun s => ?_)
    dsimp [gmajor]
    ring
  -- a.e. membership and diagonal exclusion in the time square
  let S : Set ℝ := Set.uIoc a b
  have hSmeas : MeasurableSet S := measurableSet_uIoc
  have hae1 : ∀ᵐ s ∂((volume.restrict S).prod (volume.restrict S)), s.1 ∈ S := by
    have hs : MeasurableSet {s : ℝ × ℝ | s.1 ∈ S} := hSmeas.preimage measurable_fst
    exact (Measure.ae_prod_mem_iff_ae_ae_mem hs).2
      ((ae_restrict_mem hSmeas).mono fun x hx => ae_of_all _ fun y => hx)
  have hae2 : ∀ᵐ s ∂((volume.restrict S).prod (volume.restrict S)), s.2 ∈ S := by
    have hs : MeasurableSet {s : ℝ × ℝ | s.2 ∈ S} := hSmeas.preimage measurable_snd
    exact (Measure.ae_prod_mem_iff_ae_ae_mem hs).2
      (ae_of_all _ fun x => (ae_restrict_mem hSmeas).mono fun y hy => hy)
  have hdiag_ae : ∀ᵐ s ∂((volume.restrict S).prod (volume.restrict S)), s.1 ≠ s.2 := by
    let ν : Measure ℝ := volume.restrict S
    have hνsing : ∀ r : ℝ, ν {r} = 0 := by
      intro r
      dsimp [ν]
      rw [Measure.restrict_apply (measurableSet_singleton r)]
      exact measure_mono_null Set.inter_subset_left (Real.volume_singleton (a := r))
    have hset : MeasurableSet {s : ℝ × ℝ | s.1 ≠ s.2} :=
      isClosed_diagonal.measurableSet.compl
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards with r
    rw [ae_iff]
    have hbad : {r' : ℝ | ¬ r ≠ r'} = {r} := by ext r'; simp
    rw [hbad]
    exact hνsing r
  -- the a.e. majorant inequality
  have hbound : ∀ᵐ s ∂((volume.restrict (Set.uIoc a b)).prod
        (volume.restrict (Set.uIoc a b))),
      ∫⁻ p : Phase × Phase, ‖Kf s.1 p.1 p.2 * Kf s.2 p.1 p.2‖ₑ ∂(μ0.prod μ0) ≤
        ENNReal.ofReal (gmajor s) := by
    filter_upwards [hae1, hae2, hdiag_ae] with s hs1 hs2 hne
    set r := s.1
    set r' := s.2
    have hs1' : r ∈ Set.uIoc a b := by simpa [S, r] using hs1
    have hs2' : r' ∈ Set.uIoc a b := by simpa [S, r'] using hs2
    rw [Set.uIoc_of_le hab] at hs1' hs2'
    have hrs_mem : r ∈ Set.Icc a b := ⟨le_of_lt hs1'.1, hs1'.2⟩
    have hr's_mem : r' ∈ Set.Icc a b := ⟨le_of_lt hs2'.1, hs2'.2⟩
    have hrsI : r ∈ softTimeInterval T0 :=
      ⟨le_trans ha hrs_mem.1, le_trans hrs_mem.2 hbT⟩
    have hr'sI : r' ∈ softTimeInterval T0 :=
      ⟨le_trans ha hr's_mem.1, le_trans hr's_mem.2 hbT⟩
    have hclose : |r - r'| ≤ Δ := by
      dsimp [Δ]
      rw [abs_le]
      constructor <;> linarith [hrs_mem.1, hrs_mem.2, hr's_mem.1, hr's_mem.2]
    have hshort_rs : L * |r - r'| ^ 2 ≤ 1 := by
      have hsq : |r - r'| ^ 2 ≤ Δ ^ 2 := by
        rw [← sq_abs Δ, abs_of_nonneg hΔ0]
        exact pow_le_pow_left₀ (abs_nonneg (r - r')) hclose 2
      exact le_trans (mul_le_mul_of_nonneg_left hsq hL0) hshort
    -- identify the lintegral as the one-variable real integral
    have hlin_eq1 : ∫⁻ p : Phase × Phase,
          ‖Kf r p.1 p.2 * Kf r' p.1 p.2‖ₑ ∂(μ0.prod μ0) =
        ∫⁻ z' : Phase, ENNReal.ofReal |g r z' * g r' z'| ∂μ0 := by
      have hEq : ∀ p : Phase × Phase,
          ‖Kf r p.1 p.2 * Kf r' p.1 p.2‖ₑ =
            ENNReal.ofReal |g r p.2 * g r' p.2| := by
        intro p
        rw [Real.eNorm_eq_ofReal_abs]
      rw [lintegral_congr hEq]
      have hmeas_f : Measurable (fun p : Phase × Phase =>
          ENNReal.ofReal |g r p.2 * g r' p.2|) := by
        have hm1 : Measurable (fun z' : Phase => ENNReal.ofReal |g r z' * g r' z'|) := by
          have hrm := hmeas_per_time r (by
            rw [Set.uIcc_of_le hab]; exact ⟨hrs_mem.1, hrs_mem.2⟩)
          have hr'm := hmeas_per_time r' (by
            rw [Set.uIcc_of_le hab]; exact ⟨hr's_mem.1, hr's_mem.2⟩)
          exact (hrm.mul hr'm).abs.ennreal_ofReal
        exact hm1.comp measurable_snd
      rw [lintegral_prod _ hmeas_f.aemeasurable]
      simp only []
      rw [lintegral_const]
      simp [μ0]
    rw [hlin_eq1]
    -- convert to real integral and bound it
    have hint_gprod : Integrable (fun z' : Phase => |g r z' * g r' z'|) μ0 := by
      have hmul_meas : Measurable (fun z' : Phase => g r z' * g r' z') :=
        (hmeas_per_time r (by
          rw [Set.uIcc_of_le hab]; exact ⟨hrs_mem.1, hrs_mem.2⟩)).mul
          (hmeas_per_time r' (by
            rw [Set.uIcc_of_le hab]; exact ⟨hr's_mem.1, hr's_mem.2⟩))
      refine Integrable.of_bound hmul_meas.abs.aestronglyMeasurable (((2 * Cker) * (2 * Cker))) ?_
      filter_upwards with z'
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      have h1 := hg_bound r (by rw [Set.uIcc_of_le hab]; exact ⟨hrs_mem.1, hrs_mem.2⟩) z'
      have h2 := hg_bound r' (by rw [Set.uIcc_of_le hab]; exact ⟨hr's_mem.1, hr's_mem.2⟩) z'
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hofReal : ENNReal.ofReal (∫ z' : Phase, |g r z' * g r' z'| ∂μ0) =
        ∫⁻ z' : Phase, ENNReal.ofReal |g r z' * g r' z'| ∂μ0 :=
      ofReal_integral_eq_lintegral_ofReal hint_gprod
        (Filter.Eventually.of_forall fun z' => abs_nonneg _)
    rw [← hofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hBpr := hBP r hrsI r' hr'sI hne hshort_rs z
    -- `hBP` is the integral of the full product, need replace by `g r * g r'`
    have hfun_eq : (fun z' : Phase => |g r z' * g r' z'|) =
        fun z' : Phase => |(regularisedPulledBackKernel 2 χ d f Φ r z z' +
          regularisedPulledBackKernel 2 χ d f Φ r z' z) *
          (regularisedPulledBackKernel 2 χ d f Φ r' z z' +
            regularisedPulledBackKernel 2 χ d f Φ r' z' z)| := rfl
    rw [hfun_eq]
    simpa [gmajor] using hBpr
  -- apply the HS/Fubini lemma
  obtain ⟨hHS, hnormSq_le⟩ :=
    kernelHSNormSq_timeIntegratedKernel_le_of_lintegral_majorant
      (μ := μ0) (a := a) (b := b) hab (K := Kf) hmeasK hgmajor0 hgmajor_int hbound
  -- identify the HS squared norm with the squared row L2 norm
  have hnormSq_eq : kernelHSNormSq μ0 (timeIntegratedKernel Kf a b) =
      ∫ z' : Phase, (∫ v in a..b, g v z') ^ 2 ∂μ0 := by
    unfold kernelHSNormSq timeIntegratedKernel
    let F : Phase × Phase → ℝ := fun p => (∫ v in a..b, g v p.2) ^ 2
    have hF_meas : AEStronglyMeasurable F (μ0.prod μ0) := by
      have hinner_meas : AEStronglyMeasurable
          (fun z' : Phase => ∫ v in a..b, g v z') μ0 := by
        let S : Set ℝ := Set.uIoc a b
        have hsw : AEStronglyMeasurable (fun p : Phase × ℝ => g p.2 p.1)
            (μ0.prod (volume.restrict S)) := by
          have hmp : MeasurePreserving (fun p : Phase × ℝ => (p.2, p.1))
              (μ0.prod (volume.restrict S)) ((volume.restrict S).prod μ0) :=
            Measure.measurePreserving_swap (μ := μ0) (ν := volume.restrict S)
          have h := hmeas_g.comp_measurePreserving hmp
          simpa [Function.comp_def, S] using h
        have h := hsw.integral_prod_right'
        refine h.congr (Filter.Eventually.of_forall fun z' => ?_)
        dsimp [S]
        rw [Set.uIoc_of_le hab, intervalIntegral.integral_of_le hab]
      exact (hinner_meas.pow 2).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hF_int : Integrable F (μ0.prod μ0) := by
      refine Integrable.of_bound hF_meas ((Δ * (2 * Cker)) ^ 2) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hb_int : |∫ v in a..b, g v p.2| ≤ Δ * (2 * Cker) := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := a) (b := b) (C := 2 * Cker) (f := fun v => g v p.2)
          (fun v hv => by
            rw [Set.uIoc_of_le hab] at hv
            have hvI : v ∈ softTimeInterval T0 :=
              ⟨le_trans ha (le_of_lt hv.1), le_trans hv.2 hbT⟩
            rw [Real.norm_eq_abs]
            exact hg_bound v (by rw [Set.uIcc_of_le hab]; exact ⟨le_of_lt hv.1, hv.2⟩) p.2)
        rw [Real.norm_eq_abs, abs_of_nonneg hΔ0] at this
        simpa [mul_comm] using this
      calc (∫ v in a..b, g v p.2) ^ 2 = |∫ v in a..b, g v p.2| ^ 2 := by rw [sq_abs]
        _ ≤ (Δ * (2 * Cker)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb_int 2
    have hswap := integral_prod F hF_int
    -- F is independent of the first variable
    have hinner_const : ∀ x : Phase,
        ∫ y : Phase, F (x, y) ∂μ0 = ∫ z' : Phase, (∫ v in a..b, g v z') ^ 2 ∂μ0 := fun _ => rfl
    simp only [hinner_const] at hswap
    rw [hswap]
    simp [μ0]
  rw [hnormSq_eq] at hnormSq_le
  have hrow_sq : (rowL2 μ0 (fun z z' => ∫ v in a..b, g v z') z) ^ 2 =
      ∫ z' : Phase, (∫ v in a..b, g v z') ^ 2 ∂μ0 := by
    unfold rowL2
    rw [Real.sq_sqrt (integral_nonneg fun z' => sq_nonneg _)]
  rw [← hrow_sq] at hnormSq_le
  -- bound the majorant double integral
  have hdouble : ∫ r in a..b, ∫ r' in a..b, gmajor (r, r') ≤
      8 * Cfull * Δ * (1 + Real.log ((d + Δ) / d)) := by
    have hlin := interval_integral_linear_bound (d := d) hd hab
    have hgmajor_eq : ∀ r r' : ℝ, gmajor (r, r') =
        4 * Cfull * ((1 : ℝ) / (d + |r - r'|)) := by
      intro r r'; dsimp [gmajor]; ring
    have h1 : ∫ r in a..b, ∫ r' in a..b, gmajor (r, r') =
        (4 * Cfull) * ∫ r in a..b, ∫ r' in a..b, (1 : ℝ) / (d + |r - r'|) := by
      have hinner_eq : ∀ r : ℝ, ∫ r' in a..b, gmajor (r, r') =
          4 * Cfull * ∫ r' in a..b, (1 : ℝ) / (d + |r - r'|) := by
        intro r
        rw [← intervalIntegral.integral_const_mul (4 * Cfull)
          (fun r' => (1 : ℝ) / (d + |r - r'|))]
        refine intervalIntegral.integral_congr fun r' _ => ?_
        rw [hgmajor_eq]
      simp_rw [hinner_eq]
      rw [intervalIntegral.integral_const_mul]
    rw [h1]
    have hbound2 : (4 * Cfull) *
        (∫ r in a..b, ∫ r' in a..b, (1 : ℝ) / (d + |r - r'|)) ≤
        (4 * Cfull) * (2 * Δ * Real.log ((d + Δ) / d)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := hlin
      dsimp [Δ]
      simpa [abs_sub_comm] using this
    have hlog_nonneg : 0 ≤ Real.log ((d + Δ) / d) := by
      have hratio : 1 ≤ (d + Δ) / d := by
        rw [le_div_iff₀ hd]; linarith [hΔ0]
      exact Real.log_nonneg hratio
    have hcombine : (4 * Cfull) * (2 * Δ * Real.log ((d + Δ) / d)) ≤
        8 * Cfull * Δ * (1 + Real.log ((d + Δ) / d)) := by
      have hnonneg : 0 ≤ 8 * Cfull * Δ := by positivity
      calc (4 * Cfull) * (2 * Δ * Real.log ((d + Δ) / d))
          = 8 * Cfull * Δ * Real.log ((d + Δ) / d) := by ring
        _ ≤ 8 * Cfull * Δ * Real.log ((d + Δ) / d) + 8 * Cfull * Δ :=
              le_add_of_nonneg_right hnonneg
        _ = 8 * Cfull * Δ * (1 + Real.log ((d + Δ) / d)) := by ring
    exact hbound2.trans hcombine
  have hsqrt_le : rowL2 μ0 (fun z z' => ∫ v in a..b, g v z') z ≤
      Real.sqrt (8 * Cfull * Δ * (1 + Real.log ((d + Δ) / d))) :=
    Real.le_sqrt_of_sq_le (hnormSq_le.trans hdouble)
  have hfac_eq : Real.sqrt (8 * Cfull * Δ * (1 + Real.log ((d + Δ) / d))) =
      Real.sqrt (8 * Cfull) * Real.sqrt (Δ * (1 + Real.log ((d + Δ) / d))) := by
    have h8 : 0 ≤ 8 * Cfull := by positivity
    rw [show 8 * Cfull * Δ * (1 + Real.log ((d + Δ) / d)) =
      (8 * Cfull) * (Δ * (1 + Real.log ((d + Δ) / d))) by ring]
    exact Real.sqrt_mul h8 _
  rw [hfac_eq] at hsqrt_le
  exact hsqrt_le


end RieszChaos.ProofsB.SoftGrad

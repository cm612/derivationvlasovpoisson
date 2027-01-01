module

public import VPFPChaos.Tracking.A4.A4VolumeCompare
public import VPFPChaos.Tracking.A4.A4VolumeMeasure
public import VPFPChaos.Tracking.S2.VolumePreserve

/-!
# A4 support: phase-volume preservation for the measurable Lipschitz field

This file closes the residual `trkA4_PhaseVolumePreserving` of block A4.  The
frozen interface only assumes a jointly measurable, bounded, Lipschitz-in-space
field `E`; the completed S2 volume-preservation theorem requires spatial `C¹`
regularity.  We approximate `E` by its spatial convolutions
`trkA4_smoothField E n` of `A4VolumeApprox.lean`, for which the canonical S2
flow preserves phase-space Lebesgue measure.  The flow-comparison estimate
`trkA4_forward_diff_le` gives pointwise convergence of the smoothed endpoint
maps to the A4 endpoint map, and the endpoint-to-initial bound
`trkA4_initial_bound_of_endpoint` provides a uniform compact support for the
pullbacks of compactly supported test functions.  Dominated convergence then
shows that every compactly supported continuous test function has the same
integral under the A4 endpoint pushforward and under Lebesgue measure, and
regularity of the two measures yields `Measure.map (trkA4_end Φ p s t) volume = volume`.

The constants are those of the frozen interface and do not depend on `ν`, the
noise law, the flow, the noise path or the times beyond `[0,T]`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- The spatially smoothed field `trkA4_smoothField E n` satisfies the S2
Carathéodory field data with the same boundedness and Lipschitz constants. -/
lemma trkA4_smoothField_fieldData
    {T C₀ : ℝ} {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    (hC₀ : 0 ≤ C₀) (n : ℕ) :
    trkS2_FieldData T C₀ (trkA4_smoothField E n) :=
  ⟨fun _ hr x => trkA4_smoothField_norm_le hE_meas hE_bdd n hr x,
   fun _ hr x y => trkA4_smoothField_lipschitz hE_meas hE_bdd hE_lip n hr x y,
   fun _ hr => (trkA4_smoothField_contDiff hC₀ hE_lip n hr).continuous,
   fun x => trkA4_smoothField_time_measurable hE_meas n x⟩

/-- Initial-phase bound in the phase norm from the terminal phase in the phase
norm, for any A4 reference trajectory driven by a field bounded by `C₀`. -/
lemma trkA4_initial_norm_le_endpoint
    {T C₀ ν s t : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {E : ℝ → Pos → Pos}
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    {p : C(ℝ≥0, Pos)} {z : Phase} {γ : ℝ → Phase}
    (hγ : trkA4_IsRefFrom ν E s t z p γ)
    {B : ℝ} (hB : ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt p r‖ ≤ B) :
    ‖z‖ ≤ ‖γ t‖ + (t - s + 1) * (‖γ t‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) := by
  have h := trkA4_initial_bound_of_endpoint hT hν hC₀ hs hst htT hE_bdd hγ (B := B) hB
  have hpos : 0 ≤ t - s + 1 := by linarith
  have hfst : ‖(γ t).1‖ ≤ ‖γ t‖ := norm_fst_le (γ t)
  have hsnd : ‖(γ t).2‖ ≤ ‖γ t‖ := norm_snd_le (γ t)
  have hBnn : 0 ≤ B := by
    have := hB 0 ⟨le_rfl, hT⟩
    exact (norm_nonneg (noiseAt p 0)).trans this
  have hcoeff : 0 ≤ C₀ * T + 2 * Real.sqrt (2 * ν) * B := by
    have h1 : 0 ≤ C₀ * T := mul_nonneg hC₀ hT
    have h2 : 0 ≤ 2 * Real.sqrt (2 * ν) * B := by
      have hsqrt : 0 ≤ Real.sqrt (2 * ν) := Real.sqrt_nonneg _
      positivity
    linarith
  have h2 : ‖(γ t).2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B ≤
      ‖γ t‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B := by linarith
  have hmul := mul_le_mul_of_nonneg_left h2 hpos
  have := add_le_add hfst hmul
  linarith

/-- Pointwise convergence of the canonical S2 flows of the smoothed fields to
the A4 endpoint map. -/
lemma trkA4_smoothFlow_tendsto
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (z : Phase) :
    Tendsto (fun n : ℕ =>
        trkS2_flowMap (trkA4_smoothField_fieldData hE_meas hE_bdd hE_lip hC₀ n)
          hT hν p s t z)
      atTop (𝓝 (trkA4_end Φ p s t z)) := by
  have hconv : ∀ n : ℕ,
      ‖trkS2_flowMap (trkA4_smoothField_fieldData hE_meas hE_bdd hE_lip hC₀ n)
          hT hν p s t z - trkA4_end Φ p s t z‖ ≤
        C₀ * (1 / ((n : ℝ) + 1)) * (t - s) * Real.exp ((1 + C₀) * (t - s)) := by
    intro n
    obtain ⟨γn, hγn_s2, hγn_eq⟩ :=
      trkS2_flowMap_flowEq (trkA4_smoothField_fieldData hE_meas hE_bdd hE_lip hC₀ n)
        hT hν p s t hs hst htT z
    have hγn : trkA4_IsRefFrom ν (trkA4_smoothField E n) s t z p γn :=
      trkA4_isRefFrom_of_s2 hγn_s2
    have hγ : trkA4_IsRefFrom ν E s t z p (Φ s t z p) := hΦ.isRefFrom s t hs hst htT z p
    have hD : 0 ≤ C₀ * (1 / ((n : ℝ) + 1)) := by
      have h1 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      exact mul_nonneg hC₀ h1
    have hdiff : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos,
        ‖E r x - trkA4_smoothField E n r x‖ ≤ C₀ * (1 / ((n : ℝ) + 1)) :=
      fun r hr x => by
        rw [norm_sub_rev]
        exact trkA4_smoothField_error_le hC₀ hE_meas hE_bdd hE_lip n hr x
    have hcmp := trkA4_forward_diff_le hC₀ hD hs hst htT hE_lip hdiff hγ hγn
    rw [hγn_eq]
    rw [norm_sub_rev]
    exact hcmp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound_lim : Tendsto (fun n : ℕ =>
        C₀ * (1 / ((n : ℝ) + 1)) * (t - s) * Real.exp ((1 + C₀) * (t - s)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => C₀ * (1 / ((n : ℝ) + 1))) atTop (𝓝 (C₀ * 0)) :=
      h1.const_mul C₀
    have h3 := h2.mul_const ((t - s) * Real.exp ((1 + C₀) * (t - s)))
    simpa [mul_assoc, zero_mul] using h3
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => hconv n) hbound_lim

/-- **Phase-volume preservation for the A4 flow.**  The residual
`trkA4_PhaseVolumePreserving` holds without the spatial `C¹` hypothesis. -/
theorem trkA4_phaseVolumePreserving_proved : trkA4_PhaseVolumePreserving := by
  intro T C₀ m κ hT hm hκ ν hν hν1 E hE_meas hE_bdd hE_lip W hW Φ hΦ p s t hs hst htT
  have hTle : 0 ≤ T := hT.le
  have hνle : 0 ≤ ν := hν.le
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hTle⟩ 0)
  by_cases hst_eq : s = t
  · subst hst_eq
    have hfun : trkA4_end Φ p s s = id := by
      funext z
      exact (hΦ.isRefFrom s s hs le_rfl htT z p).start
    rw [hfun, Measure.map_id]
  · obtain ⟨B, hBnn, hB⟩ := trkA4_noise_bound p (T := T)
    let y : ℕ → Phase → Phase := fun n =>
      trkS2_flowMap (trkA4_smoothField_fieldData hE_meas hE_bdd hE_lip hC₀ n)
        hTle hνle p s t
    have hEdata : ∀ n : ℕ, trkS2_FieldData T C₀ (trkA4_smoothField E n) :=
      fun n => trkA4_smoothField_fieldData hE_meas hE_bdd hE_lip hC₀ n
    have hy_cont : ∀ n : ℕ, Continuous (y n) := by
      intro n
      exact trkS2_flowEq_continuous (hEdata n) hνle hTle
        (trkS2_flowMap_flowEq (hEdata n) hTle hνle) p hs hst htT
    have hy_vol : ∀ n : ℕ, Measure.map (y n) volume = volume := by
      intro n
      exact trkS2_flowMap_volumePreserving_of_contDiff hTle hνle (hEdata n)
        (fun r hr => trkA4_smoothField_contDiff hC₀ hE_lip n hr) p hs hst htT
    have hy_tend : ∀ z : Phase,
        Tendsto (fun n : ℕ => y n z) atTop (𝓝 (trkA4_end Φ p s t z)) := by
      intro z
      exact trkA4_smoothFlow_tendsto hTle hνle hC₀ hE_meas hE_bdd hE_lip hΦ p hs hst htT z
    have hinit : ∀ z : Phase,
        ‖z‖ ≤ ‖trkA4_end Φ p s t z‖ +
          (t - s + 1) * (‖trkA4_end Φ p s t z‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) := by
      intro z
      exact trkA4_initial_norm_le_endpoint hTle hνle hC₀ hs hst htT hE_bdd
        (hΦ.isRefFrom s t hs hst htT z p) hB
    have hinit_n : ∀ (n : ℕ) (z : Phase),
        ‖z‖ ≤ ‖y n z‖ + (t - s + 1) * (‖y n z‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) := by
      intro n z
      obtain ⟨γn, hγn_s2, hγn_eq⟩ :=
        trkS2_flowMap_flowEq (hEdata n) hTle hνle p s t hs hst htT z
      have hγn : trkA4_IsRefFrom ν (trkA4_smoothField E n) s t z p γn :=
        trkA4_isRefFrom_of_s2 hγn_s2
      have hbdd_n : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos,
          ‖trkA4_smoothField E n r x‖ ≤ C₀ :=
        fun r hr x => trkA4_smoothField_norm_le hE_meas hE_bdd n hr x
      have h := trkA4_initial_norm_le_endpoint hTle hνle hC₀ hs hst htT hbdd_n hγn hB
      rw [← hγn_eq] at h
      exact h
    have hΦcont : Continuous (trkA4_end Φ p s t) :=
      trkA4_end_continuous hTle hνle hE_meas hE_bdd hE_lip hΦ p hs hst htT
    have hΦmeas : Measurable (trkA4_end Φ p s t) := hΦcont.measurable
    have hcoeff_nn : 0 ≤ C₀ * T + 2 * Real.sqrt (2 * ν) * B := by
      have h1 : 0 ≤ C₀ * T := mul_nonneg hC₀ hTle
      have h2 : 0 ≤ 2 * Real.sqrt (2 * ν) * B := by
        have hsqrt : 0 ≤ Real.sqrt (2 * ν) := Real.sqrt_nonneg _
        positivity
      linarith
    let μ : Measure Phase := Measure.map (trkA4_end Φ p s t) volume
    have hμloc : IsLocallyFiniteMeasure μ := by
      refine ⟨fun x => ?_⟩
      refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
      have hval : μ (Metric.closedBall x 1) =
          volume ((trkA4_end Φ p s t) ⁻¹' Metric.closedBall x 1) :=
        Measure.map_apply hΦmeas (Metric.isClosed_closedBall.measurableSet)
      rw [hval]
      let Rbig : ℝ := (‖x‖ + 1) +
        (T + 1) * ((‖x‖ + 1) + C₀ * T + 2 * Real.sqrt (2 * ν) * B)
      have hsub : (trkA4_end Φ p s t) ⁻¹' Metric.closedBall x 1 ⊆
          Metric.closedBall (0 : Phase) Rbig := by
        intro z hz
        have hz' : ‖trkA4_end Φ p s t z - x‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hnorm : ‖trkA4_end Φ p s t z‖ ≤ ‖x‖ + 1 := by
          have h1 := norm_add_le (trkA4_end Φ p s t z - x) x
          have heq : (trkA4_end Φ p s t z - x) + x = trkA4_end Φ p s t z :=
            sub_add_cancel _ _
          rw [heq] at h1
          linarith
        have h1 := hinit z
        have htsT : t - s + 1 ≤ T + 1 := by linarith
        have hinner_nn : 0 ≤ ‖trkA4_end Φ p s t z‖ + C₀ * T +
            2 * Real.sqrt (2 * ν) * B :=
          add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hC₀ hTle)) (by
            have hsqrt : 0 ≤ Real.sqrt (2 * ν) := Real.sqrt_nonneg _
            positivity)
        have hmul : (t - s + 1) * (‖trkA4_end Φ p s t z‖ + C₀ * T +
              2 * Real.sqrt (2 * ν) * B) ≤
            (T + 1) * (‖trkA4_end Φ p s t z‖ + C₀ * T +
              2 * Real.sqrt (2 * ν) * B) :=
          mul_le_mul_of_nonneg_right htsT hinner_nn
        have hinner_le : ‖trkA4_end Φ p s t z‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B ≤
            (‖x‖ + 1) + C₀ * T + 2 * Real.sqrt (2 * ν) * B := by linarith
        have hmul2 : (T + 1) * (‖trkA4_end Φ p s t z‖ + C₀ * T +
              2 * Real.sqrt (2 * ν) * B) ≤
            (T + 1) * ((‖x‖ + 1) + C₀ * T + 2 * Real.sqrt (2 * ν) * B) :=
          mul_le_mul_of_nonneg_left hinner_le (by linarith)
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖z‖ ≤ ‖trkA4_end Φ p s t z‖ + (t - s + 1) *
              (‖trkA4_end Φ p s t z‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) := h1
          _ ≤ ‖trkA4_end Φ p s t z‖ + (T + 1) *
              (‖trkA4_end Φ p s t z‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) := by
              linarith
          _ ≤ (‖x‖ + 1) + (T + 1) *
              ((‖x‖ + 1) + C₀ * T + 2 * Real.sqrt (2 * ν) * B) := by
              have := hmul2
              linarith
          _ = Rbig := rfl
      exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
    have : IsLocallyFiniteMeasure μ := hμloc
    change μ = volume
    apply trkA4_measure_eq_of_integral_eq μ
    intro f hf
    let F : Phase → ℝ := f
    change ∫ x, F x ∂μ = ∫ x, F x ∂volume
    have hF_cont : Continuous F := f.continuous
    have hF_comp : HasCompactSupport F := hf
    obtain ⟨M, hM⟩ := hF_comp.isCompact.exists_bound_of_continuousOn hF_cont.continuousOn
    let M0 : ℝ := max M 0
    have hM0 : 0 ≤ M0 := le_max_right _ _
    have hFbdd : ∀ x : Phase, ‖F x‖ ≤ M0 := by
      intro x
      by_cases hx : x ∈ tsupport F
      · exact (hM x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
        exact hM0
    obtain ⟨R, hRsub⟩ := hF_comp.isBounded.subset_closedBall (0 : Phase)
    let R0 : ℝ := max R 0
    have hR0 : 0 ≤ R0 := le_max_right _ _
    have hsupp_sub : tsupport F ⊆ Metric.closedBall (0 : Phase) R0 := by
      intro x hx
      have hx' := hRsub hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx' ⊢
      exact hx'.trans (le_max_left _ _)
    let Rinit : ℝ := R0 + (T + 1) * (R0 + C₀ * T + 2 * Real.sqrt (2 * ν) * B)
    have hsupp_bound : ∀ (n : ℕ) (z : Phase), ‖y n z‖ ≤ R0 → ‖z‖ ≤ Rinit := by
      intro n z hz
      have h1 := hinit_n n z
      have htsT : t - s + 1 ≤ T + 1 := by linarith
      have hinner_nn : 0 ≤ ‖y n z‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B :=
        add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hC₀ hTle)) (by
          have hsqrt : 0 ≤ Real.sqrt (2 * ν) := Real.sqrt_nonneg _
          positivity)
      have hmul : (t - s + 1) * (‖y n z‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) ≤
          (T + 1) * (‖y n z‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) :=
        mul_le_mul_of_nonneg_right htsT hinner_nn
      have hinner_le : ‖y n z‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B ≤
          R0 + C₀ * T + 2 * Real.sqrt (2 * ν) * B := by linarith
      have hmul2 : (T + 1) * (‖y n z‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) ≤
          (T + 1) * (R0 + C₀ * T + 2 * Real.sqrt (2 * ν) * B) :=
        mul_le_mul_of_nonneg_left hinner_le (by linarith)
      calc ‖z‖ ≤ ‖y n z‖ + (t - s + 1) *
            (‖y n z‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) := h1
        _ ≤ ‖y n z‖ + (T + 1) * (‖y n z‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) := by
            linarith
        _ ≤ R0 + (T + 1) * (R0 + C₀ * T + 2 * Real.sqrt (2 * ν) * B) := by
            have := hmul2
            linarith
        _ = Rinit := rfl
    let bound : Phase → ℝ :=
      Metric.closedBall (0 : Phase) Rinit |>.indicator (fun _ => M0)
    have hbound_int : Integrable bound volume := by
      dsimp only [bound]
      rw [integrable_indicator_iff (Metric.isClosed_closedBall.measurableSet)]
      exact integrableOn_const (hs := measure_closedBall_lt_top.ne) (hC := by simp [M0])
    have hmeas_F : ∀ n : ℕ, AEStronglyMeasurable (fun z : Phase => F (y n z)) volume :=
      fun n => (hF_cont.comp (hy_cont n)).aestronglyMeasurable
    have hbound_F : ∀ n : ℕ, ∀ᵐ z ∂volume, ‖F (y n z)‖ ≤ bound z := by
      intro n
      filter_upwards with z
      by_cases hz : ‖z‖ ≤ Rinit
      · have hmem : z ∈ Metric.closedBall (0 : Phase) Rinit := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hz
        have hb : bound z = M0 := by
          dsimp only [bound]
          exact Set.indicator_of_mem hmem _
        rw [hb]
        exact hFbdd _
      · have hnorm_gt : Rinit < ‖z‖ := lt_of_not_ge hz
        have hy_gt : R0 < ‖y n z‖ := by
          by_contra hle
          have h := hsupp_bound n z (le_of_not_gt hle)
          linarith
        have hnotmem : y n z ∉ tsupport F := by
          intro hmem
          have hball := hsupp_sub hmem
          rw [Metric.mem_closedBall, dist_zero_right] at hball
          linarith
        have hzero : F (y n z) = 0 := image_eq_zero_of_notMem_tsupport hnotmem
        have hbz : bound z = 0 := by
          dsimp only [bound]
          refine Set.indicator_of_notMem ?_ _
          rw [Metric.mem_closedBall, dist_zero_right]
          exact not_le.mpr hnorm_gt
        rw [hzero, hbz, norm_zero]
    have hlim_F : ∀ᵐ z ∂volume,
        Tendsto (fun n : ℕ => F (y n z)) atTop (𝓝 (F (trkA4_end Φ p s t z))) := by
      filter_upwards with z
      exact (hF_cont.tendsto (trkA4_end Φ p s t z)).comp (hy_tend z)
    have hlim_int := tendsto_integral_of_dominated_convergence bound
      hmeas_F hbound_int hbound_F hlim_F
    have hconst_int : ∀ n : ℕ, ∫ z : Phase, F (y n z) ∂volume = ∫ x : Phase, F x ∂volume := by
      intro n
      have hfm : AEStronglyMeasurable F (Measure.map (y n) volume) := by
        rw [hy_vol n]
        exact hF_cont.aestronglyMeasurable
      have hmap_int := integral_map (μ := volume) (φ := y n)
        (hφ := (hy_cont n).measurable.aemeasurable) (f := F) hfm
      rw [hy_vol n] at hmap_int
      exact hmap_int.symm
    have hlim_const : Tendsto (fun n : ℕ => ∫ z : Phase, F (y n z) ∂volume)
        atTop (𝓝 (∫ x : Phase, F x ∂volume)) := by
      have hEq : (fun n : ℕ => ∫ z : Phase, F (y n z) ∂volume) =
          fun _ => ∫ x : Phase, F x ∂volume := funext hconst_int
      rw [hEq]
      exact tendsto_const_nhds
    have hlim_eq : (∫ z : Phase, F (trkA4_end Φ p s t z) ∂volume) =
        ∫ x : Phase, F x ∂volume := tendsto_nhds_unique hlim_int hlim_const
    have hmap_int : ∫ x : Phase, F x ∂μ =
        ∫ z : Phase, F (trkA4_end Φ p s t z) ∂volume :=
      integral_map (μ := volume) (φ := trkA4_end Φ p s t)
        (hφ := hΦmeas.aemeasurable) (f := F) hF_cont.aestronglyMeasurable
    rw [hmap_int, hlim_eq]

/-- The weighted spatial-density residual of block A4 follows from the proved
phase-volume preservation. -/
theorem trkA4_weightDensityLipschitz_proved : trkA4_WeightDensityLipschitz :=
  trkA4_WeightDensityLipschitz_of_volume trkA4_phaseVolumePreserving_proved

end VPFPChaos.Tracking.A4

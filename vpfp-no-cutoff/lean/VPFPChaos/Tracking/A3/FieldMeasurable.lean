module

public import VPFPChaos.Tracking.A3.FieldTools
public import VPFPChaos.Tracking.A3.Witness
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A3 support: measurability and uniform bounds for the Coulomb field

We prove that for a probability measure `η` with bounded density, the Coulomb field
`trkA3_field η` is a.e. strongly measurable (as the pointwise limit of the continuous
mollified fields `trkA3_fieldA`), that the mollified fields are uniformly bounded for
`0 < a ≤ 1`, and that the potential `w_a` is bounded.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Pointwise Topology

open VPFPChaos.Tracking.A2
open VPFPChaos.Tracking.Interface

/-- Pointwise convergence of the mollified fields to the Coulomb field of a measure with
bounded density. -/
lemma trkA3_fieldA_tendsto_field {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ)
    {M : ℝ} (hM : 0 < M) {η : Measure Pos} [IsProbabilityMeasure η]
    (hη : η ≤ ENNReal.ofReal M • (volume : Measure Pos)) (x : Pos) :
    Tendsto (fun n : ℕ => trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η x)
      atTop (𝓝 (trkA3_field η x)) := by
  have hsingle : η {(x : Pos)} = 0 := by
    have hle : η {(x : Pos)} ≤ (ENNReal.ofReal M • (volume : Measure Pos)) {(x : Pos)} :=
      (Measure.le_iff.mp hη) {(x : Pos)} (measurableSet_singleton x)
    have hz : (ENNReal.ofReal M • (volume : Measure Pos)) {(x : Pos)} = 0 := by
      rw [Measure.smul_apply, measure_singleton]
      simp
    rw [hz] at hle
    exact le_antisymm hle bot_le
  have hae_ne : ∀ᵐ y ∂η, y ≠ x := by
    have hmem : ∀ᵐ y ∂η, y ∈ ({x}ᶜ : Set Pos) := by
      rw [ae_iff]
      simpa [hsingle]
    filter_upwards [hmem] with y hy
    simpa using hy
  obtain ⟨C, hC0, hCn⟩ := trkA3_K_norm_inv_sq (φ := φ) hφ
  have hbound_meas : Integrable (fun y : Pos => C * ‖x - y‖ ^ (-(2 : ℝ))) η := by
    have hk := trkA3_pair_integrable_kC_shift hM hη x
    have hnorm := hk.norm.const_mul C
    refine hnorm.congr ?_
    refine Filter.Eventually.of_forall fun y => ?_
    dsimp only
    rw [trkA3_pair_norm_kC]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := η) (F := fun n y => trkA2_K φ (1 / ((n : ℝ) + 1)) (x - y))
    (f := fun y => kC (x - y)) (bound := fun y => C * ‖x - y‖ ^ (-(2 : ℝ)))
    ?_ hbound_meas ?_ ?_
  · intro n
    have hcont : Continuous (fun y : Pos => trkA2_K φ (1 / ((n : ℝ) + 1)) (x - y)) :=
      (trkA2_K_contDiff hφ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).continuous.comp
        (continuous_const.sub continuous_id)
    exact hcont.measurable.aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall fun y => ?_
    have ha_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have ha_le : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact hCn ha_pos ha_le (x - y)
  · filter_upwards [hae_ne] with y hy
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    exact trkA3_K_tendsto_kC hφ hxy

/-- Measurability of `trkA3_field η` for a probability measure with bounded density. -/
lemma trkA3_field_aestronglyMeasurable {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ)
    {M : ℝ} (hM : 0 < M) {η : Measure Pos} [IsProbabilityMeasure η]
    (hη : η ≤ ENNReal.ofReal M • (volume : Measure Pos)) :
    AEStronglyMeasurable (trkA3_field η) (volume : Measure Pos) := by
  have hcont_n : ∀ n : ℕ, AEStronglyMeasurable
      (fun x : Pos => trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η x) (volume : Measure Pos) := by
    intro n
    exact (trkA3_fieldA_continuous hφ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) η).measurable.aestronglyMeasurable
  have hlim : ∀ᵐ x ∂(volume : Measure Pos),
      Tendsto (fun n : ℕ => trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η x)
        atTop (𝓝 (trkA3_field η x)) :=
    Filter.Eventually.of_forall fun x => trkA3_fieldA_tendsto_field hφ hM hη x
  exact aestronglyMeasurable_of_tendsto_ae atTop hcont_n hlim

/-- Uniform bound of the mollified fields for `0 < a ≤ 1` and bounded density `M`. -/
lemma trkA3_fieldA_bounded_uniform {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ)
    {M : ℝ} (hM : 0 < M) {η : Measure Pos} [IsProbabilityMeasure η]
    (hη : η ≤ ENNReal.ofReal M • (volume : Measure Pos)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 0 < a → a ≤ 1 → ∀ x : Pos,
      ‖trkA3_fieldA φ a η x‖ ≤ C * (1 + M) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := trkA3_K_norm_inv_sq (φ := φ) hφ
  let I : ℝ≥0∞ := ∫⁻ z in closedBall (0 : Pos) 1, ENNReal.ofReal ‖kC z‖
  have hI : I < ⊤ := trkA3_pair_lintegral_kC_unitBall_lt_top
  let c : ℝ := I.toReal
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hIeq : ENNReal.ofReal c = I := ENNReal.ofReal_toReal hI.ne
  refine ⟨max 1 (C₀ * (c + 1)), by positivity, ?_⟩
  intro a ha ha1 x
  set s : Set Pos := closedBall x 1 with hsdef
  have hsmeas : MeasurableSet s := measurableSet_closedBall
  have hkmeas : Measurable (fun y : Pos => trkA2_K φ a (x - y)) :=
    (trkA2_K_contDiff hφ ha).continuous.measurable.comp (measurable_const.sub measurable_id)
  have hball_le :
      (∫⁻ y in s, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖ ∂η) ≤
        ENNReal.ofReal (C₀ * M * c) := by
    have hrest : η.restrict s ≤ ENNReal.ofReal M • (volume : Measure Pos).restrict s := by
      have h := Measure.restrict_mono (le_refl s) hη
      rwa [Measure.restrict_smul] at h
    have hbound : (∫⁻ y, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖
        ∂(ENNReal.ofReal M • (volume : Measure Pos).restrict s)) ≤
        ENNReal.ofReal (C₀ * M * c) := by
      rw [lintegral_smul_measure]
      have hcomp : (∫⁻ y : Pos, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖
          ∂((volume : Measure Pos).restrict s)) ≤
          ENNReal.ofReal (C₀ * c) := by
        have hmp : MeasurePreserving (fun y : Pos => x - y) (volume : Measure Pos)
            (volume : Measure Pos) :=
          (volume : Measure Pos).measurePreserving_sub_left x
        have hpre : (fun y : Pos => x - y) ⁻¹' closedBall (0 : Pos) 1 = s := by
          ext y
          simp [s, mem_closedBall, dist_eq_norm, norm_sub_rev]
        have hKmeasE : Measurable (fun z : Pos => ENNReal.ofReal ‖kC z‖) :=
          ENNReal.measurable_ofReal.comp trkA3_pair_measurable_kC.norm
        have htrans := hmp.setLIntegral_comp_preimage
          (s := closedBall (0 : Pos) 1) measurableSet_closedBall hKmeasE
        rw [hpre] at htrans
        have hmeasK : Measurable (fun y : Pos => ENNReal.ofReal ‖kC (x - y)‖) :=
          ENNReal.measurable_ofReal.comp
            (trkA3_pair_measurable_kC.norm.comp (measurable_const.sub measurable_id))
        -- bound the integrand by `C₀ * ‖kC z‖` and integrate
        calc (∫⁻ y : Pos, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖
              ∂((volume : Measure Pos).restrict s))
            ≤ ∫⁻ y, ENNReal.ofReal (C₀ * ‖kC (x - y)‖)
                ∂((volume : Measure Pos).restrict s) := by
              refine lintegral_mono fun y => ?_
              have hb := hC₀ ha ha1 (x - y)
              rw [← trkA3_pair_norm_kC (x - y)] at hb
              exact ENNReal.ofReal_le_ofReal hb
          _ = ENNReal.ofReal C₀ * ∫⁻ y, ENNReal.ofReal ‖kC (x - y)‖
                ∂((volume : Measure Pos).restrict s) := by
              have hEq : (fun y : Pos => ENNReal.ofReal (C₀ * ‖kC (x - y)‖)) =
                  fun y => ENNReal.ofReal C₀ * ENNReal.ofReal ‖kC (x - y)‖ := by
                funext y; rw [ENNReal.ofReal_mul hC₀0]
              rw [hEq]
              exact lintegral_const_mul (μ := (volume : Measure Pos).restrict s)
                (ENNReal.ofReal C₀) hmeasK
          _ = ENNReal.ofReal C₀ * ∫⁻ z in closedBall (0 : Pos) 1,
                ENNReal.ofReal ‖kC z‖ ∂(volume : Measure Pos) := by
              rw [← htrans]
          _ = ENNReal.ofReal C₀ * I := rfl
          _ = ENNReal.ofReal (C₀ * c) := by
              rw [← hIeq, ← ENNReal.ofReal_mul hC₀0]
      calc ENNReal.ofReal M * (∫⁻ y : Pos, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖
            ∂((volume : Measure Pos).restrict s))
          ≤ ENNReal.ofReal M * ENNReal.ofReal (C₀ * c) :=
            mul_le_mul_of_nonneg_left hcomp bot_le
        _ = ENNReal.ofReal (C₀ * M * c) := by
            rw [← ENNReal.ofReal_mul hM.le]
            congr 1
            ring
    calc (∫⁻ y in s, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖ ∂η)
        = ∫⁻ y, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖ ∂(η.restrict s) := rfl
      _ ≤ ∫⁻ y, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖
            ∂(ENNReal.ofReal M • (volume : Measure Pos).restrict s) :=
          lintegral_mono' hrest le_rfl
      _ ≤ ENNReal.ofReal (C₀ * M * c) := hbound
  have hcompl_le :
      (∫⁻ y in sᶜ, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖ ∂η) ≤ ENNReal.ofReal C₀ := by
    have hbound : ∀ y ∈ sᶜ, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖ ≤ ENNReal.ofReal C₀ := by
      intro y hy
      have hdist : 1 < ‖x - y‖ := by
        by_contra hle
        have hnorm : ‖x - y‖ ≤ 1 := le_of_not_gt hle
        have hmem : y ∈ s := by
          simp [s, mem_closedBall, dist_eq_norm, norm_sub_rev]
          linarith
        exact (show y ∉ s from by simpa using hy) hmem
      have hb := hC₀ ha ha1 (x - y)
      have hpow : ‖x - y‖ ^ (-(2 : ℝ)) ≤ 1 := by
        have h := Real.rpow_le_rpow_of_nonpos zero_lt_one (le_of_lt hdist)
          (by norm_num : (-(2 : ℝ)) ≤ 0)
        simpa using h
      exact ENNReal.ofReal_le_ofReal (hb.trans (mul_le_of_le_one_right hC₀0 hpow))
    calc (∫⁻ y in sᶜ, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖ ∂η)
        ≤ ∫⁻ _ in sᶜ, ENNReal.ofReal C₀ ∂η :=
          setLIntegral_mono measurable_const hbound
      _ ≤ ∫⁻ _ : Pos, ENNReal.ofReal C₀ ∂η := by
          simpa using (lintegral_mono_set (μ := η)
            (f := fun _ : Pos => ENNReal.ofReal C₀) (subset_univ (sᶜ)))
      _ = ENNReal.ofReal C₀ := by simp
  have htotE : (∫⁻ y, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖ ∂η) ≤
      ENNReal.ofReal (C₀ * M * c + C₀) := by
    have hsplit := lintegral_add_compl (μ := η)
      (fun y : Pos => ENNReal.ofReal ‖trkA2_K φ a (x - y)‖) hsmeas
    rw [← hsplit]
    calc (∫⁻ y in s, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖ ∂η) +
          ∫⁻ y in sᶜ, ENNReal.ofReal ‖trkA2_K φ a (x - y)‖ ∂η
        ≤ ENNReal.ofReal (C₀ * M * c) + ENNReal.ofReal C₀ :=
          add_le_add hball_le hcompl_le
      _ = ENNReal.ofReal (C₀ * M * c + C₀) := by
          rw [← ENNReal.ofReal_add (by positivity) hC₀0]
  -- compare the `lintegral` with the real integral of the norm
  have hint_Ka : Integrable (fun y : Pos => trkA2_K φ a (x - y)) η :=
    trkA3_fieldA_integrable hφ ha η x
  have hnorm_Ka : Integrable (fun y : Pos => ‖trkA2_K φ a (x - y)‖) η := hint_Ka.norm
  have hreal_le : (∫ y : Pos, ‖trkA2_K φ a (x - y)‖ ∂η) ≤ C₀ * M * c + C₀ := by
    have hof := ofReal_integral_eq_lintegral_ofReal hnorm_Ka
      (Filter.Eventually.of_forall fun y => norm_nonneg _)
    rw [← hof] at htotE
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htotE
  have hfield_le : ‖trkA3_fieldA φ a η x‖ ≤ ∫ y : Pos, ‖trkA2_K φ a (x - y)‖ ∂η := by
    calc ‖trkA3_fieldA φ a η x‖ = ‖∫ y : Pos, trkA2_K φ a (x - y) ∂η‖ := rfl
      _ ≤ ∫ y : Pos, ‖trkA2_K φ a (x - y)‖ ∂η := norm_integral_le_integral_norm _
  have hCbig : C₀ * M * c + C₀ ≤ max 1 (C₀ * (c + 1)) * (1 + M) := by
    have h1 : C₀ * M * c + C₀ = C₀ * (M * c + 1) := by ring
    rw [h1]
    have hleM : M * c + 1 ≤ (c + 1) * (1 + M) := by
      have hc1 : 0 ≤ c + 1 := by linarith
      have : M * c + 1 ≤ M * (c + 1) + (c + 1) := by
        nlinarith [hM.le, hc0]
      linarith
    have hC0le : C₀ ≤ max 1 (C₀ * (c + 1)) := by
      have hc1 : 0 ≤ c + 1 := by linarith
      calc C₀ = C₀ * 1 := (mul_one _).symm
        _ ≤ C₀ * (c + 1) := mul_le_mul_of_nonneg_left (by linarith) hC₀0
        _ ≤ max 1 (C₀ * (c + 1)) := le_max_right _ _
    calc C₀ * (M * c + 1)
        ≤ C₀ * ((c + 1) * (1 + M)) := mul_le_mul_of_nonneg_left hleM hC₀0
      _ = C₀ * (c + 1) * (1 + M) := by ring
      _ ≤ max 1 (C₀ * (c + 1)) * (1 + M) := by
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  calc ‖trkA3_fieldA φ a η x‖
      ≤ ∫ y : Pos, ‖trkA2_K φ a (x - y)‖ ∂η := hfield_le
    _ ≤ C₀ * M * c + C₀ := hreal_le
    _ ≤ max 1 (C₀ * (c + 1)) * (1 + M) := hCbig

/-- Boundedness of the potential `w_a` on all of `ℝ³`. -/
lemma trkA3_w_bounded {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ y : Pos, |trkA2_w φ a Q y| ≤ b := by
  obtain ⟨C, R, hC0, hRpos, hdec⟩ := trkA2_w_decay hφ ha hQ hQs
  have hcont : Continuous (trkA2_w φ a Q) := trkA2_w_continuous hφ hQ hQs
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : Pos) R).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max (max C₁ 0) (C * R ^ (-(2 : ℝ))), ?_, ?_⟩
  · have hCR : 0 ≤ C * R ^ (-(2 : ℝ)) :=
      mul_nonneg hC0 (Real.rpow_nonneg hRpos.le _)
    positivity
  · intro y
    by_cases hy : y ∈ closedBall (0 : Pos) R
    · have h1 := hC₁ y hy
      calc |trkA2_w φ a Q y| = ‖trkA2_w φ a Q y‖ := (Real.norm_eq_abs _).symm
        _ ≤ C₁ := h1
        _ ≤ max C₁ 0 := le_max_left _ _
        _ ≤ max (max C₁ 0) (C * R ^ (-(2 : ℝ))) := le_max_left _ _
    · have hyn : R ≤ ‖y‖ := by
        have hgt : R < ‖y‖ := by
          by_contra hle
          apply hy
          simp only [mem_closedBall, dist_zero_right]
          linarith
        linarith
      have hdec' := hdec y hyn
      have hpow : ‖y‖ ^ (-(2 : ℝ)) ≤ R ^ (-(2 : ℝ)) := by
        exact Real.rpow_le_rpow_of_nonpos hRpos hyn (by norm_num)
      calc |trkA2_w φ a Q y| ≤ C * ‖y‖ ^ (-(2 : ℝ)) := hdec'
        _ ≤ C * R ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_left hpow hC0
        _ ≤ max (max C₁ 0) (C * R ^ (-(2 : ℝ))) := le_max_right _ _
end VPFPChaos.Tracking.A3

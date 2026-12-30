module

public import RieszChaos.ProofsB.E3Grad.M5LogBoundsMid

public import RieszChaos.ProofsB.E3Grad.M5ShellMain
public import RieszChaos.ProofsB.TailLocalization
public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.ProofsB.SoftVlasovFrameCore
public import Mathlib.MeasureTheory.Group.Integral
public import RieszChaos.ProofsB.E3.SchurAux

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

set_option maxHeartbeats 790000 in
lemma rkFieldDeriv_log_bound (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ), 0 < d → d < 1 →
      ∀ (t : ℝ), t ∈ softTimeInterval T0 → ∀ x : Pos,
        ‖rkFieldDeriv 2 χ d f t x‖ ≤ C * (1 + Real.log (1 / d)) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨R, hR0, hRbd⟩ := soft_exists_spatialDensity_bound hf
  obtain ⟨D, hD0, hD⟩ := m4_regKernel_fderiv_bound_exp (χ := χ) hχ
  obtain ⟨Cinv, hCinv0, hCinv⟩ := regKernel_fderiv_inv_cube_le (χ := χ) hχ
  let C : ℝ := R * (D * (4 * Real.pi / 3)) + R * Cinv * (4 * Real.pi) + Cinv
  have hC0 : 0 ≤ C := by
    have : 0 ≤ Real.pi := Real.pi_pos.le
    dsimp only [C]
    positivity
  refine ⟨C, hC0, fun d hd0 hd1 t ht x => ?_⟩
  have hlogd0 : 0 ≤ Real.log (1 / d) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hd0]; linarith
  have h1log0 : 0 ≤ 1 + Real.log (1 / d) := by linarith
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    ecm1_spatialDensity_integrable hf ht
  have hρnn : ∀ y : Pos, 0 ≤ spatialDensity f t y := fun y =>
    ecm1_spatialDensity_nonneg hf ht y
  have hρmass : ∫ y : Pos, spatialDensity f t y = 1 :=
    ecm1_spatialDensity_integral hf hframe hT0 ht
  have hr_cont : Continuous (fun y : Pos => ‖x - y‖) :=
    continuous_norm.comp (continuous_const.sub continuous_id)
  let A0 : Set Pos := {y : Pos | ‖x - y‖ ≤ d}
  let A1 : Set Pos := {y : Pos | d ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 1}
  let A2 : Set Pos := {y : Pos | 1 < ‖x - y‖}
  have hA0meas : MeasurableSet A0 := hr_cont.measurable measurableSet_Iic
  have hA1meas : MeasurableSet A1 :=
    (hr_cont.measurable measurableSet_Ici).inter (hr_cont.measurable measurableSet_Iic)
  have hA2meas : MeasurableSet A2 := hr_cont.measurable measurableSet_Ioi
  have hA0_eq_ball : A0 = Metric.closedBall x d := by
    ext y
    simp [A0, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hA0vol : (volume : Measure Pos) A0 ≠ ⊤ := by
    rw [hA0_eq_ball]; exact volume_closedBall_ne_top_pos x hd0.le
  have hA1_sub : A1 ⊆ Metric.closedBall x 1 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hy.2
  have hA1vol : (volume : Measure Pos) A1 ≠ ⊤ := by
    refine ne_top_of_le_ne_top (volume_closedBall_ne_top_pos x (by norm_num : (0:ℝ) ≤ 1)) ?_
    exact measure_mono hA1_sub
  let G0 : Pos → ℝ := A0.indicator (fun _ => R * (D / d ^ 3))
  let G1 : Pos → ℝ := A1.indicator (fun y => R * Cinv * ‖x - y‖ ^ (-3 : ℝ))
  let G2 : Pos → ℝ := A2.indicator (fun y => Cinv * spatialDensity f t y)
  have hG0int : Integrable G0 volume := by
    dsimp only [G0]
    rw [integrable_indicator_iff hA0meas]
    haveI : IsFiniteMeasure (volume.restrict A0) := isFiniteMeasure_restrict.mpr hA0vol
    exact integrable_const _
  have hG1intOn : IntegrableOn (fun y : Pos => R * Cinv * ‖x - y‖ ^ (-3 : ℝ)) A1 volume := by
    haveI : IsFiniteMeasure (volume.restrict A1) := isFiniteMeasure_restrict.mpr hA1vol
    have hcont : ContinuousOn (fun y : Pos => R * Cinv * ‖x - y‖ ^ (-3 : ℝ)) A1 := by
      have hpow : ContinuousOn (fun y : Pos => ‖x - y‖ ^ (-3 : ℝ)) A1 := by
        refine (hr_cont.continuousOn).rpow_const ?_
        intro y hy
        left
        exact ne_of_gt (lt_of_lt_of_le hd0 hy.1)
      exact continuousOn_const.mul hpow
    refine Integrable.of_bound (hcont.aestronglyMeasurable hA1meas)
      (R * Cinv * d ^ (-3 : ℝ)) ?_
    filter_upwards [ae_restrict_mem hA1meas] with y hy
    have hypos : 0 < ‖x - y‖ := lt_of_lt_of_le hd0 hy.1
    have hle : ‖x - y‖ ^ (-3 : ℝ) ≤ d ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hd0 hy.1 (by norm_num)
    have hfactor0 : 0 ≤ R * Cinv := mul_nonneg hR0 hCinv0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hfactor0 (Real.rpow_nonneg hypos.le _))]
    exact mul_le_mul_of_nonneg_left hle hfactor0
  have hG1int : Integrable G1 volume := by
    dsimp only [G1]
    exact (integrable_indicator_iff hA1meas).mpr hG1intOn
  have hG2int : Integrable G2 volume := by
    dsimp only [G2]
    exact (hρI.const_mul Cinv).indicator hA2meas
  have hGint : Integrable (fun y : Pos => G0 y + G1 y + G2 y) volume := by
    exact (hG0int.add hG1int).add hG2int
  -- pointwise majorant
  have hpt : ∀ᵐ y : Pos ∂(volume : Measure Pos),
      ‖spatialDensity f t y • fderiv ℝ (regularisedKernel 2 χ d) (x - y)‖ ≤
        G0 y + G1 y + G2 y := by
    filter_upwards with y
    have hr_nonneg : 0 ≤ ‖x - y‖ := norm_nonneg _
    have hsmul : ‖spatialDensity f t y • fderiv ℝ (regularisedKernel 2 χ d) (x - y)‖ =
        spatialDensity f t y * ‖fderiv ℝ (regularisedKernel 2 χ d) (x - y)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρnn y)]
    rw [hsmul]
    have hρleR : spatialDensity f t y ≤ R := by
      have h := hRbd t ht y
      rw [abs_of_nonneg (hρnn y)] at h
      exact h
    have hG1nn : 0 ≤ G1 y := by
      dsimp only [G1]
      by_cases hy : y ∈ A1
      · rw [Set.indicator_of_mem hy]
        positivity
      · rw [Set.indicator_of_notMem hy]
    have hG2nn : 0 ≤ G2 y := by
      dsimp only [G2]
      by_cases hy : y ∈ A2
      · rw [Set.indicator_of_mem hy]
        exact mul_nonneg hCinv0 (hρnn y)
      · rw [Set.indicator_of_notMem hy]
    by_cases h0 : ‖x - y‖ ≤ d
    · have hyA0 : y ∈ A0 := h0
      have hb := hD d hd0 (x - y)
      have hG0eq : G0 y = R * (D / d ^ 3) := by
        dsimp only [G0]; rw [Set.indicator_of_mem hyA0]
      have hstep : spatialDensity f t y * ‖fderiv ℝ (regularisedKernel 2 χ d) (x - y)‖ ≤
          R * (D / d ^ 3) := by
        have hDnn : 0 ≤ D / d ^ 3 := by positivity
        exact mul_le_mul hρleR hb (norm_nonneg _) hR0
      calc spatialDensity f t y * ‖fderiv ℝ (regularisedKernel 2 χ d) (x - y)‖
          ≤ G0 y := by rw [hG0eq]; exact hstep
        _ ≤ G0 y + G1 y + G2 y := by
            have := add_nonneg hG1nn hG2nn
            linarith
    · by_cases h1 : ‖x - y‖ ≤ 1
      · have hyA1 : y ∈ A1 := ⟨le_of_not_ge h0, h1⟩
        have hb := hCinv d hd0 (x - y) (le_of_not_ge h0)
        have hG1eq : G1 y = R * Cinv * ‖x - y‖ ^ (-3 : ℝ) := by
          dsimp only [G1]; rw [Set.indicator_of_mem hyA1]
        have hstep : spatialDensity f t y * ‖fderiv ℝ (regularisedKernel 2 χ d) (x - y)‖ ≤
            R * Cinv * ‖x - y‖ ^ (-3 : ℝ) := by
          have hpow0 : 0 ≤ ‖x - y‖ ^ (-3 : ℝ) := Real.rpow_nonneg hr_nonneg _
          have h1' := mul_le_mul hρleR hb (norm_nonneg _) hR0
          calc spatialDensity f t y * ‖fderiv ℝ (regularisedKernel 2 χ d) (x - y)‖
              ≤ R * (Cinv * ‖x - y‖ ^ (-3 : ℝ)) := h1'
            _ = R * Cinv * ‖x - y‖ ^ (-3 : ℝ) := by ring
        calc spatialDensity f t y * ‖fderiv ℝ (regularisedKernel 2 χ d) (x - y)‖
            ≤ G1 y := by rw [hG1eq]; exact hstep
          _ ≤ G0 y + G1 y + G2 y := by
              have hG0nn : 0 ≤ G0 y := by
                dsimp only [G0]
                by_cases hy : y ∈ A0
                · rw [Set.indicator_of_mem hy]; positivity
                · rw [Set.indicator_of_notMem hy]
              have := add_nonneg hG0nn hG2nn
              linarith
      · have hyA2 : y ∈ A2 := lt_of_not_ge h1
        have hxpos : 0 < ‖x - y‖ := by linarith
        have hxd : d ≤ ‖x - y‖ := by
          have := lt_of_not_ge h1
          linarith
        have hb := hCinv d hd0 (x - y) hxd
        have hpowle : ‖x - y‖ ^ (-3 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt (lt_of_not_ge h1)) (by norm_num)
        have hG2eq : G2 y = Cinv * spatialDensity f t y := by
          dsimp only [G2]; rw [Set.indicator_of_mem hyA2]
        have hstep : spatialDensity f t y * ‖fderiv ℝ (regularisedKernel 2 χ d) (x - y)‖ ≤
            Cinv * spatialDensity f t y := by
          have h1' : spatialDensity f t y * ‖fderiv ℝ (regularisedKernel 2 χ d) (x - y)‖ ≤
              spatialDensity f t y * (Cinv * ‖x - y‖ ^ (-3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hb (hρnn y)
          calc spatialDensity f t y * ‖fderiv ℝ (regularisedKernel 2 χ d) (x - y)‖
              ≤ spatialDensity f t y * (Cinv * ‖x - y‖ ^ (-3 : ℝ)) := h1'
            _ ≤ spatialDensity f t y * (Cinv * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpowle hCinv0) (hρnn y)
            _ = Cinv * spatialDensity f t y := by ring
        calc spatialDensity f t y * ‖fderiv ℝ (regularisedKernel 2 χ d) (x - y)‖
            ≤ G2 y := by rw [hG2eq]; exact hstep
          _ ≤ G0 y + G1 y + G2 y := by
              have hG0nn : 0 ≤ G0 y := by
                dsimp only [G0]
                by_cases hy : y ∈ A0
                · rw [Set.indicator_of_mem hy]; positivity
                · rw [Set.indicator_of_notMem hy]
              have := add_nonneg hG0nn hG1nn
              linarith
  have hnorm_int : ‖rkFieldDeriv 2 χ d f t x‖ ≤
      ∫ y : Pos, (G0 y + G1 y + G2 y) ∂(volume : Measure Pos) := by
    have hint := norm_integral_le_of_norm_le (μ := (volume : Measure Pos))
      (f := fun y : Pos => spatialDensity f t y •
        fderiv ℝ (regularisedKernel 2 χ d) (x - y))
      (g := fun y : Pos => G0 y + G1 y + G2 y) hGint hpt
    simpa [rkFieldDeriv] using hint
  -- evaluate the integrals
  have hInt_split : ∫ y : Pos, (G0 y + G1 y + G2 y) ∂(volume : Measure Pos) =
      (∫ y : Pos, G0 y ∂volume) + (∫ y : Pos, G1 y ∂volume) +
        (∫ y : Pos, G2 y ∂volume) := by
    have h01 : Integrable (fun y : Pos => G0 y + G1 y) volume := hG0int.add hG1int
    have h1 := integral_add h01 hG2int
    have h2 := integral_add hG0int hG1int
    rw [show (fun y : Pos => G0 y + G1 y + G2 y) = fun y : Pos => (fun y => G0 y + G1 y) y + G2 y from rfl]
    rw [h1, h2]
  have hInt0 : ∫ y : Pos, G0 y ∂(volume : Measure Pos) =
      R * (D / d ^ 3) * (4 * Real.pi / 3 * d ^ 3) := by
    dsimp only [G0]
    rw [integral_indicator hA0meas, setIntegral_const, smul_eq_mul]
    rw [hA0_eq_ball, volume_real_closedBall_pos x hd0.le]
    ring
  have hAnnInt : ∫ y : Pos in A1, ‖x - y‖ ^ (-3 : ℝ) = 4 * Real.pi * Real.log (1 / d) := by
    rw [← integral_indicator hA1meas]
    exact integral_annulus_shifted_inv_cube hd0 hd1
  have hInt1 : ∫ y : Pos, G1 y ∂(volume : Measure Pos) =
      R * Cinv * (4 * Real.pi * Real.log (1 / d)) := by
    dsimp only [G1]
    rw [integral_indicator hA1meas, integral_const_mul, hAnnInt]
  have hInt2_le : ∫ y : Pos, G2 y ∂(volume : Measure Pos) ≤ Cinv := by
    dsimp only [G2]
    rw [integral_indicator hA2meas]
    have hle := setIntegral_le_integral (μ := (volume : Measure Pos)) (s := A2) hρI
      (Filter.Eventually.of_forall fun y => hρnn y)
    have hscaled : ∫ y : Pos in A2, Cinv * spatialDensity f t y ∂volume ≤
        Cinv * ∫ y : Pos in A2, spatialDensity f t y ∂volume := by
      rw [integral_const_mul]
    calc ∫ y : Pos in A2, Cinv * spatialDensity f t y ∂volume
        ≤ Cinv * ∫ y : Pos in A2, spatialDensity f t y ∂volume := hscaled
      _ ≤ Cinv * ∫ y : Pos, spatialDensity f t y ∂volume := by gcongr
      _ = Cinv := by rw [hρmass, mul_one]
  have hG0_value : R * (D / d ^ 3) * (4 * Real.pi / 3 * d ^ 3) =
      R * (D * (4 * Real.pi / 3)) := by
    field_simp [hd0.ne']
  have hreal_bound :
      R * (D / d ^ 3) * (4 * Real.pi / 3 * d ^ 3) +
        R * Cinv * (4 * Real.pi * Real.log (1 / d)) + Cinv ≤
        C * (1 + Real.log (1 / d)) := by
    rw [hG0_value]
    have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
    let a : ℝ := R * (D * (4 * Real.pi / 3))
    let b : ℝ := R * Cinv * (4 * Real.pi)
    have ha0 : 0 ≤ a := by dsimp only [a]; positivity
    have hb0 : 0 ≤ b := by dsimp only [b]; positivity
    have hCeq : C = a + b + Cinv := rfl
    rw [hCeq]
    have hL := hlogd0
    have hlat : R * Cinv * (4 * Real.pi * Real.log (1 / d)) = b * Real.log (1 / d) := by
      dsimp only [b]; ring
    rw [hlat]
    have hposterm : 0 ≤ (a + Cinv) * Real.log (1 / d) :=
      mul_nonneg (add_nonneg ha0 hCinv0) hL
    have hbterm : 0 ≤ b + (a + Cinv) * Real.log (1 / d) := add_nonneg hb0 hposterm
    calc a + b * Real.log (1 / d) + Cinv
        ≤ a + b * Real.log (1 / d) + Cinv +
            (b + (a + Cinv) * Real.log (1 / d)) := by linarith
      _ = (a + b + Cinv) * (1 + Real.log (1 / d)) := by ring
  calc ‖rkFieldDeriv 2 χ d f t x‖
      ≤ ∫ y : Pos, (G0 y + G1 y + G2 y) ∂(volume : Measure Pos) := hnorm_int
    _ = (∫ y : Pos, G0 y ∂volume) + (∫ y : Pos, G1 y ∂volume) +
          (∫ y : Pos, G2 y ∂volume) := hInt_split
    _ = R * (D / d ^ 3) * (4 * Real.pi / 3 * d ^ 3) +
          R * Cinv * (4 * Real.pi * Real.log (1 / d)) +
          (∫ y : Pos, G2 y ∂volume) := by rw [hInt0, hInt1]
    _ ≤ R * (D / d ^ 3) * (4 * Real.pi / 3 * d ^ 3) +
          R * Cinv * (4 * Real.pi * Real.log (1 / d)) + Cinv := by
        have := hInt2_le
        linarith
    _ ≤ C * (1 + Real.log (1 / d)) := hreal_bound

end RieszChaos.ProofsB.E3

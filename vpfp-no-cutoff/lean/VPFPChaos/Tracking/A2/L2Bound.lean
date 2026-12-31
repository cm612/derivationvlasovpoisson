module

public import VPFPChaos.Tracking.A2.L2IBP

/-!
# A2: the uniform `L²` second Riesz estimate

Combining the integration-by-parts identity with Cauchy–Schwarz and Young's inequality
gives `‖φ_a * DK * Q‖₂ ≤ 4π ‖Q‖₂`, uniformly in the mollification scale `a`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- The `L²` identity `∫ |u|² = 4π ∫ u · R`. -/
lemma trkA2_l2_integral_identity {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    (∫ y : Pos, ‖trkA2_DKQ φ a Q y‖ ^ (2 : ℝ)) =
      4 * Real.pi * ∫ y : Pos,
        inner ℝ (trkA2_DKQ φ a Q y) (trkA2_R φ a Q y) := by
  have h1 := trkA2_energy_eq_w_div_eq hφ ha hQ hQs
  have h1' : (∫ y : Pos, ‖trkA2_DKQ φ a Q y‖ ^ (2 : ℝ)) =
      4 * Real.pi * ∫ y : Pos, trkA2_w φ a Q y * trkA2_phiDivQ φ a Q y := by
    simpa [Real.rpow_two] using h1
  rw [h1', trkA2_w_phiDivQ_eq_inner hφ ha hQ hQs]

/-- Cauchy–Schwarz for the inner-product integral in `L²`. -/
lemma trkA2_inner_integral_le_sqrt {u R : Pos → Pos}
    (hu_c : Continuous u) (hR_c : Continuous R)
    (hu : Integrable (fun y : Pos => ‖u y‖ ^ (2 : ℝ)) (volume : Measure Pos))
    (hR : Integrable (fun y : Pos => ‖R y‖ ^ (2 : ℝ)) (volume : Measure Pos)) :
    (∫ y : Pos, inner ℝ (u y) (R y)) ≤
      Real.sqrt (∫ y : Pos, ‖u y‖ ^ (2 : ℝ)) *
        Real.sqrt (∫ y : Pos, ‖R y‖ ^ (2 : ℝ)) := by
  have hu_sq : Integrable (fun y : Pos => ‖u y‖ ^ 2) := by
    simpa [Real.rpow_two] using hu
  have hR_sq : Integrable (fun y : Pos => ‖R y‖ ^ 2) := by
    simpa [Real.rpow_two] using hR
  have hnorm_int : Integrable (fun y : Pos => ‖u y‖ * ‖R y‖) :=
    trkA2_integrable_mul_of_sq (hu_c.norm.aestronglyMeasurable)
      (hR_c.norm.aestronglyMeasurable) hu_sq hR_sq
  have hinner_cont : Continuous (fun y : Pos => inner ℝ (u y) (R y)) :=
    hu_c.inner hR_c
  have hinner_int : Integrable (fun y : Pos => inner ℝ (u y) (R y)) := by
    refine hnorm_int.mono' hinner_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u y) (R y)
  have hpoint : (fun y : Pos => inner ℝ (u y) (R y)) ≤
      fun y : Pos => ‖u y‖ * ‖R y‖ := fun y => real_inner_le_norm _ _
  have hstep1 : (∫ y : Pos, inner ℝ (u y) (R y)) ≤
      ∫ y : Pos, ‖u y‖ * ‖R y‖ := integral_mono hinner_int hnorm_int hpoint
  have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := by norm_num
  have hmem_u : MemLp u (ENNReal.ofReal 2) (volume : Measure Pos) := by
    rw [htwo]
    exact (memLp_two_iff_integrable_sq_norm hu_c.aestronglyMeasurable).mpr hu_sq
  have hmem_R : MemLp R (ENNReal.ofReal 2) (volume : Measure Pos) := by
    rw [htwo]
    exact (memLp_two_iff_integrable_sq_norm hR_c.aestronglyMeasurable).mpr hR_sq
  have hpq : (2 : ℝ).HolderConjugate (2 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure Pos))
    (f := u) (g := R) (p := 2) (q := 2) hpq hmem_u hmem_R
  have hpow : ∀ y : Pos, ‖u y‖ ^ (2 : ℝ) = ‖u y‖ ^ 2 := fun y =>
    Real.rpow_two (‖u y‖)
  have hpowR : ∀ y : Pos, ‖R y‖ ^ (2 : ℝ) = ‖R y‖ ^ 2 := fun y =>
    Real.rpow_two (‖R y‖)
  simp_rw [hpow, hpowR] at hholder
  have hholder' : (∫ y : Pos, ‖u y‖ * ‖R y‖) ≤
      Real.sqrt (∫ y : Pos, ‖u y‖ ^ (2 : ℝ)) *
        Real.sqrt (∫ y : Pos, ‖R y‖ ^ (2 : ℝ)) := by
    simpa [Real.sqrt_eq_rpow] using hholder
  exact hstep1.trans hholder'

/-- The real-square-root form of the uniform `L²` bound. -/
theorem trkA2_l2_sqrt_bound {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    Real.sqrt (∫ y : Pos, ‖trkA2_DKQ φ a Q y‖ ^ (2 : ℝ)) ≤
      4 * Real.pi *
        Real.sqrt (∫ y : Pos, ‖Q y‖ ^ (2 : ℝ)) := by
  let u : Pos → Pos := trkA2_DKQ φ a Q
  let R : Pos → Pos := trkA2_R φ a Q
  let IU : ℝ := ∫ y : Pos, ‖u y‖ ^ (2 : ℝ)
  let IR : ℝ := ∫ y : Pos, ‖R y‖ ^ (2 : ℝ)
  let IQ : ℝ := ∫ y : Pos, ‖Q y‖ ^ (2 : ℝ)
  have hU_sq_int : Integrable (fun y : Pos => ‖u y‖ ^ 2) :=
    trkA2_DKQ_integrable_sq hφ ha hQ hQs
  have hR_sq_int : Integrable (fun y : Pos => ‖R y‖ ^ 2) :=
    trkA2_integrable_norm_sq_of_cont_compact (trkA2_R_continuous hφ hQ hQs)
      (trkA2_R_hasCompactSupport hφ ha hQs)
  have hQ_sq_int : Integrable (fun y : Pos => ‖Q y‖ ^ 2) :=
    trkA2_integrable_norm_sq_of_cont_compact hQ.continuous hQs
  have hU_int : Integrable (fun y : Pos => ‖u y‖ ^ (2 : ℝ)) := by
    simpa [Real.rpow_two] using hU_sq_int
  have hR_int : Integrable (fun y : Pos => ‖R y‖ ^ (2 : ℝ)) := by
    simpa [Real.rpow_two] using hR_sq_int
  have hQ_int : Integrable (fun y : Pos => ‖Q y‖ ^ (2 : ℝ)) := by
    simpa [Real.rpow_two] using hQ_sq_int
  have hU_cont : Continuous u := trkA2_DKQ_continuous hφ ha hQ hQs
  have hR_cont : Continuous R := trkA2_R_continuous hφ hQ hQs
  have hidentity : IU = 4 * Real.pi * ∫ y : Pos, inner ℝ (u y) (R y) :=
    trkA2_l2_integral_identity hφ ha hQ hQs
  have hCS : (∫ y : Pos, inner ℝ (u y) (R y)) ≤
      Real.sqrt IU * Real.sqrt IR :=
    trkA2_inner_integral_le_sqrt hU_cont hR_cont hU_int hR_int
  have hY : IR ≤ IQ := by
    have h := trkA2_R_energy_le hφ ha hQ hQs
    simpa [IR, IQ, R, Real.rpow_two] using h
  have hsqrtY : Real.sqrt IR ≤ Real.sqrt IQ := Real.sqrt_le_sqrt hY
  have hCS' : (∫ y : Pos, inner ℝ (u y) (R y)) ≤
      Real.sqrt IU * Real.sqrt IQ := by
    refine hCS.trans ?_
    exact mul_le_mul_of_nonneg_left hsqrtY (Real.sqrt_nonneg _)
  have hmain : IU ≤ 4 * Real.pi * (Real.sqrt IU * Real.sqrt IQ) := by
    calc IU = 4 * Real.pi * ∫ y : Pos, inner ℝ (u y) (R y) := hidentity
      _ ≤ 4 * Real.pi * (Real.sqrt IU * Real.sqrt IQ) :=
          mul_le_mul_of_nonneg_left hCS' (by positivity)
  have hIU_nonneg : 0 ≤ IU :=
    integral_nonneg (fun y => Real.rpow_nonneg (norm_nonneg (u y)) 2)
  have hIU_sq : (Real.sqrt IU) ^ 2 = IU := Real.sq_sqrt hIU_nonneg
  have hS_nonneg : 0 ≤ Real.sqrt IU := Real.sqrt_nonneg _
  have hT_nonneg : 0 ≤ Real.sqrt IQ := Real.sqrt_nonneg _
  have hpi_nonneg : 0 ≤ 4 * Real.pi := by positivity
  have hfinal : Real.sqrt IU ≤ 4 * Real.pi * Real.sqrt IQ := by
    by_cases hSzero : Real.sqrt IU = 0
    · rw [hSzero]
      exact mul_nonneg hpi_nonneg hT_nonneg
    · have hSpos : 0 < Real.sqrt IU := lt_of_le_of_ne hS_nonneg (Ne.symm hSzero)
      have hmain2 : Real.sqrt IU * Real.sqrt IU ≤
          (4 * Real.pi * Real.sqrt IQ) * Real.sqrt IU := by
        calc Real.sqrt IU * Real.sqrt IU = IU := by
              rw [← pow_two, hIU_sq]
          _ ≤ 4 * Real.pi * (Real.sqrt IU * Real.sqrt IQ) := hmain
          _ = (4 * Real.pi * Real.sqrt IQ) * Real.sqrt IU := by ring
      exact le_of_mul_le_mul_right hmain2 hSpos
  simpa [IU, IQ, u] using hfinal

/-- Conversion of `trkA2_lp 2` into `ENNReal.ofReal` of the real `L²` integral. -/
lemma trkA2_lp_two_eq_ofReal_sqrt {F : Pos → Pos}
    (hint : Integrable (fun y : Pos => ‖F y‖ ^ (2 : ℝ)) (volume : Measure Pos)) :
    trkA2_lp 2 F = ENNReal.ofReal (Real.sqrt (∫ y : Pos, ‖F y‖ ^ (2 : ℝ))) := by
  unfold trkA2_lp
  have hlin : (∫⁻ y : Pos, ENNReal.ofReal (‖F y‖ ^ (2 : ℝ))) =
      ENNReal.ofReal (∫ y : Pos, ‖F y‖ ^ (2 : ℝ)) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) 2)).symm
  rw [hlin]
  have hnonneg : 0 ≤ ∫ y : Pos, ‖F y‖ ^ (2 : ℝ) :=
    integral_nonneg (fun y => Real.rpow_nonneg (norm_nonneg _) 2)
  rw [ENNReal.ofReal_rpow_of_nonneg hnonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  exact (Real.sqrt_eq_rpow _).symm

/-- **Uniform `L²` second Riesz estimate** for smooth compactly supported `Q`:
`‖φ_a * DK * Q‖₂ ≤ 4π ‖Q‖₂`, with a constant independent of `a`. -/
theorem trkA2_l2_bound_smooth {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    trkA2_lp 2 (trkA2_DKQ φ a Q) ≤
      ENNReal.ofReal (4 * Real.pi) * trkA2_lp 2 Q := by
  have hU_int : Integrable (fun y : Pos => ‖trkA2_DKQ φ a Q y‖ ^ (2 : ℝ)) := by
    simpa [Real.rpow_two] using trkA2_DKQ_integrable_sq hφ ha hQ hQs
  have hQ_int : Integrable (fun y : Pos => ‖Q y‖ ^ (2 : ℝ)) := by
    simpa [Real.rpow_two] using
      trkA2_integrable_norm_sq_of_cont_compact hQ.continuous hQs
  have hU_lp := trkA2_lp_two_eq_ofReal_sqrt hU_int
  have hQ_lp := trkA2_lp_two_eq_ofReal_sqrt hQ_int
  have hsqrt := trkA2_l2_sqrt_bound hφ ha hQ hQs
  rw [hU_lp, hQ_lp]
  have hmono : ENNReal.ofReal (Real.sqrt (∫ y : Pos, ‖trkA2_DKQ φ a Q y‖ ^ (2 : ℝ))) ≤
      ENNReal.ofReal (4 * Real.pi *
        Real.sqrt (∫ y : Pos, ‖Q y‖ ^ (2 : ℝ))) :=
    ENNReal.ofReal_le_ofReal hsqrt
  refine hmono.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity)]

/-- Uniform `L²` estimate in the `C r` form used by the frozen interface: for `r = 2`,
the constant is `2π` times `r`. -/
theorem trkA2_l2_bound_smooth_Cr {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    trkA2_lp 2 (trkA2_DKQ φ a Q) ≤
      ENNReal.ofReal (2 * Real.pi * 2) * trkA2_lp 2 Q := by
  have h := trkA2_l2_bound_smooth hφ ha hQ hQs
  convert h using 2
  ring_nf

end VPFPChaos.Tracking.A2

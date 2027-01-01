module

public import VPFPChaos.Tracking.Interface.R3
public import VPFPChaos.Tracking.R1.Basic
public import VPFPChaos.Tracking.R1.ConvBound
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import VPFPChaos.Tracking.A1.Mollifier
public import VPFPChaos.Tracking.A1.FieldTools
public import VPFPChaos.Tracking.A2.RieszIdent
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Block R3: elementary integrability and ball bounds for the Coulomb kernel

Uniform bounds for `∫ ‖kC (w - z)‖` over balls and the resulting
Fubini integrability of the mollified kernel.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R3

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A2
open VPFPChaos.Tracking.R1

/-- Uniform ball bound: for every `w` and `R > 0`,
`∫_{ball 0 R} |w - z|⁻² dz ≤ 12π R`. -/
lemma trkR3_kC_ball_integral_bound {R : ℝ} (hR : 0 < R) (w : Pos) :
    ∫ z in Metric.ball (0 : Pos) R, ‖kC (w - z)‖ ≤ 12 * Real.pi * R := by
  have hsymm : ∀ z : Pos, ‖kC (w - z)‖ = ‖kC (z - w)‖ := by
    intro z
    rw [trkA2_kC_norm, trkA2_kC_norm, norm_sub_rev]
  have hcongr : ∫ z in Metric.ball (0 : Pos) R, ‖kC (w - z)‖ =
      ∫ z in Metric.ball (0 : Pos) R, ‖kC (z - w)‖ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => hsymm z)
  rw [hcongr]
  have hbase : IntegrableOn (fun z : Pos => ‖kC (z - w)‖) (Metric.ball (0 : Pos) R) := by
    have h := trkA2_integrableOn_kC_ball hR w
    refine h.congr_fun (fun x _ => ?_) measurableSet_ball
    exact hsymm x
  by_cases hw : ‖w‖ ≤ 2 * R
  · have hsub : Metric.ball (0 : Pos) R ⊆ Metric.ball w (3 * R) := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hz' : ‖z‖ < R := by simpa using hz
      calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
        _ < R + 2 * R := by linarith
        _ = 3 * R := by ring
    have hbig : IntegrableOn (fun z : Pos => ‖kC (z - w)‖) (Metric.ball w (3 * R)) :=
      trkA2_integrableOn_kC_ball_center (3 * R) (by positivity) w
    have hmono : ∫ z in Metric.ball (0 : Pos) R, ‖kC (z - w)‖ ≤
        ∫ z in Metric.ball w (3 * R), ‖kC (z - w)‖ := by
      refine setIntegral_mono_set hbig (Filter.Eventually.of_forall fun z => norm_nonneg _) ?_
      exact Filter.Eventually.of_forall (fun z hz => hsub hz)
    have hval : ∫ z in Metric.ball w (3 * R), ‖kC (z - w)‖ = 4 * Real.pi * (3 * R) :=
      trkA2_integral_kC_ball_center (3 * R) (by positivity) w
    calc ∫ z in Metric.ball (0 : Pos) R, ‖kC (z - w)‖
        ≤ ∫ z in Metric.ball w (3 * R), ‖kC (z - w)‖ := hmono
      _ = 4 * Real.pi * (3 * R) := hval
      _ = 12 * Real.pi * R := by ring
  · push_neg at hw
    have hpoint : ∀ z ∈ Metric.ball (0 : Pos) R, ‖kC (z - w)‖ ≤ R ^ (-(2 : ℝ)) := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz' : ‖z‖ < R := by simpa using hz
      have hle : R ≤ ‖z - w‖ := by
        have h1 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
          have := norm_add_le (w - z) z
          simpa [sub_add_cancel] using this
        rw [norm_sub_rev] at h1
        linarith
      have hnorm : ‖kC (z - w)‖ = ‖z - w‖ ^ (-(2 : ℝ)) := trkA2_kC_norm (z - w)
      rw [hnorm]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hle (by norm_num : (-(2 : ℝ)) ≤ 0)
    have hconst : IntegrableOn (fun _ : Pos => R ^ (-(2 : ℝ))) (Metric.ball (0 : Pos) R) :=
      integrableOn_const (by
        rw [EuclideanSpace.volume_ball_fin_three]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top)
    have hmono : ∫ z in Metric.ball (0 : Pos) R, ‖kC (z - w)‖ ≤
        ∫ _ in Metric.ball (0 : Pos) R, R ^ (-(2 : ℝ)) := by
      refine setIntegral_mono_on hbase hconst measurableSet_ball ?_
      exact hpoint
    have hvol : (volume (Metric.ball (0 : Pos) R)).toReal = Real.pi * 4 / 3 * R ^ 3 := by
      rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (by positivity)]
      ring
    have hval : ∫ _ in Metric.ball (0 : Pos) R, R ^ (-(2 : ℝ)) =
        R ^ (-(2 : ℝ)) * (Real.pi * 4 / 3 * R ^ 3) := by
      rw [setIntegral_const, Measure.real, hvol, smul_eq_mul]
      ring
    rw [hval] at hmono
    have hbound : R ^ (-(2 : ℝ)) * (Real.pi * 4 / 3 * R ^ 3) ≤ 12 * Real.pi * R := by
      rw [Real.rpow_neg hR.le]
      have h2 : (R ^ (2 : ℝ))⁻¹ * (Real.pi * 4 / 3 * R ^ 3) = Real.pi * 4 / 3 * R := by
        rw [Real.rpow_two]
        field_simp [hR.ne']
      calc (R ^ (2 : ℝ))⁻¹ * (Real.pi * 4 / 3 * R ^ 3)
          = Real.pi * 4 / 3 * R := h2
        _ ≤ 12 * Real.pi * R := by nlinarith [Real.pi_pos, hR.le]
    exact le_trans hmono hbound


/-- The extended-integral version of the uniform ball bound. -/
lemma trkR3_kC_ball_lintegral_bound {R : ℝ} (hR : 0 < R) (w : Pos) :
    ∫⁻ z in Metric.ball (0 : Pos) R, ENNReal.ofReal ‖kC (w - z)‖ ≤
      ENNReal.ofReal (12 * Real.pi * R) := by
  have hInt : IntegrableOn (fun z : Pos => ‖kC (w - z)‖) (Metric.ball (0 : Pos) R) :=
    trkA2_integrableOn_kC_ball hR w
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall (fun z => norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (trkR3_kC_ball_integral_bound hR w)

/-- Integrability of the product kernel `φ_a(z) kC (x - y - z)` for any
probability measure `ρ` in the first variable. -/
lemma trkR3_kernel_integrable {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {ρ : Measure Pos} [IsProbabilityMeasure ρ] {a : ℝ} (ha : 0 < a) (x : Pos) :
    Integrable (Function.uncurry fun (y z : Pos) =>
        trkR1Mollify φ a z • kC ((x - y) - z)) (ρ.prod (volume : Measure Pos)) := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  obtain ⟨B, hBpos, hB⟩ := trkR1_mollifier_bound hφ
  have hψ_cont : Continuous (fun z : Pos => trkR1Mollify φ a z) := by
    simpa [trkR1_mollify_eq_phiA] using (trkA1_phiA_contDiff hA1 a).continuous
  have hψ_meas : Measurable (fun z : Pos => trkR1Mollify φ a z) := hψ_cont.measurable
  have hk_meas : Measurable (fun p : Pos × Pos => kC ((x - p.1) - p.2)) :=
    trkA1_measurable_kC.comp ((measurable_const.sub measurable_fst).sub measurable_snd)
  have hf_meas : Measurable (fun p : Pos × Pos =>
      trkR1Mollify φ a p.2 • kC ((x - p.1) - p.2)) :=
    (hψ_meas.comp measurable_snd).smul hk_meas
  have hψ_nn : ∀ z : Pos, 0 ≤ trkR1Mollify φ a z := by
    intro z
    rw [trkR1_mollify_eq_phiA]
    exact trkA1_phiA_nonneg hA1 ha z
  have hψ_supp : ∀ z : Pos, trkR1Mollify φ a z ≠ 0 → ‖z‖ ≤ a / 2 := by
    intro z hz
    rw [trkR1_mollify_eq_phiA] at hz
    exact trkA1_phiA_support hA1 ha hz
  have hψ_le : ∀ z : Pos, trkR1Mollify φ a z ≤ B * (a ^ 3)⁻¹ := by
    intro z
    unfold trkR1Mollify
    have hcoef : 0 ≤ (a ^ 3)⁻¹ := by positivity
    calc (a ^ 3)⁻¹ * φ (a⁻¹ • z) ≤ (a ^ 3)⁻¹ * B :=
          mul_le_mul_of_nonneg_left (hB _) hcoef
      _ = B * (a ^ 3)⁻¹ := by ring
  let K : ℝ := B * (a ^ 3)⁻¹ * (12 * Real.pi * a)
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hnn_meas : Measurable (fun p : Pos × Pos =>
      ENNReal.ofReal ‖trkR1Mollify φ a p.2 • kC ((x - p.1) - p.2)‖) :=
    ENNReal.continuous_ofReal.measurable.comp hf_meas.norm
  change ∫⁻ p : Pos × Pos,
      ENNReal.ofReal ‖trkR1Mollify φ a p.2 • kC ((x - p.1) - p.2)‖ ∂ρ.prod volume < ⊤
  rw [lintegral_prod
    (fun p : Pos × Pos => ENNReal.ofReal ‖trkR1Mollify φ a p.2 • kC ((x - p.1) - p.2)‖)
    hnn_meas.aemeasurable]
  have hinner : ∀ y : Pos, ∫⁻ z : Pos,
      ENNReal.ofReal ‖trkR1Mollify φ a z • kC ((x - y) - z)‖ ≤ ENNReal.ofReal K := by
    intro y
    let w : Pos := x - y
    let g : Pos → ℝ≥0∞ := fun z => ENNReal.ofReal ‖kC (w - z)‖
    have hg_meas : Measurable g := by
      have h : Measurable (fun z : Pos => kC (w - z)) :=
        trkA1_measurable_kC.comp (measurable_const.sub measurable_id)
      exact ENNReal.continuous_ofReal.measurable.comp h.norm
    let F : Pos → ℝ≥0∞ := fun z =>
      ENNReal.ofReal ‖trkR1Mollify φ a z • kC ((x - y) - z)‖
    have hball : ∫⁻ z : Pos, F z = ∫⁻ z in Metric.ball (0 : Pos) a, F z := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ Metric.ball (0 : Pos) a
      · simp [Set.indicator_of_mem hz]
      · have hz' : ¬ ‖z‖ < a := by
          simpa [Metric.mem_ball, dist_eq_norm, sub_zero] using hz
        have hψ0 : trkR1Mollify φ a z = 0 := by
          by_contra hne
          have hle := hψ_supp z hne
          linarith
        simp only [Set.indicator_of_notMem hz]
        simp [F, hψ0]
    rw [hball]
    have hpt : ∀ z ∈ Metric.ball (0 : Pos) a, F z ≤
        ENNReal.ofReal (B * (a ^ 3)⁻¹) * g z := by
      intro z _
      have hnorm : ‖trkR1Mollify φ a z • kC (w - z)‖ =
          trkR1Mollify φ a z * ‖kC (w - z)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_nn z)]
      dsimp [F, g]
      rw [hnorm]
      have hle : trkR1Mollify φ a z * ‖kC (w - z)‖ ≤
          (B * (a ^ 3)⁻¹) * ‖kC (w - z)‖ :=
        mul_le_mul_of_nonneg_right (hψ_le z) (norm_nonneg _)
      calc ENNReal.ofReal (trkR1Mollify φ a z * ‖kC (w - z)‖)
          ≤ ENNReal.ofReal ((B * (a ^ 3)⁻¹) * ‖kC (w - z)‖) :=
            ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal (B * (a ^ 3)⁻¹) * ENNReal.ofReal ‖kC (w - z)‖ :=
            ENNReal.ofReal_mul (by positivity)
    have hg2_meas : Measurable (fun z : Pos =>
        ENNReal.ofReal (B * (a ^ 3)⁻¹) * g z) :=
      measurable_const.mul hg_meas
    have hmono : ∫⁻ z in Metric.ball (0 : Pos) a, F z ≤
        ∫⁻ z in Metric.ball (0 : Pos) a,
          ENNReal.ofReal (B * (a ^ 3)⁻¹) * g z :=
      setLIntegral_mono hg2_meas hpt
    have hfactor : ∫⁻ z in Metric.ball (0 : Pos) a,
          ENNReal.ofReal (B * (a ^ 3)⁻¹) * g z =
        ENNReal.ofReal (B * (a ^ 3)⁻¹) *
          ∫⁻ z in Metric.ball (0 : Pos) a, g z := by
      rw [lintegral_const_mul _ hg_meas]
    have hg_bound : ∫⁻ z in Metric.ball (0 : Pos) a, g z ≤
        ENNReal.ofReal (12 * Real.pi * a) := by
      simpa [g] using trkR3_kC_ball_lintegral_bound ha w
    calc ∫⁻ z in Metric.ball (0 : Pos) a, F z
        ≤ ENNReal.ofReal (B * (a ^ 3)⁻¹) *
            ∫⁻ z in Metric.ball (0 : Pos) a, g z := by
          rw [← hfactor]; exact hmono
      _ ≤ ENNReal.ofReal (B * (a ^ 3)⁻¹) * ENNReal.ofReal (12 * Real.pi * a) :=
          mul_le_mul_of_nonneg_left hg_bound (by positivity)
      _ = ENNReal.ofReal K := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ y : Pos, (∫⁻ z : Pos,
        ENNReal.ofReal ‖trkR1Mollify φ a z • kC ((x - y) - z)‖) ∂ρ
      ≤ ∫⁻ _ : Pos, ENNReal.ofReal K ∂ρ := lintegral_mono hinner
    _ = ENNReal.ofReal K * ρ Set.univ := lintegral_const _
    _ = ENNReal.ofReal K := by rw [measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top




/-- Fubini identity for `K * φ_a * ρ`: the spatially mollified field against
any probability measure `ρ` is the `φ_a`-average of the Coulomb field of `ρ`. -/
lemma trkR3_convMeasure_eq_integral {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {ρ : Measure Pos} [IsProbabilityMeasure ρ] {a : ℝ} (ha : 0 < a) (x : Pos) :
    trkR1ConvMeasure (trkR1ConvK φ a) ρ x =
      ∫ z : Pos, trkR1Mollify φ a z •
        (∫ y : Pos, kC ((x - z) - y) ∂ρ) ∂volume := by
  have hInt : Integrable (Function.uncurry fun (y z : Pos) =>
      trkR1Mollify φ a z • kC ((x - y) - z)) (ρ.prod (volume : Measure Pos)) :=
    trkR3_kernel_integrable (φ := φ) hφ (ρ := ρ) ha x
  have hL : trkR1ConvMeasure (trkR1ConvK φ a) ρ x =
      ∫ y : Pos, ∫ z : Pos,
        trkR1Mollify φ a z • kC ((x - y) - z) ∂volume ∂ρ := rfl
  rw [hL]
  rw [integral_integral_swap (μ := ρ) (ν := (volume : Measure Pos))
    (f := fun (y z : Pos) => trkR1Mollify φ a z • kC ((x - y) - z)) hInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [integral_smul]
  have hfun : (fun y : Pos => kC ((x - y) - z)) = fun y => kC ((x - z) - y) := by
    funext y
    rw [sub_right_comm]
  rw [hfun]

end VPFPChaos.Tracking.R3

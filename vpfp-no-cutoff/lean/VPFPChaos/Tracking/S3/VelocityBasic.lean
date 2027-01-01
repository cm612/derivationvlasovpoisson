module

public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Tracking.S2.All
public import VPFPChaos.Tracking.S1.PosExistence
public import VPFPChaos.Tracking.L.TimeZeroIntegral
public import VPFPChaos.Infra.Wiener.MaxBound
public import VPFPChaos.Infra.ODE.OnePath
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# Velocity moments for the reference process (block S3): bounds

First part of the velocity/transport estimate: a uniform `L¹` bound for the initial
velocity, the pointwise first-velocity majorant, and its integrated bound.

Main declarations: `trkS3_initial_vel_lintegral`, `trkS3_velocity_pointwise`,
`trkS3_velocity_lintegral`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S1
open VPFPChaos.Tracking.X2
open scoped NNReal ENNReal


/-- The Wiener oscillation moment gives an `L¹` bound for `oscSup 0 T`. -/
lemma trkS3_osc_lintegral_le {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (oscSup 0 (Real.toNNReal T) w) ∂W
        ≤ ENNReal.ofReal (K * Real.sqrt T) := by
  obtain ⟨K, hK, hInt⟩ := wiener_osc_moment hW 1 le_rfl
  refine ⟨K, hK, ?_⟩
  obtain ⟨hint, hle⟩ := hInt 0 (Real.toNNReal T)
  have hint' : Integrable (fun w : C(ℝ≥0, Pos) =>
      oscSup 0 (Real.toNNReal T) w) W := by
    simpa [Real.rpow_one] using hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint'
    (ae_of_all _ fun w => oscSup_nonneg 0 (Real.toNNReal T) w)]
  have hle' : ∫ w : C(ℝ≥0, Pos), oscSup 0 (Real.toNNReal T) w ∂W ≤
      K * Real.sqrt T := by
    have h := hle
    simpa [Real.rpow_one, Real.coe_toNNReal T hT.le, Real.sqrt_eq_rpow] using h
  exact ENNReal.ofReal_le_ofReal hle'

/-- First velocity moment of the initial measure, controlled by the `IsData` weight. -/
lemma trkS3_initial_vel_lintegral {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hD : IsData T C₀ m κ ν fIn W E γ) :
    ∫⁻ z : Phase, ENNReal.ofReal ‖z.2‖ ∂(initialMeasure fIn) ≤
      ENNReal.ofReal (C₀ * (1 + 2 / κ) * trkX2_posInt m * trkX2_velInt (κ / 2)) := by
  have hC₀pos : 0 < C₀ := trkL_tz_C0_pos hD
  have hfmeas : Measurable (fun z : Phase => ENNReal.ofReal (fIn z)) :=
    ENNReal.measurable_ofReal.comp hD.measurable
  have hgmeas : Measurable (fun z : Phase => ENNReal.ofReal ‖z.2‖) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.comp continuous_snd).measurable
  unfold initialMeasure
  rw [lintegral_withDensity_eq_lintegral_mul volume hfmeas hgmeas]
  have hpt : ∀ z : Phase, ENNReal.ofReal (fIn z) * ENNReal.ofReal ‖z.2‖ ≤
      ENNReal.ofReal (C₀ * ((1 + ‖z.2‖ ^ 2) * trkS2_weight m κ z)) := by
    intro z
    rw [← ENNReal.ofReal_mul (hD.nonneg z)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw : 0 ≤ trkS2_weight m κ z := trkS2_weight_nonneg m κ z
    have hb := hD.bound z
    have hb' : fIn z ≤ C₀ * trkS2_weight m κ z := by
      simpa [trkS2_weight, mul_assoc] using hb
    have h1 : fIn z * ‖z.2‖ ≤ C₀ * trkS2_weight m κ z * ‖z.2‖ :=
      mul_le_mul_of_nonneg_right hb' (norm_nonneg _)
    have h2 : ‖z.2‖ ≤ 1 + ‖z.2‖ ^ 2 := by
      nlinarith [norm_nonneg z.2, sq_nonneg ‖z.2‖]
    have h3 : C₀ * trkS2_weight m κ z * ‖z.2‖ ≤
        C₀ * trkS2_weight m κ z * (1 + ‖z.2‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left h2 ?_
      exact mul_nonneg hC₀pos.le hw
    calc fIn z * ‖z.2‖ ≤ C₀ * trkS2_weight m κ z * ‖z.2‖ := h1
      _ ≤ C₀ * trkS2_weight m κ z * (1 + ‖z.2‖ ^ 2) := h3
      _ = C₀ * ((1 + ‖z.2‖ ^ 2) * trkS2_weight m κ z) := by ring
  have hmeas_w : Measurable (fun z : Phase =>
      ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) * trkS2_weight m κ z)) := by
    have hpoly : Measurable (fun z : Phase => (1 + ‖z.2‖ ^ 2)) :=
      (continuous_const.add ((continuous_norm.comp continuous_snd).pow 2)).measurable
    exact ENNReal.measurable_ofReal.comp (hpoly.mul (trkS2_weight_measurable m κ))
  have hbound := lintegral_mono (μ := (volume : Measure Phase)) hpt
  refine hbound.trans ?_
  have hcongr : (fun z : Phase =>
        ENNReal.ofReal (C₀ * ((1 + ‖z.2‖ ^ 2) * trkS2_weight m κ z))) =
      fun z : Phase => ENNReal.ofReal C₀ *
        ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) * trkS2_weight m κ z) := by
    funext z
    exact ENNReal.ofReal_mul hC₀pos.le
  rw [hcongr]
  have h1 : (∫⁻ z : Phase, ENNReal.ofReal C₀ *
        ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) * trkS2_weight m κ z) ∂volume)
      = ENNReal.ofReal C₀ * ∫⁻ z : Phase,
          ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) * trkS2_weight m κ z) ∂volume :=
    lintegral_const_mul'' (μ := volume) _ hmeas_w.aemeasurable
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_left (trkS2_weighted_lintegral_le m κ hm hκ)
    (by positivity : 0 ≤ ENNReal.ofReal C₀)
  refine h2.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hC₀pos.le]
  congr 1
  ring

/-- The product law `oneLaw fIn W` is a probability measure. -/
lemma trkS3_oneLaw_prob {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C₀ m κ ν fIn W E γ) :
    IsProbabilityMeasure (oneLaw fIn W) := by
  have hInit : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hW : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI := hInit
  haveI := hW
  unfold oneLaw
  infer_instance

/-- Almost every product-sample has zero initial Wiener noise. -/
lemma trkS3_ae_noiseAt_zero {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) :
    ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 := by
  have hzeroW : ∀ᵐ w ∂W, noiseAt w 0 = 0 := by
    filter_upwards [wiener_ae_zero hW] with w hw
    simpa [noiseAt] using hw
  exact (Measure.quasiMeasurePreserving_snd
    (μ := initialMeasure fIn) (ν := W)).ae hzeroW

/-- Pointwise first velocity bound on `[0,T]` for almost every datum. -/
lemma trkS3_velocity_pointwise {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hD : IsData T C₀ m κ ν fIn W E γ) :
    ∀ᵐ p ∂(oneLaw fIn W), ∀ u ∈ Icc (0 : ℝ) T,
      ‖(γ p u).2‖ ≤ ‖p.1.2‖ + C₀ * T +
        Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2 := by
  have hC₀nn : 0 ≤ C₀ := (trkL_tz_C0_pos hD).le
  filter_upwards [trkS3_ae_noiseAt_zero hD.wiener, hD.solves] with p hpzero hpref
  intro u hu
  have hvel := hpref.velocity u hu
  rw [hvel]
  have hint : ‖∫ r in (0 : ℝ)..u, E r (γ p r).1‖ ≤ C₀ * T := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r : ℝ => E r (γ p r).1) (a := (0 : ℝ)) (b := u) (C := C₀) ?_
    · have h' : C₀ * |u - 0| ≤ C₀ * T := by
        rw [sub_zero, abs_of_nonneg hu.1]
        exact mul_le_mul_of_nonneg_left hu.2 hC₀nn
      exact h.trans h'
    · intro r hr
      rw [uIoc_of_le hu.1] at hr
      exact hD.field_le r ⟨hr.1.le, hr.2.trans hu.2⟩ (γ p r).1
  have hnoise : ‖(Real.sqrt (2 * ν) : ℝ) • noiseAt p.2 u‖ ≤
      Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsqrt_le : Real.sqrt (2 * ν) ≤ Real.sqrt 2 := by
      apply Real.sqrt_le_sqrt
      linarith
    have hw0 : p.2 0 = 0 := by simpa [noiseAt] using hpzero
    have huNN : u.toNNReal ∈ Icc (0 : ℝ≥0) (0 + Real.toNNReal T) := by
      refine ⟨zero_le, ?_⟩
      simpa using (Real.toNNReal_mono hu.2 : u.toNNReal ≤ Real.toNNReal T)
    have hosc : ‖p.2 u.toNNReal - p.2 0‖ ≤ oscSup 0 (Real.toNNReal T) p.2 := by
      have h := le_oscSup (a := (0 : ℝ≥0)) (h := Real.toNNReal T) (w := p.2)
        (u := u.toNNReal) huNN
      simpa using h
    have hnoise_le : ‖noiseAt p.2 u‖ ≤ oscSup 0 (Real.toNNReal T) p.2 := by
      unfold noiseAt
      have hsub : ‖p.2 u.toNNReal‖ = ‖p.2 u.toNNReal - p.2 0‖ := by
        rw [hw0, sub_zero]
      rw [hsub]
      exact hosc
    exact mul_le_mul hsqrt_le hnoise_le (norm_nonneg _) (Real.sqrt_nonneg _)
  calc ‖(p.1.2 + (∫ r in (0 : ℝ)..u, E r (γ p r).1)) +
        (Real.sqrt (2 * ν) : ℝ) • noiseAt p.2 u‖
      ≤ ‖p.1.2 + (∫ r in (0 : ℝ)..u, E r (γ p r).1)‖ +
          ‖(Real.sqrt (2 * ν) : ℝ) • noiseAt p.2 u‖ := norm_add_le _ _
    _ ≤ (‖p.1.2‖ + ‖∫ r in (0 : ℝ)..u, E r (γ p r).1‖) +
          ‖(Real.sqrt (2 * ν) : ℝ) • noiseAt p.2 u‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖p.1.2‖ + C₀ * T) + ‖(Real.sqrt (2 * ν) : ℝ) • noiseAt p.2 u‖ :=
          add_le_add (add_le_add le_rfl hint) le_rfl
    _ ≤ (‖p.1.2‖ + C₀ * T) + Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2 :=
          add_le_add le_rfl hnoise
    _ = ‖p.1.2‖ + C₀ * T + Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2 := by ring

/-- Integrability bound for the pointwise majorant of the velocity. -/
lemma trkS3_velocity_lintegral {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hD : IsData T C₀ m κ ν fIn W E γ) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧
      ∫⁻ p : Phase × C(ℝ≥0, Pos),
        ENNReal.ofReal (‖p.1.2‖ + C₀ * T +
          Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2) ∂(oneLaw fIn W)
        ≤ ENNReal.ofReal Cv := by
  classical
  have hC₀pos : 0 < C₀ := trkL_tz_C0_pos hD
  have hPprob : IsProbabilityMeasure (oneLaw fIn W) := trkS3_oneLaw_prob hD
  have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI := hPprob
  haveI := hInitProb
  haveI := hWProb
  obtain ⟨Kosc, hKosc_nn, hosc_le⟩ := trkS3_osc_lintegral_le hD.wiener hT
  have hosc_nn : ∀ w : C(ℝ≥0, Pos), 0 ≤ oscSup 0 (Real.toNNReal T) w :=
    fun w => oscSup_nonneg 0 (Real.toNNReal T) w
  let Binit : ℝ := C₀ * (1 + 2 / κ) * trkX2_posInt m * trkX2_velInt (κ / 2)
  let Cv : ℝ := Binit + C₀ * T + Real.sqrt 2 * Kosc * Real.sqrt T
  have hBinit_nn : 0 ≤ Binit := by
    have h1 : 0 ≤ C₀ * (1 + 2 / κ) := by positivity
    have h2 : 0 ≤ trkX2_posInt m := trkX2_posInt_nonneg m
    have h3 : 0 ≤ trkX2_velInt (κ / 2) := trkX2_velInt_nonneg _
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hCv_nn : 0 ≤ Cv := by
    have h1 : 0 ≤ C₀ * T := mul_nonneg hC₀pos.le hT.le
    have h2 : 0 ≤ Real.sqrt 2 * Kosc * Real.sqrt T := by positivity
    dsimp [Cv]; linarith
  refine ⟨Cv, hCv_nn, ?_⟩
  -- measurability pieces
  have hmeas_v : Measurable (fun p : Phase × C(ℝ≥0, Pos) => ENNReal.ofReal ‖p.1.2‖) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_norm.comp (continuous_snd.comp continuous_fst)).measurable)
  have hmeas_c : Measurable (fun _ : Phase × C(ℝ≥0, Pos) => ENNReal.ofReal (C₀ * T)) :=
    measurable_const
  have hmeas_o : Measurable (fun p : Phase × C(ℝ≥0, Pos) =>
      ENNReal.ofReal (Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2)) := by
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_oscSup 0 (Real.toNNReal T)).comp measurable_snd))
  -- pointwise decomposition
  have hcongr : (fun p : Phase × C(ℝ≥0, Pos) =>
        ENNReal.ofReal (‖p.1.2‖ + C₀ * T +
          Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2)) =
      fun p => ENNReal.ofReal ‖p.1.2‖ +
        (ENNReal.ofReal (C₀ * T) +
          ENNReal.ofReal (Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2)) := by
    funext p
    have hb : 0 ≤ C₀ * T := mul_nonneg hC₀pos.le hT.le
    have hx : 0 ≤ Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2 :=
      mul_nonneg (Real.sqrt_nonneg 2) (hosc_nn p.2)
    rw [show ‖p.1.2‖ + C₀ * T + Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2
        = ‖p.1.2‖ + (C₀ * T + Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2) by ring]
    rw [ENNReal.ofReal_add (norm_nonneg _) (add_nonneg hb hx)]
    congr 1
    rw [ENNReal.ofReal_add hb hx]
  rw [hcongr]
  rw [lintegral_add_left hmeas_v]
  have hmeas_g : Measurable (fun p : Phase × C(ℝ≥0, Pos) =>
      ENNReal.ofReal (C₀ * T) +
        ENNReal.ofReal (Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2)) :=
    hmeas_c.add hmeas_o
  rw [lintegral_add_left hmeas_c]
  -- term 1: initial velocity moment
  have hterm1 : ∫⁻ p : Phase × C(ℝ≥0, Pos), ENNReal.ofReal ‖p.1.2‖ ∂(oneLaw fIn W)
      ≤ ENNReal.ofReal Binit := by
    have hmap : (oneLaw fIn W).map Prod.fst = initialMeasure fIn := by
      unfold oneLaw
      rw [Measure.map_fst_prod]
      simp [hWProb.measure_univ]
    have hfm : Measurable (fun z : Phase => ENNReal.ofReal ‖z.2‖) :=
      ENNReal.measurable_ofReal.comp (continuous_norm.comp continuous_snd).measurable
    rw [← lintegral_map hfm measurable_fst, hmap]
    exact trkS3_initial_vel_lintegral hT hm hκ hD
  -- term 2: constant
  have hterm2 : ∫⁻ _p : Phase × C(ℝ≥0, Pos), ENNReal.ofReal (C₀ * T) ∂(oneLaw fIn W)
      = ENNReal.ofReal (C₀ * T) := by
    rw [lintegral_const, measure_univ, mul_one]
  -- term 3: Wiener oscillation
  have hterm3 : ∫⁻ p : Phase × C(ℝ≥0, Pos),
        ENNReal.ofReal (Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2) ∂(oneLaw fIn W)
      ≤ ENNReal.ofReal (Real.sqrt 2 * Kosc * Real.sqrt T) := by
    have hcongr3 : (fun p : Phase × C(ℝ≥0, Pos) =>
          ENNReal.ofReal (Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2)) =
        fun p => ENNReal.ofReal (Real.sqrt 2) *
          ENNReal.ofReal (oscSup 0 (Real.toNNReal T) p.2) := by
      funext p
      exact ENNReal.ofReal_mul (Real.sqrt_nonneg 2)
    rw [hcongr3]
    have hmeas_osc : Measurable (fun p : Phase × C(ℝ≥0, Pos) =>
        ENNReal.ofReal (oscSup 0 (Real.toNNReal T) p.2)) :=
      (ENNReal.measurable_ofReal.comp (measurable_oscSup 0 (Real.toNNReal T))).comp measurable_snd
    rw [lintegral_const_mul'' (μ := oneLaw fIn W) _ hmeas_osc.aemeasurable]
    have hmap : (oneLaw fIn W).map Prod.snd = W := by
      unfold oneLaw
      rw [Measure.map_snd_prod]
      simp [hInitProb.measure_univ]
    have hfm : Measurable (fun w : C(ℝ≥0, Pos) =>
        ENNReal.ofReal (oscSup 0 (Real.toNNReal T) w)) :=
      ENNReal.measurable_ofReal.comp (measurable_oscSup 0 (Real.toNNReal T))
    have hswap : ∫⁻ p : Phase × C(ℝ≥0, Pos),
          ENNReal.ofReal (oscSup 0 (Real.toNNReal T) p.2) ∂(oneLaw fIn W) =
        ∫⁻ w : C(ℝ≥0, Pos),
          ENNReal.ofReal (oscSup 0 (Real.toNNReal T) w) ∂W := by
      rw [← lintegral_map hfm measurable_snd, hmap]
    rw [hswap]
    calc ENNReal.ofReal (Real.sqrt 2) *
          ∫⁻ w : C(ℝ≥0, Pos),
            ENNReal.ofReal (oscSup 0 (Real.toNNReal T) w) ∂W
        ≤ ENNReal.ofReal (Real.sqrt 2) *
            ENNReal.ofReal (Kosc * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left hosc_le (by positivity)
      _ = ENNReal.ofReal (Real.sqrt 2 * (Kosc * Real.sqrt T)) :=
          (ENNReal.ofReal_mul (Real.sqrt_nonneg 2)).symm
      _ = ENNReal.ofReal (Real.sqrt 2 * Kosc * Real.sqrt T) := by ring_nf
  -- combine
  have hcomb : ∫⁻ p : Phase × C(ℝ≥0, Pos), ENNReal.ofReal ‖p.1.2‖ ∂(oneLaw fIn W) +
        (∫⁻ _p : Phase × C(ℝ≥0, Pos), ENNReal.ofReal (C₀ * T) ∂(oneLaw fIn W) +
          ∫⁻ p : Phase × C(ℝ≥0, Pos),
            ENNReal.ofReal (Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2) ∂(oneLaw fIn W))
      ≤ ENNReal.ofReal Binit +
          (ENNReal.ofReal (C₀ * T) +
            ENNReal.ofReal (Real.sqrt 2 * Kosc * Real.sqrt T)) :=
    add_le_add hterm1 (add_le_add (le_of_eq hterm2) hterm3)
  refine hcomb.trans (le_of_eq ?_)
  have hb : 0 ≤ C₀ * T := mul_nonneg hC₀pos.le hT.le
  have hc : 0 ≤ Real.sqrt 2 * Kosc * Real.sqrt T := by positivity
  rw [← ENNReal.ofReal_add hb hc, ← ENNReal.ofReal_add hBinit_nn (add_nonneg hb hc)]
  congr 1
  dsimp [Cv]
  ring


end VPFPChaos.Tracking.S3

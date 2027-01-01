module

public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Tracking.S3.Velocity
public import VPFPChaos.Tracking.S3.Mollifier
public import VPFPChaos.Tracking.S3.FieldMeas
public import VPFPChaos.Infra.Wiener.MaxBound
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Auxiliary uniform transport and mollification estimates for block S3

This module supplies the uniform-in-data constants needed for the `1/4`-Hölder
modulus in time of block S3: a Wiener oscillation moment with a measure-independent
constant, the resulting uniform first-velocity moment bound, the uniform spatial
transport estimate `∫ |X_s - X_t| ≤ C_v |s-t|`, and the fact that spatial
mollification preserves a time Hölder bound.

Main declarations: `trkS3_osc_lintegral_uniform`, `trkS3_Cv`,
`trkS3_velocity_majorant_le`, `trkS3_transport_lintegral_uniform`,
`trkS3_mollField_time_holder`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S1
open VPFPChaos.Tracking.X2
open VPFPChaos.Hierarchy
open scoped NNReal ENNReal

/-- Uniform first moment of the Wiener oscillation `oscSup 0 T` over all Wiener
measures, with a constant independent of the measure and of the data. -/
lemma trkS3_osc_lintegral_uniform {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {W : Measure C(ℝ≥0, Pos)}, IsWienerMeasure W →
      ∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (oscSup 0 (Real.toNNReal T) w) ∂W ≤
        ENNReal.ofReal (K * Real.sqrt T) := by
  classical
  obtain ⟨C, hC1, hTail⟩ := wiener_osc_tail_uniform
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  let K : ℝ := C * (C ^ (1 / 2 : ℝ) * (1 / 2) * Real.Gamma (1 / 2))
  have hK : 0 ≤ K := by
    dsimp [K]
    refine mul_nonneg hCpos.le ?_
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hCpos.le _) (by norm_num)) ?_
    exact (Real.Gamma_pos_of_pos (by norm_num)).le
  refine ⟨K, hK, fun {W} hW => ?_⟩
  have hTnn : (0 : ℝ≥0) < Real.toNNReal T := Real.toNNReal_pos.mpr hT
  have hb := osc_lintegral_bound hC1 (hTail W hW) (q := (1 : ℝ)) le_rfl 0
    (Real.toNNReal T) hTnn
  have hb' : ∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (oscSup 0 (Real.toNNReal T) w) ∂W ≤
      ENNReal.ofReal (C * (1 : ℝ) *
        (C ^ ((1 : ℝ) / 2) * (1 / 2) * Real.Gamma ((1 : ℝ) / 2)) *
          ((Real.toNNReal T : ℝ) ^ ((1 : ℝ) / 2))) := by
    simpa [Real.rpow_one] using hb
  refine hb'.trans (le_of_eq ?_)
  congr 1
  have hTnn_eq : (Real.toNNReal T : ℝ) = T := Real.coe_toNNReal T hT.le
  rw [hTnn_eq, Real.sqrt_eq_rpow]
  dsimp [K]
  norm_num

/-- The uniform velocity-majorant constant, depending only on `T, C₀, m, κ` and the
universal oscillation constant `Kosc`, never on `ν` or the data. -/
noncomputable def trkS3_Cv (T C₀ m κ Kosc : ℝ) : ℝ :=
  max (C₀ * (1 + 2 / κ) * trkX2_posInt m * trkX2_velInt (κ / 2)) 0
    + max (C₀ * T) 0
    + Real.sqrt 2 * Kosc * Real.sqrt T

/-- The uniform transport constant `trkS3_Cv` is nonnegative. -/
lemma trkS3_Cv_nonneg {T C₀ m κ Kosc : ℝ} (hT : 0 ≤ T) (hKosc : 0 ≤ Kosc) :
    0 ≤ trkS3_Cv T C₀ m κ Kosc := by
  dsimp [trkS3_Cv]
  have h1 : 0 ≤ max (C₀ * (1 + 2 / κ) * trkX2_posInt m * trkX2_velInt (κ / 2)) 0 :=
    le_max_right _ _
  have h2 : 0 ≤ max (C₀ * T) 0 := le_max_right _ _
  have h3 : 0 ≤ Real.sqrt 2 * Kosc * Real.sqrt T :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hKosc) (Real.sqrt_nonneg T)
  linarith

/-- Uniform `L¹` bound for the pointwise velocity majorant of a reference path. -/
lemma trkS3_velocity_majorant_le {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hD : IsData T C₀ m κ ν fIn W E γ) {Kosc : ℝ} (hKosc : 0 ≤ Kosc)
    (hosc_le : ∫⁻ w : C(ℝ≥0, Pos),
        ENNReal.ofReal (oscSup 0 (Real.toNNReal T) w) ∂W ≤
        ENNReal.ofReal (Kosc * Real.sqrt T)) :
    ∫⁻ p : Phase × C(ℝ≥0, Pos), ENNReal.ofReal
        (‖p.1.2‖ + C₀ * T + Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2) ∂(oneLaw fIn W) ≤
      ENNReal.ofReal (trkS3_Cv T C₀ m κ Kosc) := by
  classical
  have hC₀pos : 0 < C₀ := trkL_tz_C0_pos hD
  have hPprob : IsProbabilityMeasure (oneLaw fIn W) := trkS3_oneLaw_prob hD
  have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI := hPprob
  haveI := hInitProb
  haveI := hWProb
  have hosc_nn : ∀ w : C(ℝ≥0, Pos), 0 ≤ oscSup 0 (Real.toNNReal T) w :=
    fun w => oscSup_nonneg 0 (Real.toNNReal T) w
  -- Measurability of the three summands.
  have hmeas_v : Measurable (fun p : Phase × C(ℝ≥0, Pos) => ENNReal.ofReal ‖p.1.2‖) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_norm.comp (continuous_snd.comp continuous_fst)).measurable)
  have hmeas_c : Measurable (fun _ : Phase × C(ℝ≥0, Pos) => ENNReal.ofReal (C₀ * T)) :=
    measurable_const
  have hmeas_o : Measurable (fun p : Phase × C(ℝ≥0, Pos) =>
      ENNReal.ofReal (Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_oscSup 0 (Real.toNNReal T)).comp measurable_snd))
  -- Pointwise decomposition of `ofReal`.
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
  -- Term 1: initial velocity moment.
  have hterm1 : ∫⁻ p : Phase × C(ℝ≥0, Pos), ENNReal.ofReal ‖p.1.2‖ ∂(oneLaw fIn W) ≤
      ENNReal.ofReal (max (C₀ * (1 + 2 / κ) * trkX2_posInt m * trkX2_velInt (κ / 2)) 0) := by
    have hmap : (oneLaw fIn W).map Prod.fst = initialMeasure fIn := by
      unfold oneLaw
      rw [Measure.map_fst_prod]
      simp [hWProb.measure_univ]
    have hfm : Measurable (fun z : Phase => ENNReal.ofReal ‖z.2‖) :=
      ENNReal.measurable_ofReal.comp (continuous_norm.comp continuous_snd).measurable
    rw [← lintegral_map hfm measurable_fst, hmap]
    have hb := trkS3_initial_vel_lintegral hT hm hκ hD
    exact hb.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  -- Term 2: constant.
  have hterm2 : ∫⁻ _p : Phase × C(ℝ≥0, Pos), ENNReal.ofReal (C₀ * T) ∂(oneLaw fIn W)
      = ENNReal.ofReal (C₀ * T) := by
    rw [lintegral_const, measure_univ, mul_one]
  -- Term 3: Wiener oscillation.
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
    refine (mul_le_mul_of_nonneg_left hosc_le (by positivity : 0 ≤ ENNReal.ofReal (Real.sqrt 2))).trans ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    exact le_of_eq (by congr 1; ring)
  -- Combine the three terms.
  have hcomb : ∫⁻ p : Phase × C(ℝ≥0, Pos), ENNReal.ofReal ‖p.1.2‖ ∂(oneLaw fIn W) +
        (∫⁻ _p : Phase × C(ℝ≥0, Pos), ENNReal.ofReal (C₀ * T) ∂(oneLaw fIn W) +
          ∫⁻ p : Phase × C(ℝ≥0, Pos),
            ENNReal.ofReal (Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2) ∂(oneLaw fIn W))
      ≤ ENNReal.ofReal (max (C₀ * (1 + 2 / κ) * trkX2_posInt m * trkX2_velInt (κ / 2)) 0) +
          (ENNReal.ofReal (C₀ * T) +
            ENNReal.ofReal (Real.sqrt 2 * Kosc * Real.sqrt T)) :=
    add_le_add hterm1 (add_le_add (le_of_eq hterm2) hterm3)
  refine hcomb.trans (le_of_eq ?_)
  have hmax1 : 0 ≤ max (C₀ * (1 + 2 / κ) * trkX2_posInt m * trkX2_velInt (κ / 2)) 0 :=
    le_max_right _ _
  have hmax2 : 0 ≤ C₀ * T := mul_nonneg hC₀pos.le hT.le
  have hnoise : 0 ≤ Real.sqrt 2 * Kosc * Real.sqrt T :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hKosc) (Real.sqrt_nonneg T)
  rw [← ENNReal.ofReal_add hmax2 hnoise,
    ← ENNReal.ofReal_add hmax1 (add_nonneg hmax2 hnoise)]
  congr 1
  dsimp [trkS3_Cv]
  rw [max_eq_left hmax2]
  ring

/-- Uniform first spatial-moment of the reference displacement:
`∫ ‖X_s - X_t‖ ≤ C_v |s-t|` with `C_v = trkS3_Cv` independent of the data. -/
lemma trkS3_transport_lintegral_uniform {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hD : IsData T C₀ m κ ν fIn W E γ) {Kosc : ℝ} (hKosc : 0 ≤ Kosc)
    (hosc_le : ∫⁻ w : C(ℝ≥0, Pos),
        ENNReal.ofReal (oscSup 0 (Real.toNNReal T) w) ∂W ≤
        ENNReal.ofReal (Kosc * Real.sqrt T)) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ p : Phase × C(ℝ≥0, Pos),
        ENNReal.ofReal ‖(γ p s).1 - (γ p t).1‖ ∂(oneLaw fIn W)
        ≤ ENNReal.ofReal (trkS3_Cv T C₀ m κ Kosc * |s - t|) := by
  haveI : IsProbabilityMeasure (oneLaw fIn W) := trkS3_oneLaw_prob hD
  have hmajor := trkS3_velocity_majorant_le hT hm hκ hν0 hν1 hD hKosc hosc_le
  intro s hs t ht
  have hpt := trkS3_transport_pointwise hT hν0 hν1 hD
  have hmono : ∫⁻ p : Phase × C(ℝ≥0, Pos),
        ENNReal.ofReal ‖(γ p s).1 - (γ p t).1‖ ∂(oneLaw fIn W)
      ≤ ∫⁻ p : Phase × C(ℝ≥0, Pos),
        ENNReal.ofReal (|s - t| * (‖p.1.2‖ + C₀ * T +
          Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2)) ∂(oneLaw fIn W) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hpt] with p hp
    exact ENNReal.ofReal_le_ofReal (hp s hs t ht)
  have hcongr : ∫⁻ p : Phase × C(ℝ≥0, Pos),
        ENNReal.ofReal (|s - t| * (‖p.1.2‖ + C₀ * T +
          Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2)) ∂(oneLaw fIn W)
      = ENNReal.ofReal |s - t| *
        ∫⁻ p : Phase × C(ℝ≥0, Pos),
          ENNReal.ofReal (‖p.1.2‖ + C₀ * T +
            Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2) ∂(oneLaw fIn W) := by
    have hcongr2 : (fun p : Phase × C(ℝ≥0, Pos) =>
        ENNReal.ofReal (|s - t| * (‖p.1.2‖ + C₀ * T +
          Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2))) =
        fun p => ENNReal.ofReal |s - t| *
          ENNReal.ofReal (‖p.1.2‖ + C₀ * T +
            Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2) := by
      funext p
      exact ENNReal.ofReal_mul (abs_nonneg _)
    rw [hcongr2]
    have hmeas : Measurable (fun p : Phase × C(ℝ≥0, Pos) =>
        ENNReal.ofReal (‖p.1.2‖ + C₀ * T +
          Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have h1 : Measurable (fun p : Phase × C(ℝ≥0, Pos) => ‖p.1.2‖) :=
        (continuous_norm.comp (continuous_snd.comp continuous_fst)).measurable
      have h2 : Measurable (fun p : Phase × C(ℝ≥0, Pos) =>
          Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2) :=
        measurable_const.mul ((measurable_oscSup 0 (Real.toNNReal T)).comp measurable_snd)
      exact (h1.add measurable_const).add h2
    exact lintegral_const_mul'' (μ := oneLaw fIn W) _ hmeas.aemeasurable
  have hmain : ∫⁻ p : Phase × C(ℝ≥0, Pos),
        ENNReal.ofReal (|s - t| * (‖p.1.2‖ + C₀ * T +
          Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2)) ∂(oneLaw fIn W)
      ≤ ENNReal.ofReal (trkS3_Cv T C₀ m κ Kosc * |s - t|) := by
    rw [hcongr]
    calc ENNReal.ofReal |s - t| *
          ∫⁻ p : Phase × C(ℝ≥0, Pos),
            ENNReal.ofReal (‖p.1.2‖ + C₀ * T +
              Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2) ∂(oneLaw fIn W)
        ≤ ENNReal.ofReal |s - t| * ENNReal.ofReal (trkS3_Cv T C₀ m κ Kosc) :=
          mul_le_mul_of_nonneg_left hmajor (by positivity)
      _ = ENNReal.ofReal (trkS3_Cv T C₀ m κ Kosc * |s - t|) := by
          rw [show trkS3_Cv T C₀ m κ Kosc * |s - t| =
              |s - t| * trkS3_Cv T C₀ m κ Kosc by ring]
          exact (ENNReal.ofReal_mul (abs_nonneg _)).symm
  exact hmono.trans hmain

/-- Spatial mollification preserves a uniform time-Hölder bound of order `1/4`. -/
lemma trkS3_mollField_time_holder {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (ε : ℝ) (hε : 0 < ε)
    {C : ℝ} (hHolder : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E s x - E t x‖ ≤ C * |s - t| ^ (1 / 4 : ℝ)) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖trkS3_mollField T ε hε E s x - trkS3_mollField T ε hε E t x‖ ≤
        C * |s - t| ^ (1 / 4 : ℝ) := by
  classical
  intro s hs t ht x
  let φ : Pos → ℝ := mollifier (E := Pos) ε hε
  have hφ0 : ∀ y : Pos, 0 ≤ φ y := mollifier_nonneg (E := Pos) ε hε
  have hφint : Integrable φ volume := trkS3_mollifier_integrable ε hε
  have hmass : ∫ y : Pos, φ y = 1 := mollifier_integral ε hε
  have hrew : ∀ r ∈ Icc (0 : ℝ) T,
      trkS3_mollField T ε hε E r x = ∫ y : Pos, φ y • E r (x - y) := by
    intro r hr
    unfold trkS3_mollField mollConv
    rw [trkS2_clamp_eq hT.le hr]
    have hcomp := integral_sub_left_eq_self
      (fun y : Pos => φ y • E r (x - y)) volume x
    simpa [φ, sub_sub_cancel] using hcomp
  have hcont_s : Continuous (fun y : Pos => E s y) :=
    trkS3_lip_continuous (fun a b => hD.field_lip s hs a b)
  have hcont_t : Continuous (fun y : Pos => E t y) :=
    trkS3_lip_continuous (fun a b => hD.field_lip t ht a b)
  have hint_s : Integrable (fun y : Pos => φ y • E s (x - y)) volume := by
    have hcont : Continuous (fun y : Pos => φ y • E s (x - y)) :=
      (mollifier_contDiff (E := Pos) 0 ε hε).continuous.smul
        (hcont_s.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport
      ((mollifier_hasCompactSupport (E := Pos) ε hε).smul_right)
  have hint_t : Integrable (fun y : Pos => φ y • E t (x - y)) volume := by
    have hcont : Continuous (fun y : Pos => φ y • E t (x - y)) :=
      (mollifier_contDiff (E := Pos) 0 ε hε).continuous.smul
        (hcont_t.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport
      ((mollifier_hasCompactSupport (E := Pos) ε hε).smul_right)
  have hsub : (∫ y : Pos, φ y • E s (x - y)) -
      (∫ y : Pos, φ y • E t (x - y)) =
      ∫ y : Pos, φ y • (E s (x - y) - E t (x - y)) := by
    rw [← integral_sub hint_s hint_t]
    congr 1
    funext y
    rw [smul_sub]
  rw [hrew s hs, hrew t ht, hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ y : Pos,
      ‖φ y • (E s (x - y) - E t (x - y))‖ ≤ φ y * (C * |s - t| ^ (1 / 4 : ℝ)) := by
    intro y
    rw [norm_smul, Real.norm_of_nonneg (hφ0 y)]
    exact mul_le_mul_of_nonneg_left (hHolder s hs t ht (x - y)) (hφ0 y)
  have hint2 : Integrable (fun y : Pos => φ y * (C * |s - t| ^ (1 / 4 : ℝ))) :=
    hφint.mul_const _
  have hmono := integral_mono_of_nonneg
    (Eventually.of_forall fun y => norm_nonneg _) hint2 (Eventually.of_forall hpt)
  refine hmono.trans (le_of_eq ?_)
  rw [integral_mul_const, hmass, one_mul]

end VPFPChaos.Tracking.S3

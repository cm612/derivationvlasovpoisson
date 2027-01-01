module

public import VPFPChaos.Tracking.S3.VelocityBasic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Velocity moments and spatial transport for the reference process (block S3)

Second part of the velocity estimate: pointwise and integrated control of the spatial
displacement `|X_s - X_t|` by the uniform velocity majorant.

Main declarations: `trkS3_transport_pointwise`, `trkS3_transport_lintegral`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S1
open scoped NNReal ENNReal

/-- Almost every reference path has spatial displacement controlled by the velocity
majorant times `|t-s|`. -/
lemma trkS3_transport_pointwise {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hD : IsData T C₀ m κ ν fIn W E γ) :
    ∀ᵐ p ∂(oneLaw fIn W), ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      ‖(γ p s).1 - (γ p t).1‖ ≤ |s - t| *
        (‖p.1.2‖ + C₀ * T + Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2) := by
  have hvel := trkS3_velocity_pointwise hT hν0 hν1 hD
  filter_upwards [hvel, hD.solves] with p hpvel hpref
  intro s hs t ht
  let Mvel : ℝ := ‖p.1.2‖ + C₀ * T + Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2
  have hMnn : 0 ≤ Mvel := by
    have hC₀nn : 0 ≤ C₀ := (trkL_tz_C0_pos hD).le
    have h1 : 0 ≤ ‖p.1.2‖ := norm_nonneg _
    have h2 : 0 ≤ C₀ * T := mul_nonneg hC₀nn hT.le
    have h3 : 0 ≤ Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2 :=
      mul_nonneg (Real.sqrt_nonneg 2) (oscSup_nonneg 0 (Real.toNNReal T) p.2)
    dsimp [Mvel]; linarith
  have hintV : IntervalIntegrable (fun r => (γ p r).2) volume 0 T := by
    have hcont : ContinuousOn (fun r => (γ p r).2) (Icc (0 : ℝ) T) :=
      continuous_snd.comp_continuousOn hpref.continuousOn
    exact hcont.intervalIntegrable_of_Icc hT.le
  have hposEq : ∀ u ∈ Icc (0 : ℝ) T,
      (γ p u).1 = p.1.1 + ∫ r in (0 : ℝ)..u, (γ p r).2 := by
    intro u hu
    exact hpref.position u hu
  have hdiff : ∀ u ∈ Icc (0 : ℝ) T, ∀ v ∈ Icc (0 : ℝ) T,
      (γ p u).1 - (γ p v).1 = ∫ r in v..u, (γ p r).2 := by
    intro u hu v hv
    have hint0u : IntervalIntegrable (fun r => (γ p r).2) volume 0 u :=
      hintV.mono_set (by
        rw [uIcc_of_le hT.le]
        exact uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hu)
    have hint0v : IntervalIntegrable (fun r => (γ p r).2) volume 0 v :=
      hintV.mono_set (by
        rw [uIcc_of_le hT.le]
        exact uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hv)
    have hsub := intervalIntegral.integral_interval_sub_left (μ := volume) hint0u hint0v
    rw [← hsub, hposEq u hu, hposEq v hv]
    abel
  rcases le_total s t with hst | hts
  · have hInt : (γ p t).1 - (γ p s).1 = ∫ r in s..t, (γ p r).2 := hdiff t ht s hs
    have hneg : (γ p s).1 - (γ p t).1 = -(∫ r in s..t, (γ p r).2) := by
      rw [← hInt]; abel
    rw [hneg, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Mvel) ?_).trans ?_
    · intro r hr
      rw [uIoc_of_le hst] at hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
      exact hpvel r hrT
    · rw [abs_sub_comm, mul_comm]
  · have hdiff' : (γ p s).1 - (γ p t).1 = ∫ r in t..s, (γ p r).2 := hdiff s hs t ht
    rw [hdiff']
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Mvel) ?_).trans ?_
    · intro r hr
      rw [uIoc_of_le hts] at hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨ht.1.trans hr.1.le, hr.2.trans hs.2⟩
      exact hpvel r hrT
    · rw [mul_comm]

/-- Integrability of the spatial displacement: `∫ ‖X_s - X_t‖ ≤ C_v |s-t|`. -/
lemma trkS3_transport_lintegral {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hD : IsData T C₀ m κ ν fIn W E γ) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
        ∫⁻ p : Phase × C(ℝ≥0, Pos),
          ENNReal.ofReal ‖(γ p s).1 - (γ p t).1‖ ∂(oneLaw fIn W)
          ≤ ENNReal.ofReal (Cv * |s - t|) := by
  obtain ⟨Cv, hCv_nn, hvelint⟩ := trkS3_velocity_lintegral hT hm hκ hν0 hν1 hD
  refine ⟨Cv, hCv_nn, ?_⟩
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
  -- bound the majorant integral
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
  calc ∫⁻ p : Phase × C(ℝ≥0, Pos),
        ENNReal.ofReal ‖(γ p s).1 - (γ p t).1‖ ∂(oneLaw fIn W)
      ≤ ∫⁻ p : Phase × C(ℝ≥0, Pos),
        ENNReal.ofReal (|s - t| * (‖p.1.2‖ + C₀ * T +
          Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2)) ∂(oneLaw fIn W) := hmono
    _ = ENNReal.ofReal |s - t| *
        ∫⁻ p : Phase × C(ℝ≥0, Pos),
          ENNReal.ofReal (‖p.1.2‖ + C₀ * T +
            Real.sqrt 2 * oscSup 0 (Real.toNNReal T) p.2) ∂(oneLaw fIn W) := hcongr
    _ ≤ ENNReal.ofReal |s - t| * ENNReal.ofReal Cv :=
        mul_le_mul_of_nonneg_left hvelint (by positivity)
    _ = ENNReal.ofReal (Cv * |s - t|) := by
        rw [show Cv * |s - t| = |s - t| * Cv by ring]
        exact (ENNReal.ofReal_mul (abs_nonneg _)).symm

end VPFPChaos.Tracking.S3

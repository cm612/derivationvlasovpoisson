module

public import VPFPChaos.Tracking.A4.SpatialDensity
public import VPFPChaos.Tracking.A4.A4Densities
public import VPFPChaos.Tracking.S2.SpatialDensityMain

/-!
# A4 support: weighted spatial density from phase-volume preservation

The S2 density wrapper `trkS2_weight_densityMass` only uses the spatial `C¹`
hypothesis to obtain continuity in `x` for the field data; continuity follows from
the Lipschitz assumption alone.  The remaining ingredient is phase-volume
preservation of the fixed-noise flow map.  This file isolates that hypothesis as
`trkA4_PhaseVolumePreserving` and proves
`trkA4_WeightDensityLipschitz_of_volume`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- Phase-volume preservation of the A4 fixed-noise endpoint map. -/
def trkA4_PhaseVolumePreserving : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
    ∀ (E : ℝ → Pos → Pos),
      Measurable (fun p : ℝ × Pos => E p.1 p.2) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
    ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
    ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
      trkA4_Flow ν T E W Φ →
      ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
        Measure.map (trkA4_end Φ p s t) volume = volume

/-- The weighted spatial density statement follows from phase-volume preservation;
the only missing regularity hypothesis of the S2 wrapper is continuity in `x`, which
follows from the Lipschitz bound. -/
theorem trkA4_WeightDensityLipschitz_of_volume
    (hvol : trkA4_PhaseVolumePreserving) : trkA4_WeightDensityLipschitz := by
  intro T C₀ m κ lam hT hm hκ hlam
  refine ⟨trkS2_weightDensityConst T C₀ m lam, ?_, ?_⟩
  · unfold trkS2_weightDensityConst
    have hK : 0 ≤ 1 + 2 / lam := by
      have h2 : 0 < 2 / lam := by positivity
      linarith
    have hB : 0 ≤ (1 + 2 / lam) * Real.exp ((lam / 2) * (C₀ * T) ^ 2) *
        VPFPChaos.Tracking.X2.trkX2_velInt ((lam / 2) / 2) := by
      have hvel := VPFPChaos.Tracking.X2.trkX2_velInt_nonneg ((lam / 2) / 2)
      positivity
    have hM : 0 ≤ (1 + 2 / lam) * VPFPChaos.Tracking.X2.trkX2_posInt m *
        VPFPChaos.Tracking.X2.trkX2_velInt (lam / 2) := by
      have hp := VPFPChaos.Tracking.X2.trkX2_posInt_nonneg m
      have hv := VPFPChaos.Tracking.X2.trkX2_velInt_nonneg (lam / 2)
      positivity
    have hmax : 0 ≤ max ((1 + 2 / lam) * Real.exp ((lam / 2) * (C₀ * T) ^ 2) *
          VPFPChaos.Tracking.X2.trkX2_velInt ((lam / 2) / 2))
        ((1 + 2 / lam) * VPFPChaos.Tracking.X2.trkX2_posInt m *
          VPFPChaos.Tracking.X2.trkX2_velInt (lam / 2)) :=
      le_trans hB (le_max_left _ _)
    linarith
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW Φ hΦ p s t hs hst htT
  have hEdata : trkS2_FieldData T C₀ E :=
    trkA4_fieldData hT.le hE_meas hE_bdd hE_lip
  have hΦS2 : trkS2FlowEq ν E T (trkA4_end Φ) := trkA4_flowToS2FlowEq hΦ
  have hbij : Function.Bijective (trkA4_end Φ p s t) :=
    trkS2_flowEq_bijective hEdata hν.le hT.le hΦS2 p hs hst htT
  have hΦcont : Continuous (trkA4_end Φ p s t) :=
    trkA4_end_continuous hT.le hν.le hE_meas hE_bdd hE_lip hΦ p hs hst htT
  have hΦvol : Measure.map (trkA4_end Φ p s t) volume = volume :=
    hvol T C₀ m κ hT hm hκ ν hν hν1 E hE_meas hE_bdd hE_lip W hW Φ hΦ p s t hs hst htT
  have hC₀ : 0 ≤ C₀ :=
    (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT.le⟩ 0)
  have hD : 0 ≤ C₀ * T := mul_nonneg hC₀ hT.le
  have hback : ∀ z : Phase,
      ‖z.2 - ((trkA4_end Φ p s t z).2 - trkS2_noise ν p s t)‖ ≤ C₀ * T := by
    intro z
    have h1 := trkA4_end_velocity_shift hC₀ hE_bdd hΦ p hs hst htT z
    have hts : t - s ≤ T := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hts hC₀)
  have hmpos : 0 < m := by linarith
  have hK : 0 ≤ 1 + 2 / lam := by
    have h2 : 0 < 2 / lam := by positivity
    linarith
  have hκ0 : 0 < lam / 2 := by positivity
  have hFm : Measurable (fun z : Phase =>
      (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) := by
    simpa [trkA4_w_eq_trkS2_weight] using trkS2_weighted_measurable m lam
  have hFnn : ∀ z : Phase, 0 ≤ (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z := by
    intro z
    have hw : 0 ≤ trkA4_w m lam z := by
      rw [trkA4_w_eq_trkS2_weight]
      exact trkS2_weight_nonneg m lam z
    exact mul_nonneg (by positivity) hw
  have hFbound : ∀ z : Phase, (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z ≤
      (1 + 2 / lam) * Real.exp (-(lam / 2) * ‖z.2‖ ^ 2) := by
    intro z
    simpa [trkA4_w_eq_trkS2_weight] using trkS2_weighted_le_exp hmpos hlam z
  have hmass : (∫⁻ z : Phase,
      ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) ∂volume) ≤
      ENNReal.ofReal ((1 + 2 / lam) * VPFPChaos.Tracking.X2.trkX2_posInt m *
        VPFPChaos.Tracking.X2.trkX2_velInt (lam / 2)) := by
    simpa [trkA4_w_eq_trkS2_weight] using
      trkS2_weighted_lintegral_le m lam hm hlam
  let M : ℝ := (1 + 2 / lam) * VPFPChaos.Tracking.X2.trkX2_posInt m *
    VPFPChaos.Tracking.X2.trkX2_velInt (lam / 2)
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg hK (VPFPChaos.Tracking.X2.trkX2_posInt_nonneg m))
      (VPFPChaos.Tracking.X2.trkX2_velInt_nonneg _)
  let B : ℝ := (1 + 2 / lam) * Real.exp ((lam / 2) * (C₀ * T) ^ 2) *
    VPFPChaos.Tracking.X2.trkX2_velInt ((lam / 2) / 2)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg hK (Real.exp_pos _).le)
      (VPFPChaos.Tracking.X2.trkX2_velInt_nonneg _)
  have hC_nn : 0 ≤ trkS2_weightDensityConst T C₀ m lam := by
    unfold trkS2_weightDensityConst
    have hx : B ≤ max B M := le_max_left _ _
    linarith
  have hCB : B ≤ trkS2_weightDensityConst T C₀ m lam := by
    unfold trkS2_weightDensityConst
    linarith [le_max_left B M]
  have hCM : M ≤ trkS2_weightDensityConst T C₀ m lam := by
    unfold trkS2_weightDensityConst
    linarith [le_max_right B M]
  have hdens := trkS2_spatialImage_densityMass_of_exp_bound
    (Φ := trkA4_end Φ) (p := p) (s := s) (t := t) (ν := ν) (D := C₀ * T)
    hΦcont hbij hΦvol hback hFm hFnn hD hK hκ0 hFbound hmass hM_nn hC_nn hCB hCM
  simpa [trkA4_w_eq_trkS2_weight] using hdens

end VPFPChaos.Tracking.A4

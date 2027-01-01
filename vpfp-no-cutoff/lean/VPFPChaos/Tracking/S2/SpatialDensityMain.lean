module

public import VPFPChaos.Tracking.Interface.S2
public import VPFPChaos.Tracking.S2.GlobalFlow
public import VPFPChaos.Tracking.S2.RefFlow
public import VPFPChaos.Tracking.S2.Variational
public import VPFPChaos.Tracking.S2.DerivativeBound
public import VPFPChaos.Tracking.X2.OmegaEstimates
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Group.Prod
public import VPFPChaos.Tracking.S2.SpatialDensityBasic
public import VPFPChaos.Tracking.S2.SpatialDensityFlow
public import VPFPChaos.Tracking.S2.SpatialDensityImage

/-!
# Block S2: spatial image densities and masses — weight and initial-density theorems

This file is part of the proof of the spatial-image density and mass statements
`trkS2WeightDensity` and `trkS2FInDensity` of `VPFPChaos.Tracking.Interface.S2`.
The fixed-noise reference flow is used through its flow equation and through the
external regularity hypotheses (continuity and phase-volume preservation) supplied by
the `C^1`/volume part of block S2.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-! ## Measurability and exponential domination for the weights -/

/-- The reference weight is measurable. -/
lemma trkS2_weight_measurable (m κ : ℝ) :
    Measurable (fun z : Phase => trkS2_weight m κ z) := by
  unfold trkS2_weight
  fun_prop

/-- The weighted density `(1+|v|²) w` is measurable. -/
lemma trkS2_weighted_measurable (m lam : ℝ) :
    Measurable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkS2_weight m lam z) := by
  have h1 : Measurable (fun z : Phase => 1 + ‖z.2‖ ^ 2) := by fun_prop
  exact h1.mul (trkS2_weight_measurable m lam)

/-- The weighted density is dominated by a Gaussian in the velocity. -/
lemma trkS2_weighted_le_exp {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) (z : Phase) :
    (1 + ‖z.2‖ ^ 2) * trkS2_weight m lam z ≤
      (1 + 2 / lam) * Real.exp (-(lam / 2) * ‖z.2‖ ^ 2) := by
  unfold trkS2_weight
  have hpoly_nn : 0 ≤ (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) := Real.rpow_nonneg (by positivity) _
  have hpoly_le : (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) ≤ 1 := trkX2_poly_le_one m hm z.1
  have hexp_pos : 0 < Real.exp (-(lam * ‖z.2‖ ^ 2)) := Real.exp_pos _
  have hstep1 : (1 + ‖z.2‖ ^ 2) *
      ((1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(lam * ‖z.2‖ ^ 2)))
      ≤ (1 + ‖z.2‖ ^ 2) * Real.exp (-(lam * ‖z.2‖ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(lam * ‖z.2‖ ^ 2))
        ≤ 1 * Real.exp (-(lam * ‖z.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hpoly_le hexp_pos.le
      _ = Real.exp (-(lam * ‖z.2‖ ^ 2)) := one_mul _
  have hstep2 := trkS2_one_add_sq_mul_exp_le hlam ‖z.2‖
  have harg : -(lam / 2 * ‖z.2‖ ^ 2) = -(lam / 2) * ‖z.2‖ ^ 2 := by ring
  rw [harg] at hstep2
  exact hstep1.trans hstep2

/-- The constant for the weighted spatial density and mass. -/
noncomputable def trkS2_weightDensityConst (T C₀ m lam : ℝ) : ℝ :=
  max ((1 + 2 / lam) * Real.exp ((lam / 2) * (C₀ * T) ^ 2) *
        trkX2_velInt ((lam / 2) / 2))
      ((1 + 2 / lam) * trkX2_posInt m * trkX2_velInt (lam / 2)) + 1

/-- The constant for the initial-density spatial image. -/
noncomputable def trkS2_fInDensityConst (T C₀ m κ : ℝ) : ℝ :=
  max 0 (max (C₀ * Real.exp (κ * (C₀ * T) ^ 2) * trkX2_velInt (κ / 2))
      (C₀ * (trkX2_posInt m * trkX2_velInt κ))) + 1


/-! ## The two spatial-image density and mass theorems -/

/-- Weighted spatial image: bounded density and finite mass with the explicit constant
`trkS2_weightDensityConst`, given continuity and volume preservation of the flow. -/
theorem trkS2_weight_densityMass
    {T C₀ m κ lam ν : ℝ}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hlam : 0 < lam)
    (hν0 : 0 ≤ ν) (_hν1 : ν ≤ 1)
    {E : ℝ → Pos → Pos}
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos,
      ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    (hE_cd : ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x))
    (hE_meas : ∀ x : Pos, Measurable (fun t : ℝ => E t x))
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase}
    (hΦ : trkS2FlowEq ν E T Φ)
    (hcont : ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      Continuous (Φ p s t))
    (hvol : ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      Measure.map (Φ p s t) volume = volume)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    trkS2_densityMass
      (trkS2_spatialImage Φ p s t
        (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkS2_weight m lam z))
      (trkS2_weightDensityConst T C₀ m lam) := by
  let hEdata : trkS2_FieldData T C₀ E :=
    ⟨hE_bdd, hE_lip, fun t ht => (hE_cd t ht).continuous, hE_meas⟩
  have hC₀ : 0 ≤ C₀ :=
    (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT.le⟩ 0)
  have hbij : Function.Bijective (Φ p s t) :=
    trkS2_flowEq_bijective hEdata hν0 hT.le hΦ p hs hst htT
  have hΦcont : Continuous (Φ p s t) := hcont p s t hs hst htT
  have hΦvol : Measure.map (Φ p s t) volume = volume := hvol p s t hs hst htT
  have hD : 0 ≤ C₀ * T := mul_nonneg hC₀ hT.le
  have hback : ∀ z : Phase,
      ‖z.2 - ((Φ p s t z).2 - trkS2_noise ν p s t)‖ ≤ C₀ * T := by
    intro z
    have h1 := trkS2_flowEq_velocity_shift hC₀ hE_bdd hΦ p hs hst htT z
    have hts : t - s ≤ T := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hts hC₀)
  have hmpos : 0 < m := by linarith
  have hK : 0 ≤ 1 + 2 / lam := by
    have h2 : 0 < 2 / lam := by positivity
    linarith
  have hκ0 : 0 < lam / 2 := by positivity
  have hFm : Measurable (fun z : Phase =>
      (1 + ‖z.2‖ ^ 2) * trkS2_weight m lam z) :=
    trkS2_weighted_measurable m lam
  have hFnn : ∀ z : Phase, 0 ≤ (1 + ‖z.2‖ ^ 2) * trkS2_weight m lam z :=
    fun z => mul_nonneg (by positivity) (trkS2_weight_nonneg m lam z)
  have hFbound : ∀ z : Phase, (1 + ‖z.2‖ ^ 2) * trkS2_weight m lam z ≤
      (1 + 2 / lam) * Real.exp (-(lam / 2) * ‖z.2‖ ^ 2) :=
    fun z => trkS2_weighted_le_exp hmpos hlam z
  have hmass : (∫⁻ z : Phase,
      ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) * trkS2_weight m lam z) ∂volume)
      ≤ ENNReal.ofReal ((1 + 2 / lam) * trkX2_posInt m * trkX2_velInt (lam / 2)) :=
    trkS2_weighted_lintegral_le m lam hm hlam
  let M : ℝ := (1 + 2 / lam) * trkX2_posInt m * trkX2_velInt (lam / 2)
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg hK (trkX2_posInt_nonneg m)) (trkX2_velInt_nonneg _)
  let B : ℝ := (1 + 2 / lam) * Real.exp ((lam / 2) * (C₀ * T) ^ 2) *
    trkX2_velInt ((lam / 2) / 2)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (trkX2_velInt_nonneg _)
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
  exact trkS2_spatialImage_densityMass_of_exp_bound hΦcont hbij hΦvol hback hFm hFnn
    hD hK hκ0 hFbound hmass hM_nn hC_nn hCB hCM

/-- Initial-density spatial image: bounded density and finite mass with the explicit
constant `trkS2_fInDensityConst`, given continuity and volume preservation of the flow. -/
theorem trkS2_fIn_densityMass
    {T C₀ m κ ν : ℝ}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν0 : 0 ≤ ν) (_hν1 : ν ≤ 1)
    {E : ℝ → Pos → Pos}
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos,
      ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    (hE_cd : ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x))
    (hE_meas : ∀ x : Pos, Measurable (fun t : ℝ => E t x))
    {fIn : Phase → ℝ} (hfInm : Measurable fIn) (hfInnn : ∀ z : Phase, 0 ≤ fIn z)
    (hfInb : ∀ z : Phase, fIn z ≤ C₀ * trkS2_weight m κ z)
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase}
    (hΦ : trkS2FlowEq ν E T Φ)
    (hcont : ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      Continuous (Φ p s t))
    (hvol : ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      Measure.map (Φ p s t) volume = volume)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    trkS2_densityMass (trkS2_spatialImage Φ p s t fIn)
      (trkS2_fInDensityConst T C₀ m κ) := by
  let hEdata : trkS2_FieldData T C₀ E :=
    ⟨hE_bdd, hE_lip, fun t ht => (hE_cd t ht).continuous, hE_meas⟩
  have hC₀ : 0 ≤ C₀ :=
    (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT.le⟩ 0)
  have hbij : Function.Bijective (Φ p s t) :=
    trkS2_flowEq_bijective hEdata hν0 hT.le hΦ p hs hst htT
  have hΦcont : Continuous (Φ p s t) := hcont p s t hs hst htT
  have hΦvol : Measure.map (Φ p s t) volume = volume := hvol p s t hs hst htT
  have hD : 0 ≤ C₀ * T := mul_nonneg hC₀ hT.le
  have hback : ∀ z : Phase,
      ‖z.2 - ((Φ p s t z).2 - trkS2_noise ν p s t)‖ ≤ C₀ * T := by
    intro z
    have h1 := trkS2_flowEq_velocity_shift hC₀ hE_bdd hΦ p hs hst htT z
    have hts : t - s ≤ T := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hts hC₀)
  have hmpos : 0 < m := by linarith
  have hFbound : ∀ z : Phase, fIn z ≤ C₀ * Real.exp (-κ * ‖z.2‖ ^ 2) := by
    intro z
    have hwle : trkS2_weight m κ z ≤ Real.exp (-κ * ‖z.2‖ ^ 2) := by
      have h := trkS2_weight_le_exp (m := m) (κ := κ) hmpos z
      convert h using 2
      ring
    exact (hfInb z).trans (mul_le_mul_of_nonneg_left hwle hC₀)
  have hmeas_w : AEMeasurable (fun z : Phase =>
      ENNReal.ofReal (trkS2_weight m κ z)) volume :=
    (ENNReal.measurable_ofReal.comp (trkS2_weight_measurable m κ)).aemeasurable
  have hmass : (∫⁻ z : Phase, ENNReal.ofReal (fIn z) ∂volume)
      ≤ ENNReal.ofReal (C₀ * (trkX2_posInt m * trkX2_velInt κ)) := by
    have hmono := lintegral_mono (μ := volume)
      (fun z : Phase => ENNReal.ofReal_le_ofReal (hfInb z))
    refine hmono.trans (le_of_eq ?_)
    have hcongr : (fun z : Phase => ENNReal.ofReal (C₀ * trkS2_weight m κ z)) =
        fun z : Phase => ENNReal.ofReal C₀ *
          ENNReal.ofReal (trkS2_weight m κ z) := by
      funext z
      exact ENNReal.ofReal_mul hC₀
    rw [hcongr, lintegral_const_mul'' _ hmeas_w]
    rw [trkS2_weight_lintegral m κ hm hκ]
    rw [← ENNReal.ofReal_mul hC₀]
  let M : ℝ := C₀ * (trkX2_posInt m * trkX2_velInt κ)
  have hM_nn : 0 ≤ M :=
    mul_nonneg hC₀ (mul_nonneg (trkX2_posInt_nonneg m) (trkX2_velInt_nonneg _))
  let B : ℝ := C₀ * Real.exp (κ * (C₀ * T) ^ 2) * trkX2_velInt (κ / 2)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg hC₀ (Real.exp_pos _).le) (trkX2_velInt_nonneg _)
  have hC_nn : 0 ≤ trkS2_fInDensityConst T C₀ m κ := by
    unfold trkS2_fInDensityConst
    have h0 : (0 : ℝ) ≤ max 0 (max B M) := le_max_left _ _
    linarith
  have hCB : B ≤ trkS2_fInDensityConst T C₀ m κ := by
    unfold trkS2_fInDensityConst
    have h1 : B ≤ max B M := le_max_left _ _
    have h2 : max B M ≤ max 0 (max B M) := le_max_right _ _
    linarith
  have hCM : M ≤ trkS2_fInDensityConst T C₀ m κ := by
    unfold trkS2_fInDensityConst
    have h1 : M ≤ max B M := le_max_right _ _
    have h2 : max B M ≤ max 0 (max B M) := le_max_right _ _
    linarith
  exact trkS2_spatialImage_densityMass_of_exp_bound hΦcont hbij hΦvol hback
    hfInm hfInnn hD hC₀ hκ hFbound hmass hM_nn hC_nn hCB hCM


/-- The phase-volume preservation input supplied by the `C¹`/volume part of block S2:
for every uniform Carathéodory field and every family satisfying the reference flow
equation, the endpoint map preserves phase-space Lebesgue measure. -/
def trkS2FlowVolumePreserving : Prop :=
  ∀ (T C₀ : ℝ) (E : ℝ → Pos → Pos) (ν : ℝ),
    trkS2_FieldData T C₀ E → 0 ≤ ν → 0 ≤ T →
    ∀ (Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase),
      trkS2FlowEq ν E T Φ →
      ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
        Measure.map (Φ p s t) volume = volume

/-- `trkS2WeightDensity` from phase-volume preservation of the reference flow. -/
theorem trkS2WeightDensity_of_volumePreserving (hVol : trkS2FlowVolumePreserving) :
    trkS2WeightDensity := by
  intro T C₀ m κ lam hT hm hκ hlam
  refine ⟨trkS2_weightDensityConst T C₀ m lam, ?_, ?_⟩
  · unfold trkS2_weightDensityConst
    have hK : 0 ≤ 1 + 2 / lam := by
      have h2 : 0 < 2 / lam := by positivity
      linarith
    have hB : 0 ≤ (1 + 2 / lam) * Real.exp ((lam / 2) * (C₀ * T) ^ 2) *
        trkX2_velInt ((lam / 2) / 2) :=
      mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (trkX2_velInt_nonneg _)
    have hle := le_max_left
      ((1 + 2 / lam) * Real.exp ((lam / 2) * (C₀ * T) ^ 2) *
        trkX2_velInt ((lam / 2) / 2))
      ((1 + 2 / lam) * trkX2_posInt m * trkX2_velInt (lam / 2))
    linarith
  · intro ν hν0 hν1 E hE_bdd hE_lip hE_cd hE_meas Φ hΦ p s t hs hst htT
    let hEdata : trkS2_FieldData T C₀ E :=
      ⟨hE_bdd, hE_lip, fun r hr => (hE_cd r hr).continuous, hE_meas⟩
    exact trkS2_weight_densityMass hT hm hκ hlam hν0 hν1 hE_bdd hE_lip hE_cd hE_meas hΦ
      (fun p s t hs hst htT =>
        trkS2_flowEq_continuous hEdata hν0 hT.le hΦ p hs hst htT)
      (fun p s t hs hst htT =>
        hVol T C₀ E ν hEdata hν0 hT.le Φ hΦ p s t hs hst htT)
      p hs hst htT

/-- `trkS2FInDensity` from phase-volume preservation of the reference flow. -/
theorem trkS2FInDensity_of_volumePreserving (hVol : trkS2FlowVolumePreserving) :
    trkS2FInDensity := by
  intro T C₀ m κ hT hm hκ
  refine ⟨trkS2_fInDensityConst T C₀ m κ, ?_, ?_⟩
  · unfold trkS2_fInDensityConst
    have h0 : (0 : ℝ) ≤ max 0 (max (C₀ * Real.exp (κ * (C₀ * T) ^ 2) * trkX2_velInt (κ / 2))
        (C₀ * (trkX2_posInt m * trkX2_velInt κ))) := le_max_left _ _
    linarith
  · intro ν hν0 hν1 E hE_bdd hE_lip hE_cd hE_meas fIn hfInm hfInnn hfInb Φ hΦ p s t hs hst htT
    let hEdata : trkS2_FieldData T C₀ E :=
      ⟨hE_bdd, hE_lip, fun r hr => (hE_cd r hr).continuous, hE_meas⟩
    exact trkS2_fIn_densityMass hT hm hκ hν0 hν1 hE_bdd hE_lip hE_cd hE_meas
      hfInm hfInnn hfInb hΦ
      (fun p s t hs hst htT =>
        trkS2_flowEq_continuous hEdata hν0 hT.le hΦ p hs hst htT)
      (fun p s t hs hst htT =>
        hVol T C₀ E ν hEdata hν0 hT.le Φ hΦ p s t hs hst htT)
      p hs hst htT


/-- Volume preservation stated for the canonical flow map `trkS2_flowMap` alone. -/
def trkS2FlowMapVolumePreserving : Prop :=
  ∀ (T C₀ : ℝ) (E : ℝ → Pos → Pos) (ν : ℝ)
    (hE : trkS2_FieldData T C₀ E) (hν : 0 ≤ ν) (hT : 0 ≤ T),
    ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      Measure.map (trkS2_flowMap hE hT hν p s t) volume = volume

/-- Volume preservation of the canonical flow map implies `trkS2FlowVolumePreserving`. -/
theorem trkS2FlowVolumePreserving_of_flowMap (hVol : trkS2FlowMapVolumePreserving) :
    trkS2FlowVolumePreserving := by
  intro T C₀ E ν hE hν hT Φ hΦ p s t hs hst htT
  have hEq := trkS2_flowEq_eq_flowMap hE hT hν hΦ p hs hst htT
  rw [hEq]
  exact hVol T C₀ E ν hE hν hT p s t hs hst htT

/-- `trkS2WeightDensity` from volume preservation of the canonical flow map. -/
theorem trkS2WeightDensity_of_flowMapVolumePreserving
    (hVol : trkS2FlowMapVolumePreserving) : trkS2WeightDensity :=
  trkS2WeightDensity_of_volumePreserving (trkS2FlowVolumePreserving_of_flowMap hVol)

/-- `trkS2FInDensity` from volume preservation of the canonical flow map. -/
theorem trkS2FInDensity_of_flowMapVolumePreserving
    (hVol : trkS2FlowMapVolumePreserving) : trkS2FInDensity :=
  trkS2FInDensity_of_volumePreserving (trkS2FlowVolumePreserving_of_flowMap hVol)

end VPFPChaos.Tracking.S2

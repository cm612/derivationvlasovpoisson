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

/-!
# Block S2: spatial image densities and masses — measurable inverse, image density formula and Gaussian domination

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

/-! ## Measurable inverse and the image density formula -/

/-- A continuous bijection of phase space has a measurable two-sided inverse. -/
lemma trkS2_exists_measurable_inverse {f : Phase → Phase}
    (hfcont : Continuous f) (hbij : Function.Bijective f) :
    ∃ Ψ : Phase → Phase, Measurable Ψ ∧ (∀ z : Phase, Ψ (f z) = z) ∧
      (∀ y : Phase, f (Ψ y) = y) := by
  let emb := hfcont.measurableEmbedding hbij.1
  refine ⟨emb.invFun, emb.measurable_invFun, emb.leftInverse_invFun, ?_⟩
  intro y
  obtain ⟨z, rfl⟩ := hbij.2 y
  rw [emb.leftInverse_invFun z]

/-- The spatial image measure is the Lebesgue measure with the velocity-marginal
density `x ↦ ∫ F(Ψ(x,v)) dv`, where `Ψ` is any measurable left inverse of the
volume-preserving phase flow. -/
lemma trkS2_spatialImage_eq_withDensity
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase} {p : C(ℝ≥0, Pos)} {s t : ℝ}
    (hΦmeas : Measurable (Φ p s t))
    (hvol : Measure.map (Φ p s t) volume = volume)
    {Ψ : Phase → Phase} (hΨmeas : Measurable Ψ)
    (hleft : ∀ z : Phase, Ψ (Φ p s t z) = z)
    {F : Phase → ℝ} (hFm : Measurable F) (hFnn : ∀ z : Phase, 0 ≤ F z) :
    trkS2_spatialImage Φ p s t F =
      volume.withDensity (fun x : Pos =>
        ∫⁻ v : Pos, ENNReal.ofReal (F (Ψ (x, v))) ∂volume) := by
  let X : Phase → Pos := fun z => (Φ p s t z).1
  have hXmeas : Measurable X := measurable_fst.comp hΦmeas
  let g : Pos → ℝ≥0∞ := fun x =>
    ∫⁻ v : Pos, ENNReal.ofReal (F (Ψ (x, v))) ∂volume
  have hFΨmeas : Measurable (fun y : Phase => ENNReal.ofReal (F (Ψ y))) :=
    ENNReal.measurable_ofReal.comp (hFm.comp hΨmeas)
  have hgmeas : Measurable g := by
    have huncurry_eq : (Function.uncurry
        (fun x v : Pos => ENNReal.ofReal (F (Ψ (x, v))))) =
        (fun y : Phase => ENNReal.ofReal (F (Ψ y))) := by
      funext y
      rcases y with ⟨x, v⟩
      rfl
    have hmeas : Measurable (fun x : Pos => ∫⁻ v : Pos,
        ENNReal.ofReal (F (Ψ (x, v))) ∂volume) :=
      Measurable.lintegral_prod_right (ν := (volume : Measure Pos))
        (f := fun x v : Pos => ENNReal.ofReal (F (Ψ (x, v))))
        (by rwa [huncurry_eq])
    exact hmeas
  ext A hA
  rw [withDensity_apply _ hA]
  rw [trkS2_spatialImage, Measure.map_apply hXmeas hA]
  rw [withDensity_apply _ (hXmeas hA)]
  let G : Phase → ℝ≥0∞ := fun y =>
    (A.indicator (fun _ : Pos => (1 : ℝ≥0∞)) y.1) * ENNReal.ofReal (F (Ψ y))
  have hGmeas : Measurable G := by
    have h1 : Measurable (fun y : Phase =>
        (A.indicator (fun _ : Pos => (1 : ℝ≥0∞)) y.1)) :=
      (measurable_const.indicator hA).comp measurable_fst
    exact h1.mul hFΨmeas
  have hLHS : (∫⁻ z in X ⁻¹' A, ENNReal.ofReal (F z) ∂volume) =
      ∫⁻ z : Phase, G (Φ p s t z) ∂volume := by
    rw [← lintegral_indicator (hXmeas hA)]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ X ⁻¹' A
    · have hmem : (Φ p s t z).1 ∈ A := hz
      have hGval : G (Φ p s t z) = ENNReal.ofReal (F z) := by
        simp [G, Set.indicator, hmem, hleft z]
      rw [Set.indicator_of_mem hz, hGval]
    · have hmem : (Φ p s t z).1 ∉ A := hz
      have hGval : G (Φ p s t z) = 0 := by
        simp [G, Set.indicator, hmem]
      rw [Set.indicator_of_notMem hz, hGval]
  have hmapint : (∫⁻ y : Phase, G y ∂volume) =
      ∫⁻ z : Phase, G (Φ p s t z) ∂volume := by
    have h := lintegral_map (μ := volume) (f := G) hGmeas hΦmeas
    rwa [hvol] at h
  have hFubini : (∫⁻ y : Phase, G y ∂volume) =
      ∫⁻ x : Pos, (A.indicator (fun _ : Pos => (1 : ℝ≥0∞)) x) * g x ∂volume := by
    have hinner : ∀ x : Pos,
        (∫⁻ v : Pos, G (x, v) ∂volume) =
          (A.indicator (fun _ : Pos => (1 : ℝ≥0∞)) x) * g x := by
      intro x
      have hmeas_v : AEMeasurable (fun v : Pos => ENNReal.ofReal (F (Ψ (x, v)))) volume :=
        (hFΨmeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      have hfun : (fun v : Pos => G (x, v)) =
          fun v : Pos => (A.indicator (fun _ : Pos => (1 : ℝ≥0∞)) x) *
            ENNReal.ofReal (F (Ψ (x, v))) := by
        funext v
        simp [G]
      rw [hfun, lintegral_const_mul'' _ hmeas_v]
    rw [Measure.volume_eq_prod Pos Pos]
    rw [lintegral_prod G hGmeas.aemeasurable]
    apply lintegral_congr
    intro x
    exact hinner x
  have hRHS : (∫⁻ x : Pos, (A.indicator (fun _ : Pos => (1 : ℝ≥0∞)) x) * g x ∂volume) =
      ∫⁻ x in A, g x ∂volume := by
    rw [← lintegral_indicator hA]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
  calc (∫⁻ z in X ⁻¹' A, ENNReal.ofReal (F z) ∂volume)
      = ∫⁻ z : Phase, G (Φ p s t z) ∂volume := hLHS
    _ = ∫⁻ y : Phase, G y ∂volume := hmapint.symm
    _ = ∫⁻ x : Pos, (A.indicator (fun _ : Pos => (1 : ℝ≥0∞)) x) * g x ∂volume := hFubini
    _ = ∫⁻ x in A, g x ∂volume := hRHS


/-- Total mass of a spatial image measure. -/
lemma trkS2_spatialImage_univ
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase} {p : C(ℝ≥0, Pos)} {s t : ℝ}
    (hXmeas : Measurable (fun z : Phase => (Φ p s t z).1))
    {F : Phase → ℝ} :
    trkS2_spatialImage Φ p s t F Set.univ =
      ∫⁻ z : Phase, ENNReal.ofReal (F z) ∂volume := by
  rw [trkS2_spatialImage, Measure.map_apply hXmeas MeasurableSet.univ]
  rw [preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- Exponential decay transfers across a bounded shift of the velocity variable. -/
lemma trkS2_exp_le_of_norm_sub_le {κ D : ℝ} (hκ : 0 ≤ κ) (hD : 0 ≤ D)
    {a b : Pos} (h : ‖a - b‖ ≤ D) :
    Real.exp (-κ * ‖a‖ ^ 2) ≤
      Real.exp (κ * D ^ 2) * Real.exp (-((κ / 2) * ‖b‖ ^ 2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hb : ‖b‖ ≤ ‖a‖ + D := by
    have h1 : b = a - (a - b) := by abel
    rw [h1]
    calc ‖a - (a - b)‖ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + D := by linarith
  have hsq : ‖b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * D ^ 2 := by
    have hb2 : ‖b‖ ^ 2 ≤ (‖a‖ + D) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg b) hb 2
    nlinarith [sq_nonneg (‖a‖ - D), hb2]
  nlinarith [sq_nonneg ‖b‖, sq_nonneg ‖a‖, hκ, hD, hsq]

/-- Spatial-image density and mass from a Gaussian domination bound, a uniform backward
velocity shift bound, and the external regularity/volume-preservation inputs. -/
theorem trkS2_spatialImage_densityMass_of_exp_bound
    {ν D K κ0 M C : ℝ}
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase}
    {p : C(ℝ≥0, Pos)} {s t : ℝ}
    (hΦcont : Continuous (Φ p s t))
    (hbij : Function.Bijective (Φ p s t))
    (hvol : Measure.map (Φ p s t) volume = volume)
    (hback : ∀ z : Phase,
      ‖z.2 - ((Φ p s t z).2 - trkS2_noise ν p s t)‖ ≤ D)
    {F : Phase → ℝ} (hFm : Measurable F) (hFnn : ∀ z : Phase, 0 ≤ F z)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hκ0 : 0 < κ0)
    (hFbound : ∀ z : Phase, F z ≤ K * Real.exp (-κ0 * ‖z.2‖ ^ 2))
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (F z) ∂volume ≤ ENNReal.ofReal M)
    (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hCB : K * Real.exp (κ0 * D ^ 2) * trkX2_velInt (κ0 / 2) ≤ C)
    (hCM : M ≤ C) :
    trkS2_densityMass (trkS2_spatialImage Φ p s t F) C := by
  obtain ⟨Ψ, hΨmeas, hleft, hright⟩ :=
    trkS2_exists_measurable_inverse hΦcont hbij
  have hΦmeas : Measurable (Φ p s t) := hΦcont.measurable
  have hXmeas : Measurable (fun z : Phase => (Φ p s t z).1) :=
    measurable_fst.comp hΦmeas
  let gInf : Pos → ℝ≥0∞ := fun x =>
    ∫⁻ v : Pos, ENNReal.ofReal (F (Ψ (x, v))) ∂volume
  have hμeq : trkS2_spatialImage Φ p s t F = volume.withDensity gInf :=
    trkS2_spatialImage_eq_withDensity hΦmeas hvol hΨmeas hleft hFm hFnn
  have hFΨmeas : Measurable (fun y : Phase => ENNReal.ofReal (F (Ψ y))) :=
    ENNReal.measurable_ofReal.comp (hFm.comp hΨmeas)
  have hgmeas : Measurable gInf := by
    have huncurry_eq : (Function.uncurry
        (fun x v : Pos => ENNReal.ofReal (F (Ψ (x, v))))) =
        (fun y : Phase => ENNReal.ofReal (F (Ψ y))) := by
      funext y
      rcases y with ⟨x, v⟩
      rfl
    exact Measurable.lintegral_prod_right (ν := (volume : Measure Pos))
      (f := fun x v : Pos => ENNReal.ofReal (F (Ψ (x, v))))
      (by rwa [huncurry_eq])
  let q : Pos := trkS2_noise ν p s t
  have hKexp_nn : 0 ≤ K * Real.exp (κ0 * D ^ 2) :=
    mul_nonneg hK (Real.exp_pos _).le
  have hB_nn : 0 ≤ K * Real.exp (κ0 * D ^ 2) * trkX2_velInt (κ0 / 2) :=
    mul_nonneg hKexp_nn (trkX2_velInt_nonneg _)
  have hg_le : ∀ x : Pos, gInf x ≤
      ENNReal.ofReal (K * Real.exp (κ0 * D ^ 2) * trkX2_velInt (κ0 / 2)) := by
    intro x
    have hinner : ∀ v : Pos, ENNReal.ofReal (F (Ψ (x, v))) ≤
        ENNReal.ofReal (K * Real.exp (κ0 * D ^ 2)) *
          ENNReal.ofReal (Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2))) := by
      intro v
      let z : Phase := Ψ (x, v)
      have hzΦ : Φ p s t z = (x, v) := hright (x, v)
      have hnorm : ‖z.2 - (v - q)‖ ≤ D := by
        have h := hback z
        rw [hzΦ] at h
        exact h
      have hz_bound : F z ≤ K * Real.exp (κ0 * D ^ 2) *
          Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2)) := by
        have h1 : F z ≤ K * Real.exp (-κ0 * ‖z.2‖ ^ 2) := hFbound z
        have h2 : Real.exp (-κ0 * ‖z.2‖ ^ 2) ≤ Real.exp (κ0 * D ^ 2) *
            Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2)) :=
          trkS2_exp_le_of_norm_sub_le hκ0.le hD hnorm
        calc F z ≤ K * Real.exp (-κ0 * ‖z.2‖ ^ 2) := h1
          _ ≤ K * (Real.exp (κ0 * D ^ 2) *
              Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2))) :=
              mul_le_mul_of_nonneg_left h2 hK
          _ = K * Real.exp (κ0 * D ^ 2) *
              Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2)) := by ring
      calc ENNReal.ofReal (F z)
          ≤ ENNReal.ofReal (K * Real.exp (κ0 * D ^ 2) *
              Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2))) :=
            ENNReal.ofReal_le_ofReal hz_bound
        _ = ENNReal.ofReal (K * Real.exp (κ0 * D ^ 2)) *
              ENNReal.ofReal (Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2))) :=
            ENNReal.ofReal_mul hKexp_nn
    have hmono := lintegral_mono (μ := volume) (fun v => hinner v)
    have hvmeas : AEMeasurable (fun v : Pos =>
        ENNReal.ofReal (Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2)))) volume :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
    have hcalc : (∫⁻ v : Pos, ENNReal.ofReal (K * Real.exp (κ0 * D ^ 2)) *
          ENNReal.ofReal (Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2))) ∂volume)
        = ENNReal.ofReal (K * Real.exp (κ0 * D ^ 2) * trkX2_velInt (κ0 / 2)) := by
      rw [lintegral_const_mul'' _ hvmeas]
      rw [trkS2_lintegral_exp_sub (by positivity) q]
      rw [← ENNReal.ofReal_mul hKexp_nn]
    exact hmono.trans (le_of_eq hcalc)
  let g : Pos → ℝ := fun x => (gInf x).toReal
  have hg_meas : Measurable g := ENNReal.measurable_toReal.comp hgmeas
  have hg_bdd : ∀ x : Pos, 0 ≤ g x ∧ g x ≤ C := by
    intro x
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have h1 : g x ≤ K * Real.exp (κ0 * D ^ 2) * trkX2_velInt (κ0 / 2) :=
      ENNReal.toReal_le_of_le_ofReal hB_nn (hg_le x)
    exact h1.trans hCB
  have hg_ofReal : ∀ x : Pos, ENNReal.ofReal (g x) = gInf x := by
    intro x
    have hne : gInf x ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hg_le x)
    exact ENNReal.ofReal_toReal hne
  have hμ_density : trkS2_spatialImage Φ p s t F =
      volume.withDensity (fun x : Pos => ENNReal.ofReal (g x)) := by
    rw [hμeq]
    congr 1
    funext x
    exact (hg_ofReal x).symm
  have hbd : trkS2_boundedDensity (trkS2_spatialImage Φ p s t F) C :=
    ⟨g, hg_meas, hg_bdd, hμ_density⟩
  have hmass_bound : trkS2_spatialImage Φ p s t F Set.univ ≤ ENNReal.ofReal C := by
    rw [trkS2_spatialImage_univ hXmeas]
    exact hmass.trans (ENNReal.ofReal_le_ofReal hCM)
  exact ⟨hbd, hmass_bound⟩

end VPFPChaos.Tracking.S2

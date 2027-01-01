module

public import VPFPChaos.Tracking.A4.A4Preimage
public import VPFPChaos.Tracking.A4.A4Densities
public import VPFPChaos.Tracking.S2.SpatialDensityImage
public import VPFPChaos.Tracking.S2.SpatialDensityMain
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# A4 support: spatial density from a uniform preimage volume bound

`trkA4_end_preimage_volume_le` gives a uniform upper bound
`volume (Φ⁻¹ S) ≤ Cv * volume S` for the fixed-noise endpoint map without using a
spatial `C¹` hypothesis.  This is weaker than exact phase-volume preservation, but it
is enough for the weighted spatial-density bound: the pushforward of Lebesgue measure
under the flow has a Radon–Nikodym density bounded by `Cv`, and multiplying the
S2 exponential-domination integral by this bounded density only multiplies the final
constant by `Cv`.  This file carries out that argument and proves
`trkA4_WeightDensityLipschitz` unconditionally.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-! ## Spatial image with a bounded Radon–Nikodym flow density -/

/-- With a measurable left inverse `Ψ` of the flow `Φ p s t`, the pushforward of the
weighted volume under the spatial projection equals the Lebesgue-with-density measure
whose density is the velocity integral of `F (Ψ(x,v)) * ρ(x,v)`, where `ρ` is a
measurable density with `Measure.map (Φ p s t) volume = volume.withDensity ρ`. -/
lemma trkA4_spatialImage_eq_withDensity_of_preimage
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase} {p : C(ℝ≥0, Pos)} {s t : ℝ}
    (hΦcont : Continuous (Φ p s t))
    {ρ : Phase → ℝ≥0∞} (hρmeas : Measurable ρ)
    (hmap : Measure.map (Φ p s t) volume = volume.withDensity ρ)
    {Ψ : Phase → Phase} (hΨmeas : Measurable Ψ)
    (hleft : ∀ z : Phase, Ψ (Φ p s t z) = z)
    {F : Phase → ℝ} (hFm : Measurable F) :
    trkS2_spatialImage Φ p s t F =
      volume.withDensity (fun x : Pos =>
        ∫⁻ v : Pos, ENNReal.ofReal (F (Ψ (x, v))) * ρ (x, v) ∂volume) := by
  let X : Phase → Pos := fun z => (Φ p s t z).1
  have hΦmeas : Measurable (Φ p s t) := hΦcont.measurable
  have hXmeas : Measurable X := measurable_fst.comp hΦmeas
  let g : Pos → ℝ≥0∞ := fun x =>
    ∫⁻ v : Pos, ENNReal.ofReal (F (Ψ (x, v))) * ρ (x, v) ∂volume
  have hFΨmeas : Measurable (fun y : Phase => ENNReal.ofReal (F (Ψ y))) :=
    ENNReal.measurable_ofReal.comp (hFm.comp hΨmeas)
  have hprodmeas : Measurable (fun y : Phase => ENNReal.ofReal (F (Ψ y)) * ρ y) :=
    hFΨmeas.mul hρmeas
  have hgmeas : Measurable g := by
    have huncurry_eq : (Function.uncurry
        (fun x v : Pos => ENNReal.ofReal (F (Ψ (x, v))) * ρ (x, v))) =
        (fun y : Phase => ENNReal.ofReal (F (Ψ y)) * ρ y) := by
      funext y
      rcases y with ⟨x, v⟩
      rfl
    exact Measurable.lintegral_prod_right (ν := (volume : Measure Pos))
      (f := fun x v : Pos => ENNReal.ofReal (F (Ψ (x, v))) * ρ (x, v))
      (by rwa [huncurry_eq])
  ext A hA
  rw [trkS2_spatialImage, Measure.map_apply hXmeas hA]
  rw [withDensity_apply _ (hXmeas hA)]
  rw [withDensity_apply _ hA]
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
  have hmapint : (∫⁻ z : Phase, G (Φ p s t z) ∂volume) =
      ∫⁻ y : Phase, G y ∂Measure.map (Φ p s t) volume :=
    (lintegral_map hGmeas hΦmeas).symm
  have hRhoG : (∫⁻ y : Phase, G y ∂Measure.map (Φ p s t) volume) =
      ∫⁻ y : Phase, (ρ * G) y ∂volume := by
    rw [hmap, lintegral_withDensity_eq_lintegral_mul₀ hρmeas.aemeasurable hGmeas.aemeasurable]
  have hFubini : (∫⁻ y : Phase, (ρ * G) y ∂volume) =
      ∫⁻ x : Pos, (A.indicator (fun _ : Pos => (1 : ℝ≥0∞)) x) * g x ∂volume := by
    have hinner : ∀ x : Pos,
        (∫⁻ v : Pos, (ρ * G) (x, v) ∂volume) =
          (A.indicator (fun _ : Pos => (1 : ℝ≥0∞)) x) * g x := by
      intro x
      have hfun : (fun v : Pos => (ρ * G) (x, v)) =
          fun v : Pos => (A.indicator (fun _ : Pos => (1 : ℝ≥0∞)) x) *
            (ENNReal.ofReal (F (Ψ (x, v))) * ρ (x, v)) := by
        funext v
        dsimp [G]
        ring
      have hmeas_v : AEMeasurable
          (fun v : Pos => ENNReal.ofReal (F (Ψ (x, v))) * ρ (x, v)) volume := by
        have hpair : Measurable (fun v : Pos =>
            ENNReal.ofReal (F (Ψ (x, v))) * ρ (x, v)) :=
          hprodmeas.comp (measurable_const.prodMk measurable_id)
        exact hpair.aemeasurable
      rw [hfun, lintegral_const_mul'' _ hmeas_v]
    rw [Measure.volume_eq_prod Pos Pos]
    rw [lintegral_prod (fun y : Phase => (ρ * G) y) (hρmeas.mul hGmeas).aemeasurable]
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
    _ = ∫⁻ y : Phase, G y ∂Measure.map (Φ p s t) volume := hmapint
    _ = ∫⁻ y : Phase, (ρ * G) y ∂volume := hRhoG
    _ = ∫⁻ x : Pos, (A.indicator (fun _ : Pos => (1 : ℝ≥0∞)) x) * g x ∂volume := hFubini
    _ = ∫⁻ x in A, g x ∂volume := hRHS

/-! ## Density and mass from exponential domination and a preimage bound -/

/-- Spatial-image density and mass from a Gaussian domination bound, a uniform backward
velocity shift bound, and a uniform preimage volume bound `volume (Φ⁻¹ S) ≤ Cv * volume S`
(with `Cv ≥ 1`), replacing exact phase-volume preservation. -/
theorem trkA4_spatialImage_densityMass_of_preimage_bound
    {ν D K κ0 M C Cv : ℝ}
    {Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase}
    {p : C(ℝ≥0, Pos)} {s t : ℝ}
    (hΦcont : Continuous (Φ p s t))
    (hbij : Function.Bijective (Φ p s t))
    (hpre : ∀ S : Set Phase, MeasurableSet S →
      volume ((Φ p s t) ⁻¹' S) ≤ ENNReal.ofReal Cv * volume S)
    (hCv1 : 1 ≤ Cv)
    (hback : ∀ z : Phase,
      ‖z.2 - ((Φ p s t z).2 - trkS2_noise ν p s t)‖ ≤ D)
    {F : Phase → ℝ} (hFm : Measurable F) (hFnn : ∀ z : Phase, 0 ≤ F z)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hκ0 : 0 < κ0)
    (hFbound : ∀ z : Phase, F z ≤ K * Real.exp (-κ0 * ‖z.2‖ ^ 2))
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (F z) ∂volume ≤ ENNReal.ofReal M)
    (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hCB : K * Real.exp (κ0 * D ^ 2) * VPFPChaos.Tracking.X2.trkX2_velInt (κ0 / 2) ≤ C)
    (hCM : M ≤ C) :
    trkS2_densityMass (trkS2_spatialImage Φ p s t F) (Cv * C) := by
  obtain ⟨Ψ, hΨmeas, hleft, hright⟩ :=
    trkS2_exists_measurable_inverse hΦcont hbij
  have hΦmeas : Measurable (Φ p s t) := hΦcont.measurable
  have hXmeas : Measurable (fun z : Phase => (Φ p s t z).1) :=
    measurable_fst.comp hΦmeas
  let ν' : Measure Phase := Measure.map (Φ p s t) volume
  letI : ν'.HaveLebesgueDecomposition volume :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite ν' volume
  have hle : ν' ≤ ENNReal.ofReal Cv • volume := by
    rw [Measure.le_iff]
    intro S hS
    rw [Measure.map_apply hΦmeas hS]
    simpa [smul_eq_mul] using hpre S hS
  have hac : ν' ≪ volume := Measure.absolutelyContinuous_of_le_smul hle
  let ρ : Phase → ℝ≥0∞ := ν'.rnDeriv volume
  have hρmeas : Measurable ρ := Measure.measurable_rnDeriv _ _
  have hmap : ν' = volume.withDensity ρ := by
    exact (Measure.withDensity_rnDeriv_eq ν' volume hac).symm
  have hρ_bound : ∀ᵐ y ∂volume, ρ y ≤ ENNReal.ofReal Cv := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hρmeas ?_
    intro S hS _hSfin
    rw [Measure.setLIntegral_rnDeriv hac S, setLIntegral_const]
    rw [Measure.map_apply hΦmeas hS]
    exact hpre S hS
  let ρb : Phase → ℝ≥0∞ := fun y => min (ρ y) (ENNReal.ofReal Cv)
  have hρb_meas : Measurable ρb := hρmeas.min measurable_const
  have hρb_eq : ρb =ᵐ[volume] ρ := by
    filter_upwards [hρ_bound] with y hy
    exact min_eq_left hy
  have hρb_le : ∀ y : Phase, ρb y ≤ ENNReal.ofReal Cv := fun y => min_le_right _ _
  have hmap_b : ν' = volume.withDensity ρb := by
    rw [hmap, ← withDensity_congr_ae hρb_eq]
  let gInf : Pos → ℝ≥0∞ := fun x =>
    ∫⁻ v : Pos, ENNReal.ofReal (F (Ψ (x, v))) * ρb (x, v) ∂volume
  have hμeq : trkS2_spatialImage Φ p s t F = volume.withDensity gInf :=
    trkA4_spatialImage_eq_withDensity_of_preimage hΦcont hρb_meas hmap_b
      hΨmeas hleft hFm
  have hFΨmeas : Measurable (fun y : Phase => ENNReal.ofReal (F (Ψ y))) :=
    ENNReal.measurable_ofReal.comp (hFm.comp hΨmeas)
  have hprodmeas : Measurable (fun y : Phase => ENNReal.ofReal (F (Ψ y)) * ρb y) :=
    hFΨmeas.mul hρb_meas
  have hgmeas : Measurable gInf := by
    have huncurry_eq : (Function.uncurry
        (fun x v : Pos => ENNReal.ofReal (F (Ψ (x, v))) * ρb (x, v))) =
        (fun y : Phase => ENNReal.ofReal (F (Ψ y)) * ρb y) := by
      funext y
      rcases y with ⟨x, v⟩
      rfl
    exact Measurable.lintegral_prod_right (ν := (volume : Measure Pos))
      (f := fun x v : Pos => ENNReal.ofReal (F (Ψ (x, v))) * ρb (x, v))
      (by rwa [huncurry_eq])
  have hCv_nn : 0 ≤ Cv := by linarith
  have hKCv_nn : 0 ≤ K * Real.exp (κ0 * D ^ 2) * Cv :=
    mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) hCv_nn
  have hg_le : ∀ x : Pos, gInf x ≤ ENNReal.ofReal (Cv * C) := by
    intro x
    let q : Pos := trkS2_noise ν p s t
    have hinner : ∀ v : Pos, ENNReal.ofReal (F (Ψ (x, v))) * ρb (x, v) ≤
        ENNReal.ofReal (K * Real.exp (κ0 * D ^ 2) * Cv) *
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
      calc ENNReal.ofReal (F z) * ρb (x, v)
          ≤ ENNReal.ofReal (F z) * ENNReal.ofReal Cv := by
            gcongr
            exact hρb_le (x, v)
        _ = ENNReal.ofReal (F z * Cv) := by
            rw [ENNReal.ofReal_mul (hFnn z)]
        _ ≤ ENNReal.ofReal ((K * Real.exp (κ0 * D ^ 2) *
              Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2))) * Cv) := by
            apply ENNReal.ofReal_le_ofReal
            exact mul_le_mul_of_nonneg_right hz_bound hCv_nn
        _ = ENNReal.ofReal (K * Real.exp (κ0 * D ^ 2) * Cv) *
              ENNReal.ofReal (Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2))) := by
            rw [show K * Real.exp (κ0 * D ^ 2) *
                Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2)) * Cv =
                (K * Real.exp (κ0 * D ^ 2) * Cv) *
                  Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2)) by ring,
              ENNReal.ofReal_mul hKCv_nn]
    have hmono := lintegral_mono (μ := volume) (fun v => hinner v)
    have hvmeas : AEMeasurable (fun v : Pos =>
        ENNReal.ofReal (Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2)))) volume :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
    have hcalc : (∫⁻ v : Pos, ENNReal.ofReal (K * Real.exp (κ0 * D ^ 2) * Cv) *
          ENNReal.ofReal (Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2))) ∂volume)
        = ENNReal.ofReal (K * Real.exp (κ0 * D ^ 2) * Cv *
            VPFPChaos.Tracking.X2.trkX2_velInt (κ0 / 2)) := by
      rw [lintegral_const_mul'' _ hvmeas]
      rw [trkS2_lintegral_exp_sub (by positivity) q]
      rw [← ENNReal.ofReal_mul hKCv_nn]
    calc gInf x
        ≤ ∫⁻ v : Pos, ENNReal.ofReal (K * Real.exp (κ0 * D ^ 2) * Cv) *
            ENNReal.ofReal (Real.exp (-((κ0 / 2) * ‖v - q‖ ^ 2))) ∂volume := hmono
      _ = ENNReal.ofReal (K * Real.exp (κ0 * D ^ 2) * Cv *
            VPFPChaos.Tracking.X2.trkX2_velInt (κ0 / 2)) := hcalc
      _ ≤ ENNReal.ofReal (Cv * C) := by
        apply ENNReal.ofReal_le_ofReal
        calc K * Real.exp (κ0 * D ^ 2) * Cv *
              VPFPChaos.Tracking.X2.trkX2_velInt (κ0 / 2)
            = Cv * (K * Real.exp (κ0 * D ^ 2) *
                VPFPChaos.Tracking.X2.trkX2_velInt (κ0 / 2)) := by ring
          _ ≤ Cv * C := mul_le_mul_of_nonneg_left hCB hCv_nn
  let g : Pos → ℝ := fun x => (gInf x).toReal
  have hg_meas : Measurable g := ENNReal.measurable_toReal.comp hgmeas
  have hCvC_nn : 0 ≤ Cv * C := mul_nonneg hCv_nn hC
  have hg_bdd : ∀ x : Pos, 0 ≤ g x ∧ g x ≤ Cv * C := by
    intro x
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal hCvC_nn (hg_le x)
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
  have hbd : trkS2_boundedDensity (trkS2_spatialImage Φ p s t F) (Cv * C) :=
    ⟨g, hg_meas, hg_bdd, hμ_density⟩
  have hmass_bound : trkS2_spatialImage Φ p s t F Set.univ ≤ ENNReal.ofReal (Cv * C) := by
    rw [trkS2_spatialImage_univ hXmeas]
    refine hmass.trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hC_le : C ≤ Cv * C := by nlinarith
    exact hCM.trans hC_le
  exact ⟨hbd, hmass_bound⟩
end VPFPChaos.Tracking.A4

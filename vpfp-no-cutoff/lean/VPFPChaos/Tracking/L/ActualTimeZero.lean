module
public import VPFPChaos.Tracking.L.TruncatedCoulombKernel
public import VPFPChaos.Tracking.L.InitialForce

/-!
# Block L: uniform density and tail control for the actual time-zero reference law

For an `IsData` datum, the reference spatial law at time zero is the initial position
marginal `trkL_spatialMeasure fIn`.  Using the integrated `IsData` density bound we prove:

* `trkL_refSpatialLaw_zero_eq` identifies the time-zero reference spatial law;
* `trkL_refSpatialLaw_zero_densityBoundedBy` gives its `trkL_densityBoundedBy` predicate;
* `trkL_refSpatialLaw_zero_kernel_ball_le` is the uniform small-ball Coulomb bound;
* `trkL_refSpatialLaw_zero_kernel_tail_le` is the uniform large-radius tail bound;
* `trkL_refSpatialLaw_zero_kernel_translate_le` bounds the full translated Coulomb integral
  uniformly in the translation.

This is the `IsData`-level uniform density/tail control at time zero.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.X2

/-- The spatial law of the reference position at time `s`. -/
noncomputable def trkL_refSpatialLaw (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (s : ℝ) : Measure Pos :=
  (oneLaw fIn W).map (fun p : Phase × C(ℝ≥0, Pos) => (γ p s).1)


/-- Under `IsData`, the reference spatial law at time zero is the initial position measure. -/
lemma trkL_refSpatialLaw_zero_eq {T C₀ m κ ν : ℝ} (hT : 0 < T)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) :
    trkL_refSpatialLaw fIn W γ 0 = trkL_spatialMeasure fIn := by
  haveI hW : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  have hT0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hcongr : (fun p : Phase × C(ℝ≥0, Pos) => (γ p 0).1)
      =ᵐ[oneLaw fIn W] (fun p : Phase × C(ℝ≥0, Pos) => (p.1).1) := by
    filter_upwards [hdata.solves] with p hp
    simpa using hp.position 0 hT0
  unfold trkL_refSpatialLaw
  rw [Measure.map_congr hcongr]
  unfold oneLaw trkL_spatialMeasure
  rw [show (fun p : Phase × C(ℝ≥0, Pos) => (p.1).1)
      = Prod.fst ∘ (Prod.fst : Phase × C(ℝ≥0, Pos) → Phase) from rfl]
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod]
  simp [measure_univ]

/-- Under `IsData` with `0 < T`, `C₀ > 0` and `κ > 0`, the time-zero reference spatial law
has a Lebesgue density bounded everywhere by `trkL_spatialConst C₀ κ`. -/
theorem trkL_refSpatialLaw_zero_densityBoundedBy {T C₀ m κ ν : ℝ} (hT : 0 < T)
    (hC₀ : 0 < C₀) (hm : 3 < m) (hκ : 0 < κ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) :
    trkL_densityBoundedBy (trkL_spatialConst C₀ κ)
      (trkL_refSpatialLaw fIn W γ 0) := by
  rw [trkL_refSpatialLaw_zero_eq hT hdata]
  set A : ℝ := trkL_spatialConst C₀ κ with hAdef
  have hApos : 0 < A := by
    dsimp [A]
    unfold trkL_spatialConst
    have hv : 0 < trkX2_velInt κ := trkX2_velInt_pos hκ
    positivity
  let ρ : Pos → ℝ := fun x => (trkL_spatialDensity fIn x).toReal
  have hρmeas : Measurable ρ :=
    ENNReal.measurable_toReal.comp
      (Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp hdata.measurable))
  have hdens_le : ∀ x, trkL_spatialDensity fIn x ≤ ENNReal.ofReal A := by
    intro x
    refine (trkL_spatialDensity_le hC₀ hκ hdata.bound x).trans ?_
    have hpoly : (1 + ‖x‖ ^ 2) ^ (-(m / 2)) ≤ 1 :=
      trkX2_poly_le_one m (by linarith) x
    have hmul : A * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) ≤ A := by
      simpa using mul_le_mul_of_nonneg_left hpoly hApos.le
    exact ENNReal.ofReal_le_ofReal (by simpa [A] using hmul)
  have hρbounds : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ A := by
    intro x
    constructor
    · exact ENNReal.toReal_nonneg
    · have hfin : trkL_spatialDensity fIn x ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdens_le x)
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdens_le x)
      simpa [ENNReal.toReal_ofReal hApos.le] using this
  refine ⟨ρ, hρmeas, hρbounds, ?_⟩
  rw [trkL_spatialMeasure_eq_withDensity hdata.measurable]
  apply MeasureTheory.withDensity_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hfin : trkL_spatialDensity fIn x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdens_le x)
  exact (ENNReal.ofReal_toReal hfin).symm

/-- Uniform small-ball Coulomb bound for the actual time-zero reference spatial law. -/
theorem trkL_refSpatialLaw_zero_kernel_ball_le {T C₀ m κ ν : ℝ} (hT : 0 < T)
    (hC₀ : 0 < C₀) (hm : 3 < m) (hκ : 0 < κ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) (x : Pos) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ y in Metric.closedBall x r, ENNReal.ofReal ‖kC (x - y)‖
        ∂(trkL_refSpatialLaw fIn W γ 0)
      ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi * r)) := by
  rw [trkL_refSpatialLaw_zero_eq hT hdata]
  exact trkL_spatial_kernel_ball_le hC₀ hm hκ hdata x hr0 hr1

/-- Uniform large-radius tail bound for the actual time-zero reference spatial law:
outside a ball of radius `R ≥ 1` the Coulomb kernel is at most `R⁻²`. -/
theorem trkL_refSpatialLaw_zero_kernel_tail_le {T C₀ m κ ν : ℝ} (hT : 0 < T)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) (x : Pos) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ y in (Metric.closedBall x R)ᶜ, ENNReal.ofReal ‖kC (x - y)‖
        ∂(trkL_refSpatialLaw fIn W γ 0)
      ≤ ENNReal.ofReal (1 / R ^ 2) := by
  haveI hprob : IsProbabilityMeasure (trkL_spatialMeasure fIn) :=
    trkL_spatialMeasure_isProbability hdata
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hk_meas : Measurable fun y : Pos => kC (x - y) :=
    trkL_kC_measurable.comp (measurable_const.sub measurable_id)
  have hg_meas : Measurable fun y : Pos => ENNReal.ofReal ‖kC (x - y)‖ :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp hk_meas)
  rw [trkL_refSpatialLaw_zero_eq hT hdata]
  have hpt : ∀ y ∈ (Metric.closedBall x R)ᶜ,
      ENNReal.ofReal ‖kC (x - y)‖ ≤ ENNReal.ofReal (1 / R ^ 2) := by
    intro y hy
    have hdist : R < ‖x - y‖ := by
      have hd : R < dist y x := by simpa [Metric.mem_closedBall] using hy
      simpa [dist_eq_norm, norm_sub_rev] using hd
    rw [trkL_kC_norm_all]
    apply ENNReal.ofReal_le_ofReal
    have hsq : R ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
    have h := one_div_le_one_div_of_le (a := R ^ 2) (b := ‖x - y‖ ^ 2)
      (by positivity) hsq
    simpa [one_div] using h
  calc ∫⁻ y in (Metric.closedBall x R)ᶜ, ENNReal.ofReal ‖kC (x - y)‖
        ∂(trkL_spatialMeasure fIn)
      ≤ ∫⁻ _y in (Metric.closedBall x R)ᶜ, ENNReal.ofReal (1 / R ^ 2)
          ∂(trkL_spatialMeasure fIn) :=
        setLIntegral_mono measurable_const hpt
    _ = ENNReal.ofReal (1 / R ^ 2) * (trkL_spatialMeasure fIn) (Metric.closedBall x R)ᶜ :=
        setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (1 / R ^ 2) * 1 := by
        gcongr
        calc (trkL_spatialMeasure fIn) (Metric.closedBall x R)ᶜ
            ≤ (trkL_spatialMeasure fIn) Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
    _ = ENNReal.ofReal (1 / R ^ 2) := mul_one _

/-- **Uniform translated Coulomb integral bound at time zero.** Integrating `|kC (a - y)|`
against the time-zero reference spatial law is bounded uniformly in the translation `a`. -/
theorem trkL_refSpatialLaw_zero_kernel_translate_le {T C₀ m κ ν : ℝ} (hT : 0 < T)
    (hC₀ : 0 < C₀) (hm : 3 < m) (hκ : 0 < κ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) (a : Pos) :
    ∫⁻ x : Pos, ENNReal.ofReal ‖kC (a - x)‖ ∂(trkL_refSpatialLaw fIn W γ 0)
      ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi) + 1) := by
  rw [trkL_refSpatialLaw_zero_eq hT hdata]
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμ
  haveI hprob : IsProbabilityMeasure μ := trkL_spatialMeasure_isProbability hdata
  set B : Set Pos := Metric.closedBall a (1 : ℝ) with hB
  have hBmeas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hball := trkL_spatial_kernel_ball_le hC₀ hm hκ hdata a zero_lt_one le_rfl
  have houtside : ∫⁻ x in Bᶜ, ENNReal.ofReal ‖kC (a - x)‖ ∂μ
      ≤ ENNReal.ofReal 1 := by
    have h := trkL_refSpatialLaw_zero_kernel_tail_le (T := T) (C₀ := C₀) (m := m)
      (κ := κ) (ν := ν) hT (fIn := fIn) (W := W) (E := E) (γ := γ) hdata a
      (R := (1 : ℝ)) le_rfl
    rw [trkL_refSpatialLaw_zero_eq hT hdata] at h
    simpa using h
  have hsplit : (∫⁻ x in B, ENNReal.ofReal ‖kC (a - x)‖ ∂μ)
      + (∫⁻ x in Bᶜ, ENNReal.ofReal ‖kC (a - x)‖ ∂μ)
      = ∫⁻ x : Pos, ENNReal.ofReal ‖kC (a - x)‖ ∂μ :=
    lintegral_add_compl (fun x : Pos => ENNReal.ofReal ‖kC (a - x)‖) hBmeas
  rw [← hsplit]
  have hApos : 0 ≤ trkL_spatialConst C₀ κ * (8 * Real.pi * 1) := by
    unfold trkL_spatialConst
    have hv : 0 < trkX2_velInt κ := trkX2_velInt_pos hκ
    positivity
  have hsum : ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi * 1))
      + ENNReal.ofReal 1 = ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi) + 1) := by
    rw [← ENNReal.ofReal_add hApos zero_le_one]
    congr 1
    ring
  calc (∫⁻ x in B, ENNReal.ofReal ‖kC (a - x)‖ ∂μ)
        + (∫⁻ x in Bᶜ, ENNReal.ofReal ‖kC (a - x)‖ ∂μ)
      ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi * 1)) + ENNReal.ofReal 1 :=
        add_le_add hball houtside
    _ = ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi) + 1) := hsum

end VPFPChaos.Tracking

module

public import VPFPChaos.Tracking.L.KernelMoments
public import VPFPChaos.Tracking.L.InitialForce
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Block L (m7): spatial-law setup for the force-tail estimate

This file collects the deterministic facts about the spatial marginal
`μ = trkL_spatialMeasure fIn` under `IsData` that the probabilistic force-tail
assembly needs:

* a singleton is `μ`-null;
* `E 0 x` is the Bochner integral `∫ y, kC (x - y) ∂μ`;
* `kC (x - ·)` is `μ`-integrable;
* the ball first-moment and exterior second-moment bounds in real-valued integral
  form.

All results keep the `IsData` hypotheses explicit.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.X2

/-- A singleton is null for the spatial marginal of a measurable density. -/
theorem trkM7_spatialMeasure_singleton {fIn : Phase → ℝ} (hmeas : Measurable fIn)
    (x : Pos) : trkL_spatialMeasure fIn {x} = 0 := by
  rw [trkL_spatialMeasure_eq_withDensity hmeas,
    withDensity_apply _ (measurableSet_singleton x)]
  have hzero : (volume : Measure Pos) {x} = 0 := measure_singleton x
  rw [Measure.restrict_singleton, hzero, zero_smul, lintegral_zero_measure]

/-- At time zero the position of the reference process is the initial position. -/
lemma trkM7_refPos_law_zero {T C₀ m κ ν : ℝ} (hT : 0 < T)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) :
    (oneLaw fIn W).map (fun p : Phase × C(ℝ≥0, Pos) => (γ p 0).1)
      = trkL_spatialMeasure fIn := by
  have hW : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hcongr : (fun p : Phase × C(ℝ≥0, Pos) => (γ p 0).1)
      =ᵐ[oneLaw fIn W] (fun p : Phase × C(ℝ≥0, Pos) => (p.1).1) := by
    filter_upwards [hdata.solves] with p hp
    simpa using hp.position 0 h0
  rw [Measure.map_congr hcongr]
  unfold oneLaw trkL_spatialMeasure
  rw [show (fun p : Phase × C(ℝ≥0, Pos) => (p.1).1)
      = Prod.fst ∘ (Prod.fst : Phase × C(ℝ≥0, Pos) → Phase) from rfl]
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod]
  simp [measure_univ]

/-- At time zero the reference field is the convolution with the spatial law. -/
theorem trkM7_E0_eq {T C₀ m κ ν : ℝ} (hT : 0 < T)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) (x : Pos) :
    E 0 x = ∫ y : Pos, kC (x - y) ∂(trkL_spatialMeasure fIn) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  rw [hdata.field_eq 0 h0 x, trkM7_refPos_law_zero hT hdata]

/-- The reference field at time zero is bounded by `C₀`. -/
theorem trkM7_E0_bound {T C₀ m κ ν : ℝ} (hT : 0 < T)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) (x : Pos) :
    ‖E 0 x‖ ≤ C₀ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  exact hdata.field_le 0 h0 x

/-- The spatial density constant is positive under `C₀ > 0`, `κ > 0`. -/
theorem trkM7_spatialConst_pos {C₀ κ : ℝ} (hC₀ : 0 < C₀) (hκ : 0 < κ) :
    0 < trkL_spatialConst C₀ κ := by
  unfold trkL_spatialConst
  have hv : 0 < trkX2_velInt κ := trkX2_velInt_pos hκ
  positivity

/-- `kC (x - ·)` is integrable with respect to the spatial marginal under `IsData`. -/
theorem trkM7_kernel_integrable {T C₀ m κ ν : ℝ} (_hT : 0 < T) (hC₀ : 0 < C₀)
    (hm : 3 < m) (hκ : 0 < κ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) (x : Pos) :
    Integrable (fun y : Pos => kC (x - y)) (trkL_spatialMeasure fIn) := by
  have hprob : IsProbabilityMeasure (trkL_spatialMeasure fIn) :=
    trkL_spatialMeasure_isProbability hdata
  have := hprob
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμ
  set B : Set Pos := Metric.closedBall x (1 : ℝ) with hB
  have hBmeas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hball := trkL_spatial_kernel_ball_le (T := T) (C₀ := C₀) (m := m)
    (κ := κ) (ν := ν) hC₀ hm hκ hdata x zero_lt_one le_rfl
  have hout := trkL_spatial_kernel_outside_sq_le (T := T) (C₀ := C₀) (m := m)
    (κ := κ) (ν := ν) hC₀ hm hκ hdata x zero_lt_one le_rfl
  have hApos : 0 < trkL_spatialConst C₀ κ := trkM7_spatialConst_pos hC₀ hκ
  -- pointwise comparison on the complement
  have hpt : ∀ y : Pos, ENNReal.ofReal ‖kC (x - y)‖ ≤
      ENNReal.ofReal 1 + ENNReal.ofReal (‖kC (x - y)‖ ^ 2) := by
    intro y
    have ht : 0 ≤ ‖kC (x - y)‖ := norm_nonneg _
    have hle : ‖kC (x - y)‖ ≤ 1 + ‖kC (x - y)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖kC (x - y)‖ - 1)]
    calc ENNReal.ofReal ‖kC (x - y)‖
        ≤ ENNReal.ofReal (1 + ‖kC (x - y)‖ ^ 2) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal 1 + ENNReal.ofReal (‖kC (x - y)‖ ^ 2) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity)]
  -- measurability of the norm function
  have hmeas_norm : AEMeasurable (fun y : Pos => ENNReal.ofReal ‖kC (x - y)‖) μ := by
    have hk : Measurable fun y : Pos => kC (x - y) :=
      trkL_kC_measurable.comp (measurable_const.sub measurable_id)
    exact (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp hk)).aemeasurable
  have hmeas_sq : AEMeasurable (fun y : Pos => ENNReal.ofReal (‖kC (x - y)‖ ^ 2)) μ := by
    have hk : Measurable fun y : Pos => kC (x - y) :=
      trkL_kC_measurable.comp (measurable_const.sub measurable_id)
    exact (ENNReal.measurable_ofReal.comp
      ((by fun_prop : Measurable fun t : ℝ => t ^ 2).comp
        (continuous_norm.measurable.comp hk))).aemeasurable
  have hcomp_bound : ∫⁻ y in Bᶜ, ENNReal.ofReal ‖kC (x - y)‖ ∂μ
      ≤ ∫⁻ y in Bᶜ, (ENNReal.ofReal 1 +
          ENNReal.ofReal (‖kC (x - y)‖ ^ 2)) ∂μ := by
    refine lintegral_mono fun y => hpt y
  have hcomp_split : ∫⁻ y in Bᶜ, (ENNReal.ofReal 1 +
      ENNReal.ofReal (‖kC (x - y)‖ ^ 2)) ∂μ
      = ∫⁻ y in Bᶜ, ENNReal.ofReal 1 ∂μ +
        ∫⁻ y in Bᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂μ := by
    rw [lintegral_add_left' aemeasurable_const]
  have hboundval : ∫⁻ y in Bᶜ, (ENNReal.ofReal 1 +
      ENNReal.ofReal (‖kC (x - y)‖ ^ 2)) ∂μ ≠ ⊤ := by
    rw [hcomp_split]
    refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (by simp) (measure_ne_top μ _)
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hout
  have hcomp_fin : ∫⁻ y in Bᶜ, ENNReal.ofReal ‖kC (x - y)‖ ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hboundval hcomp_bound
  have hfin : ∫⁻ y, ENNReal.ofReal ‖kC (x - y)‖ ∂μ < ⊤ := by
    rw [← lintegral_add_compl (fun y : Pos => ENNReal.ofReal ‖kC (x - y)‖) hBmeas]
    refine ENNReal.add_lt_top.mpr ⟨?_, lt_top_iff_ne_top.mpr hcomp_fin⟩
    refine lt_of_le_of_lt hball ENNReal.ofReal_lt_top
  have hae : AEStronglyMeasurable (fun y : Pos => kC (x - y)) μ := by
    have hk : Measurable fun y : Pos => kC (x - y) :=
      trkL_kC_measurable.comp (measurable_const.sub measurable_id)
    exact hk.aestronglyMeasurable
  refine ⟨hae, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  exact hfin

/-- **Ball first-moment bound** in real-valued integral form. -/
theorem trkM7_kernel_ball_norm_le {T C₀ m κ ν : ℝ} (hT : 0 < T) (hC₀ : 0 < C₀)
    (hm : 3 < m) (hκ : 0 < κ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) (x : Pos) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ‖∫ y in Metric.closedBall x r, kC (x - y) ∂(trkL_spatialMeasure fIn)‖
      ≤ trkL_spatialConst C₀ κ * (8 * Real.pi * r) := by
  have hprob : IsProbabilityMeasure (trkL_spatialMeasure fIn) :=
    trkL_spatialMeasure_isProbability hdata
  have := hprob
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμ
  set B : Set Pos := Metric.closedBall x r with hB
  have hint : Integrable (fun y : Pos => kC (x - y)) μ :=
    trkM7_kernel_integrable hT hC₀ hm hκ hdata x
  have hintOn : IntegrableOn (fun y : Pos => kC (x - y)) B μ := hint.integrableOn
  have h1 : ‖∫ y in B, kC (x - y) ∂μ‖ ≤ ∫ y in B, ‖kC (x - y)‖ ∂μ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ y in B, ‖kC (x - y)‖ ∂μ
      = ENNReal.toReal (∫⁻ y in B, ENNReal.ofReal ‖kC (x - y)‖ ∂μ) := by
    have hk : Measurable fun y : Pos => kC (x - y) :=
      trkL_kC_measurable.comp (measurable_const.sub measurable_id)
    exact integral_eq_lintegral_of_nonneg_ae
      (μ := μ.restrict B) (f := fun y : Pos => ‖kC (x - y)‖)
      (Filter.Eventually.of_forall fun y => norm_nonneg _)
      ((continuous_norm.measurable.comp hk).aestronglyMeasurable)
  have h3 := trkL_spatial_kernel_ball_le (T := T) (C₀ := C₀) (m := m)
    (κ := κ) (ν := ν) hC₀ hm hκ hdata x hr0 hr1
  calc ‖∫ y in B, kC (x - y) ∂μ‖
      ≤ ∫ y in B, ‖kC (x - y)‖ ∂μ := h1
    _ = ENNReal.toReal (∫⁻ y in B, ENNReal.ofReal ‖kC (x - y)‖ ∂μ) := h2
    _ ≤ ENNReal.toReal (ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi * r))) :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    _ = trkL_spatialConst C₀ κ * (8 * Real.pi * r) := by
        rw [ENNReal.toReal_ofReal]
        have hApos : 0 < trkL_spatialConst C₀ κ := trkM7_spatialConst_pos hC₀ hκ
        positivity

/-- **Exterior second-moment bound** in real-valued integral form. -/
theorem trkM7_kernel_outside_sq_le {T C₀ m κ ν : ℝ} (_hT : 0 < T) (hC₀ : 0 < C₀)
    (hm : 3 < m) (hκ : 0 < κ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) (x : Pos) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫ y in (Metric.closedBall x r)ᶜ, ‖kC (x - y)‖ ^ 2 ∂(trkL_spatialMeasure fIn)
      ≤ trkL_spatialConst C₀ κ * (8 * trkX2_posInt 4 / r) := by
  have hprob : IsProbabilityMeasure (trkL_spatialMeasure fIn) :=
    trkL_spatialMeasure_isProbability hdata
  have := hprob
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμ
  set B : Set Pos := Metric.closedBall x r with hB
  have h3 := trkL_spatial_kernel_outside_sq_le (T := T) (C₀ := C₀) (m := m)
    (κ := κ) (ν := ν) hC₀ hm hκ hdata x hr0 hr1
  have h2 : ∫ y in Bᶜ, ‖kC (x - y)‖ ^ 2 ∂μ
      = ENNReal.toReal (∫⁻ y in Bᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂μ) := by
    have hk : Measurable fun y : Pos => kC (x - y) :=
      trkL_kC_measurable.comp (measurable_const.sub measurable_id)
    exact integral_eq_lintegral_of_nonneg_ae
      (μ := μ.restrict Bᶜ) (f := fun y : Pos => ‖kC (x - y)‖ ^ 2)
      (Filter.Eventually.of_forall fun y => sq_nonneg _)
      (((by fun_prop : Measurable fun t : ℝ => t ^ 2).comp
        (continuous_norm.measurable.comp hk)).aestronglyMeasurable)
  calc ∫ y in Bᶜ, ‖kC (x - y)‖ ^ 2 ∂μ
      = ENNReal.toReal (∫⁻ y in Bᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂μ) := h2
    _ ≤ ENNReal.toReal (ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * trkX2_posInt 4 / r))) :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    _ = trkL_spatialConst C₀ κ * (8 * trkX2_posInt 4 / r) := by
        rw [ENNReal.toReal_ofReal]
        have hApos : 0 < trkL_spatialConst C₀ κ := trkM7_spatialConst_pos hC₀ hκ
        have hp : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
        positivity

/-- The reference field at time zero is measurable in the spatial variable. -/
theorem trkM7_E0_measurable {T C₀ m κ ν : ℝ} (hT : 0 < T)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) :
    Measurable (fun x : Pos => E 0 x) := by
  have hprob : IsProbabilityMeasure (trkL_spatialMeasure fIn) :=
    trkL_spatialMeasure_isProbability hdata
  have := hprob
  have hfun : (fun x : Pos => E 0 x)
      = fun x : Pos => ∫ y : Pos, kC (x - y) ∂(trkL_spatialMeasure fIn) := by
    funext x
    exact trkM7_E0_eq hT hdata x
  rw [hfun]
  have hsm : StronglyMeasurable (fun p : Pos × Pos => kC (p.1 - p.2)) := by
    have hm : Measurable (fun p : Pos × Pos => kC (p.1 - p.2)) :=
      trkL_kC_measurable.comp ((measurable_fst).sub measurable_snd)
    exact hm.stronglyMeasurable
  exact hsm.integral_prod_right'.measurable

/-- The position projection of a sample configuration. -/
def trkM7_posOf {N : ℕ} (ω : Config N × Noise N) : Fin N → Pos :=
  fun i => (ω.1 i).1

/-- Measurability of the position projection of a configuration. -/
theorem trkM7_positions_measurable {N : ℕ} : Measurable (trkM7_posOf (N := N)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h : Measurable (fun x : Config N × Noise N => (x.1 i).1) :=
    measurable_fst.comp ((measurable_pi_apply (X := fun _ : Fin N => Phase) i).comp
      measurable_fst)
  simpa [trkM7_posOf] using h

/-- Under `sampleLaw`, the position coordinates are i.i.d. with law `trkL_spatialMeasure`. -/
theorem trkM7_positions_map {N : ℕ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    [IsProbabilityMeasure (initialMeasure fIn)] [IsProbabilityMeasure W] :
    (sampleLaw N fIn W).map (trkM7_posOf (N := N))
      = Measure.pi fun _ : Fin N => trkL_spatialMeasure fIn := by
  unfold sampleLaw
  have hg : Measurable (fun c : Config N => fun i : Fin N => (c i).1) := by
    refine measurable_pi_iff.mpr fun i => ?_
    exact measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin N => Phase) i)
  rw [show trkM7_posOf (N := N)
      = (fun c : Config N => fun i : Fin N => (c i).1) ∘ Prod.fst from rfl]
  rw [← Measure.map_map hg measurable_fst, Measure.map_fst_prod]
  simp only [measure_univ, one_smul]
  rw [Measure.pi_map_pi (μ := fun _ : Fin N => initialMeasure fIn)
    (f := fun _ : Fin N => (Prod.fst : Phase → Pos)) (fun _ => measurable_fst.aemeasurable)]
  rfl

/-- Event probabilities of position events under `sampleLaw`. -/
theorem trkM7_measure_sampleLaw_positions {N : ℕ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)}
    [IsProbabilityMeasure (initialMeasure fIn)] [IsProbabilityMeasure W]
    (s : Set (Fin N → Pos)) (hs : MeasurableSet s) :
    sampleLaw N fIn W (trkM7_posOf ⁻¹' s)
      = (Measure.pi fun _ : Fin N => trkL_spatialMeasure fIn) s := by
  rw [← Measure.map_apply trkM7_positions_measurable hs, trkM7_positions_map]

end VPFPChaos.Tracking.M7

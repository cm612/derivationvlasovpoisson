module

public import VPFPChaos.Tracking.L.KernelMoments
public import VPFPChaos.Tracking.L.SpatialDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Block L: time-zero kernel translation estimates

This file proves the measure-theoretic estimates on the spatial marginal
`trkL_spatialMeasure fIn` of the initial density that control the translated
Coulomb kernel `kC (x - a)`.  The main consequences are a uniform bound on the
stored Coulomb energy `∫ |kC (x - a)|` and convergence to `0` of the `L¹`
difference `∫ |kC (x - a) - kC (x - b)|` when `a → b`.  No regularity of the
field `E` or of the reference flow is used; only the `IsData` density bound.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.X2

/-- The Coulomb kernel is odd. -/
lemma trkL_kC_neg (x : Pos) : kC (-x) = -kC x := by
  simp [kC, norm_neg, smul_neg]

/-- The norm of the Coulomb kernel is invariant under reversing its argument. -/
lemma trkL_kC_norm_sub_swap (x z : Pos) : ‖kC (x - z)‖ = ‖kC (z - x)‖ := by
  have h : z - x = -(x - z) := by abel
  rw [h, trkL_kC_neg, norm_neg]

/-- The spatial density constant `C₀ ∫ e^{-κ|v|²}` is positive. -/
lemma trkL_spatialConst_pos {C₀ κ : ℝ} (hC₀ : 0 < C₀) (hκ : 0 < κ) :
    0 < trkL_spatialConst C₀ κ := by
  unfold trkL_spatialConst
  have hv : 0 < trkX2_velInt κ := trkX2_velInt_pos hκ
  positivity

/-- The ball Coulomb integral with the argument in the integration variable. -/
lemma trkL_spatial_kernel_ball_le' {T C₀ m κ ν : ℝ} (hC₀ : 0 < C₀) (hm : 3 < m)
    (hκ : 0 < κ) {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ)
    (c : Pos) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ y in Metric.closedBall c r, ENNReal.ofReal ‖kC (y - c)‖
        ∂(trkL_spatialMeasure fIn)
      ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi * r)) := by
  refine (le_of_eq ?_).trans (trkL_spatial_kernel_ball_le hC₀ hm hκ hdata c hr0 hr1)
  apply lintegral_congr
  intro y
  rw [trkL_kC_norm_sub_swap y c]

/-- On the complement of a closed ball the translated kernel is bounded by
`r⁻²`. -/
lemma trkL_kernel_norm_le_inv_sq_of_mem_compl_closedBall {z x : Pos} {r : ℝ}
    (hx : x ∈ (Metric.closedBall z r)ᶜ) (hr : 0 < r) :
    ‖kC (x - z)‖ ≤ (r ^ 2)⁻¹ := by
  have hnot : ¬ dist x z ≤ r := by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall] at hx
    exact hx
  have hdist : r < ‖x - z‖ := by
    have h1 : r < dist x z := not_le.mp hnot
    simpa [dist_eq_norm] using h1
  rw [trkL_kC_norm_all]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le hdist.le 2)

/-- **Uniform Coulomb bound.**  For every centre `z`, the spatial law integral
of `‖kC (x - z)‖` is bounded by a constant depending only on `C₀` and `κ`. -/
lemma trkL_kernel_translate_lintegral_le {T C₀ m κ ν : ℝ} (hC₀ : 0 < C₀) (hm : 3 < m)
    (hκ : 0 < κ) {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) (z : Pos) :
    ∫⁻ x : Pos, ENNReal.ofReal ‖kC (x - z)‖ ∂(trkL_spatialMeasure fIn)
      ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi) + 1) := by
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμ
  have hμprob : IsProbabilityMeasure μ := trkL_spatialMeasure_isProbability hdata
  let B : Set Pos := Metric.closedBall z 1
  have hBmeas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hsplit := lintegral_add_compl (μ := μ)
    (f := fun x : Pos => ENNReal.ofReal ‖kC (x - z)‖) hBmeas
  rw [← hsplit]
  have hB : ∫⁻ x in B, ENNReal.ofReal ‖kC (x - z)‖ ∂μ
      ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi * 1)) := by
    simpa [B] using trkL_spatial_kernel_ball_le' hC₀ hm hκ hdata z zero_lt_one le_rfl
  have hBc : ∫⁻ x in Bᶜ, ENNReal.ofReal ‖kC (x - z)‖ ∂μ ≤ 1 := by
    have hpt : ∀ x ∈ Bᶜ, ENNReal.ofReal ‖kC (x - z)‖ ≤ 1 := by
      intro x hx
      have hle : ‖kC (x - z)‖ ≤ (1 : ℝ) := by
        simpa using trkL_kernel_norm_le_inv_sq_of_mem_compl_closedBall hx zero_lt_one
      simpa using ENNReal.ofReal_le_ofReal hle
    calc ∫⁻ x in Bᶜ, ENNReal.ofReal ‖kC (x - z)‖ ∂μ
        ≤ ∫⁻ _x in Bᶜ, (1 : ℝ≥0∞) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hBmeas.compl] with x hx
          exact hpt x hx
      _ = μ Bᶜ := by simp
      _ ≤ 1 := by
          have hle : μ Bᶜ ≤ μ Set.univ := measure_mono (subset_univ Bᶜ)
          simpa using hle
  have hApos : 0 < trkL_spatialConst C₀ κ := trkL_spatialConst_pos hC₀ hκ
  calc ∫⁻ x in B, ENNReal.ofReal ‖kC (x - z)‖ ∂μ
        + ∫⁻ x in Bᶜ, ENNReal.ofReal ‖kC (x - z)‖ ∂μ
      ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi * 1)) + 1 :=
        add_le_add hB hBc
    _ ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi) + 1) := by
        have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
        rw [h1, ← ENNReal.ofReal_add]
        · apply ENNReal.ofReal_le_ofReal
          ring_nf
          exact le_rfl
        · positivity
        · positivity

/-- A uniform bound on the `L¹` distance between two translated kernels. -/
lemma trkL_kernel_diff_lintegral_le_add {T C₀ m κ ν : ℝ} (hC₀ : 0 < C₀) (hm : 3 < m)
    (hκ : 0 < κ) {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) (a b : Pos) :
    ∫⁻ x : Pos, ENNReal.ofReal ‖kC (x - a) - kC (x - b)‖ ∂(trkL_spatialMeasure fIn)
      ≤ ENNReal.ofReal (2 * (trkL_spatialConst C₀ κ * (8 * Real.pi) + 1)) := by
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμ
  have hpt : ∀ x : Pos, ENNReal.ofReal ‖kC (x - a) - kC (x - b)‖
      ≤ ENNReal.ofReal ‖kC (x - a)‖ + ENNReal.ofReal ‖kC (x - b)‖ := by
    intro x
    have h1 : ‖kC (x - a) - kC (x - b)‖ ≤ ‖kC (x - a)‖ + ‖kC (x - b)‖ :=
      norm_sub_le _ _
    calc ENNReal.ofReal ‖kC (x - a) - kC (x - b)‖
        ≤ ENNReal.ofReal (‖kC (x - a)‖ + ‖kC (x - b)‖) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal ‖kC (x - a)‖ + ENNReal.ofReal ‖kC (x - b)‖ :=
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
  have hka : Measurable (fun x : Pos => ENNReal.ofReal ‖kC (x - a)‖) := by
    have hk : Measurable fun x : Pos => kC (x - a) :=
      trkL_kC_measurable.comp (measurable_id.sub measurable_const)
    exact ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp hk)
  calc ∫⁻ x, ENNReal.ofReal ‖kC (x - a) - kC (x - b)‖ ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal ‖kC (x - a)‖ + ENNReal.ofReal ‖kC (x - b)‖) ∂μ :=
        lintegral_mono hpt
    _ = (∫⁻ x, ENNReal.ofReal ‖kC (x - a)‖ ∂μ)
          + (∫⁻ x, ENNReal.ofReal ‖kC (x - b)‖ ∂μ) :=
        lintegral_add_left hka _
    _ ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi) + 1)
          + ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi) + 1) :=
        add_le_add (trkL_kernel_translate_lintegral_le hC₀ hm hκ hdata a)
          (trkL_kernel_translate_lintegral_le hC₀ hm hκ hdata b)
    _ = ENNReal.ofReal (2 * (trkL_spatialConst C₀ κ * (8 * Real.pi) + 1)) := by
        have hC1 : 0 < trkL_spatialConst C₀ κ * (8 * Real.pi) + 1 := by
          have := trkL_spatialConst_pos hC₀ hκ
          positivity
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring


/-- Pointwise far-field bound for the difference of two translated kernels. -/
lemma trkL_kernel_diff_norm_le_far {a b x : Pos} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ (Metric.closedBall b r)ᶜ) (hclose : dist a b < r / 2) :
    ‖kC (x - a) - kC (x - b)‖ ≤ 5 / r ^ 2 := by
  have hnot : ¬ dist x b ≤ r := by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall] at hx
    exact hx
  have hxb : r < ‖x - b‖ := by
    have h1 : r < dist x b := not_le.mp hnot
    simpa [dist_eq_norm] using h1
  have hclose' : ‖a - b‖ < r / 2 := by
    simpa [dist_eq_norm] using hclose
  have htri : ‖x - b‖ ≤ ‖x - a‖ + ‖a - b‖ := by
    have hEq : x - b = (x - a) + (a - b) := by abel
    rw [hEq]
    exact norm_add_le _ _
  have hxa : r / 2 ≤ ‖x - a‖ := by linarith
  have h1 : ‖kC (x - a)‖ ≤ 4 / r ^ 2 := by
    rw [trkL_kC_norm_all]
    have hsq : r ^ 2 / 4 ≤ ‖x - a‖ ^ 2 := by nlinarith [hxa, hr]
    have hinv : (‖x - a‖ ^ 2)⁻¹ ≤ (r ^ 2 / 4)⁻¹ :=
      inv_anti₀ (by positivity) hsq
    have heq : (r ^ 2 / 4)⁻¹ = 4 / r ^ 2 := by
      field_simp [hr.ne']
    rwa [heq] at hinv
  have h2 : ‖kC (x - b)‖ ≤ 1 / r ^ 2 := by
    rw [trkL_kC_norm_all]
    have hsq : r ^ 2 ≤ ‖x - b‖ ^ 2 := pow_le_pow_left₀ hr.le hxb.le 2
    have hinv : (‖x - b‖ ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hsq
    have heq : (r ^ 2)⁻¹ = 1 / r ^ 2 := by
      field_simp [hr.ne']
    rwa [heq] at hinv
  calc ‖kC (x - a) - kC (x - b)‖
      ≤ ‖kC (x - a)‖ + ‖kC (x - b)‖ := norm_sub_le _ _
    _ ≤ 4 / r ^ 2 + 1 / r ^ 2 := add_le_add h1 h2
    _ = 5 / r ^ 2 := by field_simp [hr.ne']; ring

/-- **Translation continuity in `L¹`.**  If `a s → b`, then the `L¹` distance
between the translated kernels `kC (· - a s)` and `kC (· - b)` under the spatial
law tends to `0`. -/
lemma trkL_kernel_diff_lintegral_tendsto_zero {T C₀ m κ ν : ℝ} (hC₀ : 0 < C₀) (hm : 3 < m)
    (hκ : 0 < κ) {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) {a : ℝ → Pos} {b : Pos}
    (ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 b)) :
    Tendsto (fun s : ℝ => ∫⁻ x : Pos,
        ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖ ∂(trkL_spatialMeasure fIn))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμ
  have hμprob : IsProbabilityMeasure μ := trkL_spatialMeasure_isProbability hdata
  refine ENNReal.tendsto_nhds_zero.mpr ?_
  intro ε hε
  obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · have hne0 : ε ≠ 0 := ne_of_gt hε
      have hposreal : 0 < ε.toReal := ENNReal.toReal_pos hne0 htop
      refine ⟨ε.toReal / 2, by linarith, ?_⟩
      calc ENNReal.ofReal (ε.toReal / 2) ≤ ENNReal.ofReal ε.toReal := by
            apply ENNReal.ofReal_le_ofReal
            linarith
        _ = ε := ENNReal.ofReal_toReal htop
  set A : ℝ := trkL_spatialConst C₀ κ with hAdef
  have hApos : 0 < A := trkL_spatialConst_pos hC₀ hκ
  set r : ℝ := min (1 / 2) (δ / (48 * Real.pi * A + 1)) with hrdef
  have hrpos : 0 < r := by
    rw [hrdef]
    refine lt_min (by norm_num) ?_
    have hden : 0 < 48 * Real.pi * A + 1 := by positivity
    positivity
  have hrle : r ≤ 1 / 2 := min_le_left _ _
  let B : Set Pos := Metric.closedBall b r
  have hBmeas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hclose : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (a s) b < r / 2 := by
    have hball := ha.eventually (Metric.ball_mem_nhds b (by linarith : 0 < r / 2))
    filter_upwards [hball] with s hs
    simpa [Metric.mem_ball] using hs
  have hmeas_s : ∀ s : ℝ, Measurable (fun x : Pos =>
      ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖) := by
    intro s
    have hk1 : Measurable fun x : Pos => kC (x - a s) :=
      trkL_kC_measurable.comp (measurable_id.sub measurable_const)
    have hk2 : Measurable fun x : Pos => kC (x - b) :=
      trkL_kC_measurable.comp (measurable_id.sub measurable_const)
    exact ENNReal.measurable_ofReal.comp
      (continuous_norm.measurable.comp (hk1.sub hk2))
  have hfar_bound : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂(μ.restrict Bᶜ),
      ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖ ≤ ENNReal.ofReal (5 / r ^ 2) := by
    filter_upwards [hclose] with s hs
    filter_upwards [ae_restrict_mem hBmeas.compl] with x hx
    have hpt := trkL_kernel_diff_norm_le_far hrpos hx hs
    exact ENNReal.ofReal_le_ofReal hpt
  have hfar_lim : ∀ᵐ x ∂(μ.restrict Bᶜ),
      Tendsto (fun s : ℝ => ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    filter_upwards [ae_restrict_mem hBmeas.compl] with x hx
    have hnot : ¬ dist x b ≤ r := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall] at hx
      exact hx
    have hxb : r < ‖x - b‖ := by
      have h1 : r < dist x b := not_le.mp hnot
      simpa [dist_eq_norm] using h1
    have hxbne : x - b ≠ 0 := by
      intro h0
      have hnorm0 : ‖x - b‖ = 0 := by rw [h0, norm_zero]
      linarith
    have hcont1 : ContinuousAt (fun y : Pos => x - y) b :=
      (continuous_const.sub continuous_id).continuousAt
    have hcont2 : ContinuousAt kC (x - b) := trkL_kC_continuousAt hxbne
    have hcomp : Tendsto (fun y : Pos => kC (x - y)) (𝓝 b) (𝓝 (kC (x - b))) :=
      hcont2.comp hcont1
    have hkdiff : Tendsto (fun s : ℝ => kC (x - a s) - kC (x - b))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hcomp.comp ha).sub_const (kC (x - b))
    have hnorm : Tendsto (fun s : ℝ => ‖kC (x - a s) - kC (x - b)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := hkdiff.norm
      simpa using h
    simpa using ENNReal.tendsto_ofReal hnorm
  have hfin_bound : ∫⁻ _x : Pos, ENNReal.ofReal (5 / r ^ 2) ∂(μ.restrict Bᶜ) ≠ ∞ := by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have hfar_tendsto : Tendsto (fun s : ℝ => ∫⁻ x : Pos,
      ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖ ∂(μ.restrict Bᶜ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (μ := μ.restrict Bᶜ) (l := 𝓝[>] (0 : ℝ))
      (F := fun s : ℝ => fun x : Pos => ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖)
      (f := fun _ : Pos => (0 : ℝ≥0∞))
      (bound := fun _ : Pos => ENNReal.ofReal (5 / r ^ 2))
      (Eventually.of_forall hmeas_s) hfar_bound hfin_bound hfar_lim
    simpa using h
  have hfar_small : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∫⁻ x : Pos, ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖ ∂(μ.restrict Bᶜ)
        ≤ ENNReal.ofReal (δ / 2) :=
    ENNReal.tendsto_nhds_zero.mp hfar_tendsto (ENNReal.ofReal (δ / 2))
      (ENNReal.ofReal_pos.mpr (by linarith))
  filter_upwards [hclose, hfar_small] with s hs hfar
  have hnear : ∫⁻ x in B, ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖ ∂μ
      ≤ ENNReal.ofReal (δ / 2) := by
    have hsub : B ⊆ Metric.closedBall (a s) (2 * r) := by
      intro x hx
      have hxb : dist x b ≤ r := by simpa [B, Metric.mem_closedBall] using hx
      have hba : dist b (a s) < r / 2 := by
        rw [dist_comm]
        exact hs
      have hxa : dist x (a s) ≤ dist x b + dist b (a s) := dist_triangle x b (a s)
      have hxa' : dist x (a s) ≤ 2 * r := by linarith
      simpa [Metric.mem_closedBall] using hxa'
    have hpt : ∀ x : Pos, ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖
        ≤ ENNReal.ofReal ‖kC (x - a s)‖ + ENNReal.ofReal ‖kC (x - b)‖ := by
      intro x
      have h1 : ‖kC (x - a s) - kC (x - b)‖ ≤
          ‖kC (x - a s)‖ + ‖kC (x - b)‖ := norm_sub_le _ _
      calc ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖
          ≤ ENNReal.ofReal (‖kC (x - a s)‖ + ‖kC (x - b)‖) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal ‖kC (x - a s)‖ + ENNReal.ofReal ‖kC (x - b)‖ :=
            ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    have hka : Measurable (fun x : Pos => ENNReal.ofReal ‖kC (x - a s)‖) := by
      have hk : Measurable fun x : Pos => kC (x - a s) :=
        trkL_kC_measurable.comp (measurable_id.sub measurable_const)
      exact ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp hk)
    have h1 : ∫⁻ x in B, ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖ ∂μ
        ≤ ∫⁻ x in B, (ENNReal.ofReal ‖kC (x - a s)‖
            + ENNReal.ofReal ‖kC (x - b)‖) ∂μ :=
      lintegral_mono hpt
    have h2 : ∫⁻ x in B, (ENNReal.ofReal ‖kC (x - a s)‖
            + ENNReal.ofReal ‖kC (x - b)‖) ∂μ
        = (∫⁻ x in B, ENNReal.ofReal ‖kC (x - a s)‖ ∂μ)
          + (∫⁻ x in B, ENNReal.ofReal ‖kC (x - b)‖ ∂μ) := by
      rw [lintegral_add_left hka]
    have h3 : ∫⁻ x in B, ENNReal.ofReal ‖kC (x - a s)‖ ∂μ
        ≤ ENNReal.ofReal (A * (8 * Real.pi * (2 * r))) := by
      calc ∫⁻ x in B, ENNReal.ofReal ‖kC (x - a s)‖ ∂μ
          ≤ ∫⁻ x in Metric.closedBall (a s) (2 * r),
              ENNReal.ofReal ‖kC (x - a s)‖ ∂μ := lintegral_mono_set hsub
        _ ≤ ENNReal.ofReal (A * (8 * Real.pi * (2 * r))) :=
            trkL_spatial_kernel_ball_le' hC₀ hm hκ hdata (a s)
              (by positivity) (by linarith)
    have h4 : ∫⁻ x in B, ENNReal.ofReal ‖kC (x - b)‖ ∂μ
        ≤ ENNReal.ofReal (A * (8 * Real.pi * r)) :=
      trkL_spatial_kernel_ball_le' hC₀ hm hκ hdata b hrpos (by linarith)
    have hsum : ∫⁻ x in B, ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖ ∂μ
        ≤ ENNReal.ofReal (A * (8 * Real.pi * (2 * r))) +
            ENNReal.ofReal (A * (8 * Real.pi * r)) := by
      calc _ ≤ _ := h1
        _ = _ := h2
        _ ≤ _ := add_le_add h3 h4
    have hrδ : A * (8 * Real.pi * (2 * r)) + A * (8 * Real.pi * r) ≤ δ / 2 := by
      have hrle2 : r ≤ δ / (48 * Real.pi * A + 1) := min_le_right _ _
      have hden : 0 < 48 * Real.pi * A + 1 := by positivity
      have hmul : r * (48 * Real.pi * A + 1) ≤ δ := by
        have := mul_le_mul_of_nonneg_right hrle2 hden.le
        field_simp [hden.ne'] at this
        linarith
      have hEq : A * (8 * Real.pi * (2 * r)) + A * (8 * Real.pi * r)
          = 24 * Real.pi * A * r := by ring
      rw [hEq]
      have hle : 24 * Real.pi * A * r ≤ δ / 2 := by
        have hnon : 0 ≤ 24 * Real.pi * A := by positivity
        have h1 : 24 * Real.pi * A * r ≤ 24 * Real.pi * A * (δ / (48 * Real.pi * A + 1)) :=
          mul_le_mul_of_nonneg_left hrle2 hnon
        have h2 : 24 * Real.pi * A * (δ / (48 * Real.pi * A + 1)) ≤ δ / 2 := by
          rw [mul_div_assoc']
          have hdenpos : 0 < 48 * Real.pi * A + 1 := by positivity
          rw [div_le_iff₀ hdenpos]
          nlinarith [hδpos, Real.pi_pos, hApos]
        linarith
      exact hle
    calc ∫⁻ x in B, ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖ ∂μ
        ≤ ENNReal.ofReal (A * (8 * Real.pi * (2 * r))) +
            ENNReal.ofReal (A * (8 * Real.pi * r)) := hsum
      _ = ENNReal.ofReal (A * (8 * Real.pi * (2 * r))
            + A * (8 * Real.pi * r)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal hrδ
  have hsplit := lintegral_add_compl (μ := μ)
    (f := fun x : Pos => ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖) hBmeas
  calc ∫⁻ x : Pos, ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖ ∂μ
      = (∫⁻ x in B, ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖ ∂μ)
        + (∫⁻ x in Bᶜ, ENNReal.ofReal ‖kC (x - a s) - kC (x - b)‖ ∂μ) := hsplit.symm
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hnear hfar
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring
    _ ≤ ε := hδle

end VPFPChaos.Tracking

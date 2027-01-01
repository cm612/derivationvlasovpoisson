module

public import VPFPChaos.Tracking.M7.TagTailUnique

/-!
# Block L (m7): the single-tag tail bound

Combines the Chebyshev tail `trkM7_sum_tail`, the unique-close-neighbour lower bound
`trkM7_unique_event_lower` and the deterministic implication
`trkM7_tagError_ge_of_unique` into a single probability lower bound for the tagged force
error at a fixed centre `x`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Topology
open VPFPChaos.Tracking.X2
open scoped NNReal ENNReal

/-- `‖kC (x - y)‖ ≤ r⁻²` outside the ball `closedBall x r \ {x}`. -/
lemma trkM7_kC_le_rpow_of_not_mem {x : Pos} {r : ℝ} (hr : 0 < r) {y : Pos}
    (hy : y ∉ Metric.closedBall x r \ {x}) :
    ‖kC (x - y)‖ ≤ r ^ (-2 : ℝ) := by
  have hdist : dist y x = ‖y - x‖ := dist_eq_norm _ _
  have hsub : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
  by_cases hyx : y = x
  · subst hyx
    have h0 : kC (y - y) = 0 := by simp [kC]
    rw [h0, norm_zero]
    exact Real.rpow_nonneg hr.le _
  · have hnotball : y ∉ Metric.closedBall x r := by
      intro hmem; exact hy ⟨hmem, hyx⟩
    have hle : r < ‖x - y‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hnotball
      have hle' : r < ‖y - x‖ := lt_of_not_ge hnotball
      rwa [norm_sub_rev] at hle'
    have hpos : 0 < ‖x - y‖ := hr.trans hle
    rw [trkM7_norm_kC_eq_rpow]
    exact Real.rpow_le_rpow_of_nonpos hr hle.le (by norm_num)

/-- `r⁻² ≤ ‖kC (x - y)‖` inside the ball `closedBall x r \ {x}`. -/
lemma trkM7_rpow_le_kC_of_mem {x : Pos} {r : ℝ} {y : Pos}
    (hy : y ∈ Metric.closedBall x r \ {x}) :
    r ^ (-2 : ℝ) ≤ ‖kC (x - y)‖ := by
  have hyx : y ≠ x := hy.2
  have hmem : y ∈ Metric.closedBall x r := hy.1
  have hle : ‖x - y‖ ≤ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hmem
    exact hmem
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
  rw [trkM7_norm_kC_eq_rpow]
  exact Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num)

/-- Integrals over `B \ {x}` equal integrals over `B` when `μ {x} = 0`. -/
lemma trkM7_setIntegral_diff_singleton {μ : Measure Pos} {x : Pos} (hμx : μ {x} = 0)
    {B : Set Pos} (hB : MeasurableSet B) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Pos → E) :
    ∫ y in B \ {x}, f y ∂μ = ∫ y in B, f y ∂μ := by
  rw [← integral_indicator hB, ← integral_indicator (hB.diff (measurableSet_singleton x))]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr hμx] with y hy
  have hyx : y ≠ x := hy
  by_cases hBy : y ∈ B <;> simp [Set.indicator, hBy, hyx]

/-- Set lintegrals over `B \ {x}` equal lintegrals over `B` when `μ {x} = 0`. -/
lemma trkM7_setLIntegral_diff_singleton {μ : Measure Pos} {x : Pos} (hμx : μ {x} = 0)
    {B : Set Pos} (hB : MeasurableSet B) (f : Pos → ℝ≥0∞) :
    ∫⁻ y in B \ {x}, f y ∂μ = ∫⁻ y in B, f y ∂μ := by
  rw [← lintegral_indicator hB, ← lintegral_indicator (hB.diff (measurableSet_singleton x))]
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr hμx] with y hy
  have hyx : y ≠ x := hy
  by_cases hBy : y ∈ B <;> simp [Set.indicator, hBy, hyx]

/-- Set lintegrals over complements of `B \ {x}` and `B` agree when `μ {x} = 0`. -/
lemma trkM7_setLIntegral_compl_diff_singleton {μ : Measure Pos} {x : Pos} (hμx : μ {x} = 0)
    {B : Set Pos} (hB : MeasurableSet B) (f : Pos → ℝ≥0∞) :
    ∫⁻ y in (B \ {x})ᶜ, f y ∂μ = ∫⁻ y in Bᶜ, f y ∂μ := by
  rw [← lintegral_indicator hB.compl,
    ← lintegral_indicator (hB.diff (measurableSet_singleton x)).compl]
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr hμx] with y hy
  have hyx : y ≠ x := hy
  by_cases hBy : y ∈ B <;> simp [Set.indicator, hBy, hyx]

/-- **Generic single-tag tail bound.** Under the abstract moment bounds for a probability
measure `μ` and a measurable set `B` with `r⁻² ≤ ‖kC (x - y)‖` on `B` and
`‖kC (x - y)‖ ≤ r⁻²` outside `B`, the tagged error at `x` exceeds `t` with probability at
least `(n+1) pmin / 2` on the unique-close-neighbour event. -/
lemma trkM7_singleTag_generic
    {n : ℕ} {μ : Measure Pos} [IsProbabilityMeasure μ]
    {B : Set Pos} (hB : MeasurableSet B)
    {x E : Pos} {r t C_E A₁ A₂ pmin pmax : ℝ}
    (hr0 : 0 < r)
    (hCE : 0 ≤ C_E) (hE : ‖E‖ ≤ C_E)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hEeq : E = ∫ y, kC (x - y) ∂μ)
    (hEint : Integrable (fun y : Pos => kC (x - y)) μ)
    (hBall : ‖∫ y in B, kC (x - y) ∂μ‖ ≤ A₁)
    (hOut : ∫⁻ y in Bᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂μ ≤ ENNReal.ofReal A₂)
    (hKBound : ∀ y : Pos, y ∉ B → ‖kC (x - y)‖ ≤ r ^ (-2 : ℝ))
    (hBpos : ∀ y : Pos, y ∈ B → r ^ (-2 : ℝ) ≤ ‖kC (x - y)‖)
    (hpmax1 : pmax ≤ 1)
    (hpmin0 : 0 ≤ pmin)
    (hpmin : pmin ≤ μ.real B) (hpmax : μ.real B ≤ pmax)
    (ht : 0 < t)
    (hnum : (3 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) * t + 2 * C_E ≤ r ^ (-2 : ℝ))
    (hgap : 0 < ((n + 2 : ℕ) : ℝ) * t / 2 / 3 - (n : ℝ) * (pmax * C_E + A₁))
    (hsmall : (n : ℝ) * pmax +
        3 * (((n : ℝ) * (2 * A₂ + 2 * C_E ^ 2)) /
          (((n + 2 : ℕ) : ℝ) * t / 2 / 3 - (n : ℝ) * (pmax * C_E + A₁)) ^ 2) ≤ 1 / 2) :
    ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * pmin / 2) ≤
      (Measure.pi fun _ : Fin (n + 1) => μ)
        {ω | (∃! j : Fin (n + 1), ω j ∈ B) ∧
          t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) • (∑ k : Fin (n + 1), kC (x - ω k)) - E‖} := by
  set N : ℝ := ((n + 2 : ℕ) : ℝ) with hNdef
  set S : ℝ := N * t / 2 with hSdef
  set p : ℝ := μ.real B with hpdef
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := by
    rw [hpdef, measureReal_def]
    have hle : μ B ≤ 1 := by
      calc μ B ≤ μ Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle
    simpa using this
  have hp_eq : μ B = ENNReal.ofReal p := by
    rw [hpdef, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ B)]
  have hNpos : 0 < N := by rw [hNdef]; positivity
  have hSpos : 0 < S := by rw [hSdef]; positivity
  have hKb : 0 ≤ r ^ (-2 : ℝ) + C_E := by positivity
  have hgbdd : ∀ y : Pos, ‖trkM7_g B x E y‖ ≤ r ^ (-2 : ℝ) + C_E :=
    trkM7_g_bound hr0 hE hKBound
  -- denominator comparison
  have hnp : (n : ℝ) * (p * C_E + A₁) ≤ (n : ℝ) * (pmax * C_E + A₁) := by
    have hpc : p * C_E ≤ pmax * C_E := mul_le_mul_of_nonneg_right hpmax hCE
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mul_le_mul_of_nonneg_left (by linarith) hn0
  have hthrpos : 0 < S / 3 - (n : ℝ) * (p * C_E + A₁) := by
    have hg := hgap
    rw [hSdef] at hg
    linarith
  -- Chebyshev tail
  have hthr_fin : 0 < S / 3 - (Fintype.card (Fin n) : ℝ) * (p * C_E + A₁) := by
    simpa using hthrpos
  have hbad_actual := trkM7_sum_tail (ι := Fin n) (μ := μ) hB
    hp0 hp_eq hCE hE hA₁ hA₂ hKb hgbdd hEeq hEint hBall hOut hSpos hthr_fin
  simp only [Fintype.card_fin] at hbad_actual
  set thr : ℝ := S / 3 - (n : ℝ) * (pmax * C_E + A₁) with hthrdef
  set qR : ℝ := 3 * (((n : ℝ) * (2 * A₂ + 2 * C_E ^ 2)) / thr ^ 2) with hqRdef
  have hthr_ge : thr ≤ S / 3 - (n : ℝ) * (p * C_E + A₁) := by
    rw [hthrdef]; linarith
  have hnum_nonneg : 0 ≤ (n : ℝ) * (2 * A₂ + 2 * C_E ^ 2) := by positivity
  have hpow : thr ^ 2 ≤ (S / 3 - (n : ℝ) * (p * C_E + A₁)) ^ 2 :=
    pow_le_pow_left₀ hgap.le hthr_ge 2
  have hq_le : 3 * (((n : ℝ) * (2 * A₂ + 2 * C_E ^ 2)) /
        (S / 3 - (n : ℝ) * (p * C_E + A₁)) ^ 2) ≤ qR := by
    rw [hqRdef]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hnum_nonneg (pow_pos hgap 2) hpow) (by norm_num)
  have hbad_max : (Measure.pi fun _ : Fin n => μ)
      {f : Fin n → Pos | S ≤ ‖∑ k : Fin n, trkM7_g B x E (f k)‖}
      ≤ ENNReal.ofReal qR :=
    hbad_actual.trans (ENNReal.ofReal_le_ofReal hq_le)
  have hqR0 : 0 ≤ qR := by
    rw [hqRdef]
    positivity
  have hsmall_p : (n : ℝ) * p + qR ≤ 1 / 2 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnp_le : (n : ℝ) * p ≤ (n : ℝ) * pmax := mul_le_mul_of_nonneg_left hpmax hn0
    have hexpr : ((n + 2 : ℕ) : ℝ) * t / 2 / 3 - (n : ℝ) * (pmax * C_E + A₁) = thr := by
      rw [hthrdef, hSdef, hNdef]
    have hsmall' : (n : ℝ) * pmax +
        3 * (((n : ℝ) * (2 * A₂ + 2 * C_E ^ 2)) / thr ^ 2) ≤ 1 / 2 := by
      simpa only [hexpr] using hsmall
    rw [hqRdef]
    linarith
  have huniq_lower := trkM7_unique_event_lower (n := n) (μ := μ) hB x E
    hp0 hp1 hp_eq hqR0 hbad_max hsmall_p
  -- compare `pmin` with `p`
  have hpm : ((n + 1 : ℕ) : ℝ) * pmin / 2 ≤ ((n + 1 : ℕ) : ℝ) * p / 2 := by
    have hn1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg (n + 1)
    have := mul_le_mul_of_nonneg_left hpmin hn1
    linarith
  refine (ENNReal.ofReal_le_ofReal hpm).trans ?_
  refine huniq_lower.trans ?_
  -- the good event implies the tagged error bound
  refine measure_mono ?_
  intro ω hω
  rcases hω with ⟨huniq, hsum⟩
  refine ⟨huniq, ?_⟩
  have hNval : N = (n : ℝ) + 2 := by rw [hNdef]; push_cast; ring
  have hnum' : (3 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) * t + 2 * C_E ≤ r ^ (-2 : ℝ) := hnum
  have hsum' : ‖∑ k : Fin (n + 1), trkM7_g B x E (ω k)‖ < ((n + 2 : ℕ) : ℝ) * t / 2 := by
    rw [← hSdef]
    exact hsum
  exact trkM7_tagError_ge_of_unique hBpos hE hnum' (le_of_lt ht) ω huniq hsum'

/-- **Single-tag tail bound under `IsData`.** The moment bounds are supplied by the
spatial density estimates of `Tile L`; the constants `A₁, A₂` are the ball first moment
and exterior second moment bounds. -/
theorem trkM7_singleTag_IsData {T C₀ m κ ν : ℝ} (hT : 0 < T) (hC₀ : 0 < C₀)
    (hm : 3 < m) (hκ : 0 < κ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ)
    (x : Pos) {n : ℕ} {r t A₁ A₂ pmin pmax : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hA₁def : A₁ = trkL_spatialConst C₀ κ * (8 * Real.pi * r))
    (hA₂def : A₂ = trkL_spatialConst C₀ κ * (8 * trkX2_posInt 4 / r))
    (hpmax1 : pmax ≤ 1) (hpmin0 : 0 ≤ pmin)
    (hpmin : pmin ≤ (trkL_spatialMeasure fIn).real
      (Metric.closedBall x r \ {x}))
    (hpmax : (trkL_spatialMeasure fIn).real
      (Metric.closedBall x r \ {x}) ≤ pmax)
    (ht : 0 < t)
    (hnum : (3 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) * t + 2 * C₀ ≤ r ^ (-2 : ℝ))
    (hgap : 0 < ((n + 2 : ℕ) : ℝ) * t / 2 / 3 - (n : ℝ) * (pmax * C₀ + A₁))
    (hsmall : (n : ℝ) * pmax +
        3 * (((n : ℝ) * (2 * A₂ + 2 * C₀ ^ 2)) /
          (((n + 2 : ℕ) : ℝ) * t / 2 / 3 - (n : ℝ) * (pmax * C₀ + A₁)) ^ 2) ≤ 1 / 2) :
    ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * pmin / 2) ≤
      (Measure.pi fun _ : Fin (n + 1) => trkL_spatialMeasure fIn)
        {ω | (∃! j : Fin (n + 1), ω j ∈ Metric.closedBall x r \ {x}) ∧
          t ≤ ‖(((n + 2 : ℕ) : ℝ)⁻¹) •
              (∑ k : Fin (n + 1), kC (x - ω k)) - E 0 x‖} := by
  have hprob : IsProbabilityMeasure (trkL_spatialMeasure fIn) :=
    trkL_spatialMeasure_isProbability hdata
  have := hprob
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμdef
  set B : Set Pos := Metric.closedBall x r \ {x} with hBdef
  have hBmeas : MeasurableSet B :=
    Metric.isClosed_closedBall.measurableSet.diff (measurableSet_singleton x)
  have hμx : μ {x} = 0 := trkM7_spatialMeasure_singleton hdata.measurable x
  have hApos : 0 < trkL_spatialConst C₀ κ := trkM7_spatialConst_pos hC₀ hκ
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁def]; positivity
  have hA₂0 : 0 ≤ A₂ := by
    rw [hA₂def]
    have hp := trkX2_posInt_nonneg 4
    positivity
  have hEeq : E 0 x = ∫ y : Pos, kC (x - y) ∂μ := trkM7_E0_eq hT hdata x
  have hEint : Integrable (fun y : Pos => kC (x - y)) μ :=
    trkM7_kernel_integrable hT hC₀ hm hκ hdata x
  have hE : ‖E 0 x‖ ≤ C₀ := trkM7_E0_bound hT hdata x
  have hCE : 0 ≤ C₀ := (norm_nonneg (E 0 x)).trans hE
  have hBall : ‖∫ y in B, kC (x - y) ∂μ‖ ≤ A₁ := by
    rw [hA₁def]
    have h1 : ∫ y in B, kC (x - y) ∂μ
        = ∫ y in Metric.closedBall x r, kC (x - y) ∂μ := by
      rw [hBdef]
      exact trkM7_setIntegral_diff_singleton hμx
        Metric.isClosed_closedBall.measurableSet (fun y : Pos => kC (x - y))
    rw [h1]
    exact trkM7_kernel_ball_norm_le hT hC₀ hm hκ hdata x hr0 hr1
  have hOut : ∫⁻ y in Bᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂μ
      ≤ ENNReal.ofReal A₂ := by
    rw [hA₂def, hBdef]
    have h1 : ∫⁻ y in (Metric.closedBall x r \ {x})ᶜ,
          ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂μ
        = ∫⁻ y in (Metric.closedBall x r)ᶜ,
            ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂μ :=
      trkM7_setLIntegral_compl_diff_singleton hμx
        Metric.isClosed_closedBall.measurableSet
        (fun y : Pos => ENNReal.ofReal (‖kC (x - y)‖ ^ 2))
    rw [h1]
    exact trkL_spatial_kernel_outside_sq_le (T := T) (C₀ := C₀) (m := m)
      (κ := κ) (ν := ν) hC₀ hm hκ hdata x hr0 hr1
  have hKBound : ∀ y : Pos, y ∉ B → ‖kC (x - y)‖ ≤ r ^ (-2 : ℝ) := by
    intro y hy
    rw [hBdef] at hy
    exact trkM7_kC_le_rpow_of_not_mem hr0 hy
  have hBpos : ∀ y : Pos, y ∈ B → r ^ (-2 : ℝ) ≤ ‖kC (x - y)‖ := by
    intro y hy
    rw [hBdef] at hy
    exact trkM7_rpow_le_kC_of_mem hy
  exact trkM7_singleTag_generic (μ := μ) (B := B) hBmeas hr0 hCE hE hA₁0 hA₂0
    hEeq hEint hBall hOut hKBound hBpos hpmax1 hpmin0 hpmin hpmax ht hnum hgap hsmall

end VPFPChaos.Tracking.M7

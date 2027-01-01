module
public import VPFPChaos.Tracking.L.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Block L: weak convergence and moment/tightness for bounded and truncated kernels

This file gives the self-contained analytic package for kernels on `Pos = ℝ³` under weak
convergence of probability measures:

* bounded continuous kernels (`min 1 |x|²`, `1 - cos ⟨v,x⟩`) converge from weak
  convergence alone;
* an unbounded kernel `K` with `|K x| ≤ C (1 + w x)` converges if weak convergence holds
  and the family is uniformly integrable for the gauge `w` (uniform weighted tail control);
* sharpness: a escaping spike converges weakly to `δ₀` while `∫ ‖x‖²` diverges, even though
  measures are probability measures and the weak limit exists.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- Weak convergence of a sequence of measures tested against bounded continuous functions. -/
def trkL_WeakConverges (μs : ℕ → Measure Pos) (μ : Measure Pos) : Prop :=
  ∀ g : Pos → ℝ, Continuous g → (∃ B : ℝ, ∀ x : Pos, |g x| ≤ B) →
    Tendsto (fun n : ℕ => ∫ x, g x ∂μs n) atTop (𝓝 (∫ x, g x ∂μ))

/-- Any bounded continuous kernel converges under weak convergence. -/
theorem trkL_bounded_continuous_tendsto_of_weak {μs : ℕ → Measure Pos} {μ : Measure Pos}
    (hweak : trkL_WeakConverges μs μ) {K : Pos → ℝ} (hK : Continuous K)
    (hKb : ∃ B : ℝ, ∀ x : Pos, |K x| ≤ B) :
    Tendsto (fun n : ℕ => ∫ x, K x ∂μs n) atTop (𝓝 (∫ x, K x ∂μ)) :=
  hweak K hK hKb

/-- The truncated quadratic kernel `min 1 |x|²`. -/
noncomputable def trkL_minSq (x : Pos) : ℝ := min 1 (‖x‖ ^ 2)

lemma trkL_minSq_continuous : Continuous trkL_minSq := by
  unfold trkL_minSq
  fun_prop

lemma trkL_minSq_bound (x : Pos) : |trkL_minSq x| ≤ 1 := by
  unfold trkL_minSq
  rw [abs_le]
  constructor
  · have h : 0 ≤ min (1 : ℝ) (‖x‖ ^ 2) := le_min zero_le_one (sq_nonneg _)
    linarith
  · exact min_le_left _ _

/-- Convergence of `∫ min 1 |x|²` from weak convergence alone. -/
theorem trkL_minSq_tendsto_of_weak {μs : ℕ → Measure Pos} {μ : Measure Pos}
    (hweak : trkL_WeakConverges μs μ) :
    Tendsto (fun n : ℕ => ∫ x, trkL_minSq x ∂μs n) atTop
      (𝓝 (∫ x, trkL_minSq x ∂μ)) :=
  trkL_bounded_continuous_tendsto_of_weak hweak trkL_minSq_continuous
    ⟨1, fun x => trkL_minSq_bound x⟩

/-- The cosine kernel `1 - cos ⟨v, x⟩`. -/
noncomputable def trkL_oneMinusCos (v x : Pos) : ℝ := 1 - Real.cos (inner ℝ v x)

lemma trkL_oneMinusCos_continuous (v : Pos) : Continuous (trkL_oneMinusCos v) := by
  unfold trkL_oneMinusCos
  fun_prop

lemma trkL_oneMinusCos_bound (v x : Pos) : |trkL_oneMinusCos v x| ≤ 2 := by
  unfold trkL_oneMinusCos
  have h1 := Real.cos_le_one (inner ℝ v x)
  have h2 := Real.neg_one_le_cos (inner ℝ v x)
  rw [abs_le]
  constructor <;> linarith

/-- Convergence of `∫ (1 - cos ⟨v,x⟩)` from weak convergence alone. -/
theorem trkL_oneMinusCos_tendsto_of_weak {μs : ℕ → Measure Pos} {μ : Measure Pos}
    (hweak : trkL_WeakConverges μs μ) (v : Pos) :
    Tendsto (fun n : ℕ => ∫ x, trkL_oneMinusCos v x ∂μs n) atTop
      (𝓝 (∫ x, trkL_oneMinusCos v x ∂μ)) :=
  trkL_bounded_continuous_tendsto_of_weak hweak (trkL_oneMinusCos_continuous v)
    ⟨2, fun x => trkL_oneMinusCos_bound v x⟩

/-- Continuous cutoff equal to `1` for `w x ≤ R` and `0` for `w x ≥ 2R`. -/
noncomputable def trkL_weightCutoff (w : Pos → ℝ) (R : ℝ) (x : Pos) : ℝ :=
  max 0 (min 1 (2 - w x / R))

lemma trkL_weightCutoff_bounds (w : Pos → ℝ) (R : ℝ) (x : Pos) :
    0 ≤ trkL_weightCutoff w R x ∧ trkL_weightCutoff w R x ≤ 1 := by
  unfold trkL_weightCutoff
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma trkL_weightCutoff_eq_one {w : Pos → ℝ} {R : ℝ} (hR : 0 < R) {x : Pos}
    (hx : w x ≤ R) : trkL_weightCutoff w R x = 1 := by
  unfold trkL_weightCutoff
  have h : 1 ≤ 2 - w x / R := by
    rw [le_sub_iff_add_le]
    have hdiv : w x / R ≤ 1 := by rw [div_le_one hR]; exact hx
    linarith
  rw [min_eq_left h, max_eq_right zero_le_one]

lemma trkL_weightCutoff_eq_zero {w : Pos → ℝ} {R : ℝ} (hR : 0 < R) {x : Pos}
    (hx : 2 * R ≤ w x) : trkL_weightCutoff w R x = 0 := by
  unfold trkL_weightCutoff
  have h : 2 - w x / R ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hR]
    linarith
  rw [min_eq_right (by linarith), max_eq_left h]

/-- **Moment/tightness criterion for unbounded kernels.** If `K` grows at most linearly
in a nonnegative continuous gauge `w`, weak convergence holds, and the weighted tails of
`w` are uniformly integrable, then `∫ K dμ_n → ∫ K dμ`. -/
theorem trkL_unbounded_kernel_tendsto_of_weak
    {w K : Pos → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hwcont : Continuous w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hKcont : Continuous K) (hKbound : ∀ x, |K x| ≤ C * (1 + w x))
    {μs : ℕ → Measure Pos} {μ : Measure Pos}
    (hprob_s : ∀ n, IsProbabilityMeasure (μs n)) (hprob0 : IsProbabilityMeasure μ)
    (hwint_s : ∀ n, Integrable w (μs n)) (hwint0 : Integrable w μ)
    (hweak : trkL_WeakConverges μs μ)
    (hUI : ∀ ε > 0, ∃ R : ℝ, 1 ≤ R ∧
      (∀ᶠ n in atTop,
        ∫⁻ x in {x : Pos | R < w x}, ENNReal.ofReal (w x) ∂μs n < ENNReal.ofReal ε) ∧
      ∫⁻ x in {x : Pos | R < w x}, ENNReal.ofReal (w x) ∂μ < ENNReal.ofReal ε) :
    Tendsto (fun n : ℕ => ∫ x, K x ∂μs n) atTop (𝓝 (∫ x, K x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (24 * (C + 1))
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  obtain ⟨R, hR1, hUIs, hUI0⟩ := hUI δ hδpos
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let χ : Pos → ℝ := trkL_weightCutoff w R
  let K_R : Pos → ℝ := fun x => K x * χ x
  have hχcont : Continuous χ := by
    unfold χ trkL_weightCutoff
    fun_prop
  have hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => trkL_weightCutoff_bounds w R x
  have hKRcont : Continuous K_R := hKcont.mul hχcont
  have hKRb_bound : ∀ x : Pos, |K_R x| ≤ C * (1 + 2 * R) := by
    intro x
    have hχ0 : 0 ≤ χ x := (hχb x).1
    have hχ1 : χ x ≤ 1 := (hχb x).2
    by_cases hzero : χ x = 0
    · have hK0 : K_R x = 0 := by simp [K_R, hzero]
      rw [hK0, abs_zero]
      exact mul_nonneg hC (by linarith)
    · have hw2R : w x < 2 * R := by
        by_contra hge
        exact hzero (trkL_weightCutoff_eq_zero hRpos (le_of_not_gt hge))
      have h1 : 1 + w x ≤ 1 + 2 * R := by linarith
      have hnonneg : 0 ≤ C * (1 + w x) := mul_nonneg hC (by linarith [hw_nonneg x])
      calc |K_R x| = |K x| * χ x := by
            simp [K_R, abs_mul, abs_of_nonneg hχ0]
        _ ≤ |K x| * 1 := mul_le_mul_of_nonneg_left hχ1 (abs_nonneg _)
        _ = |K x| := mul_one _
        _ ≤ C * (1 + w x) := hKbound x
        _ ≤ C * (1 + 2 * R) := mul_le_mul_of_nonneg_left h1 hC
  have hKRb : ∃ B : ℝ, ∀ x : Pos, |K_R x| ≤ B :=
    ⟨C * (1 + 2 * R), hKRb_bound⟩
  have hweakR := hweak K_R hKRcont hKRb
  have htail_real_of : ∀ (μ' : Measure Pos) (hprob : IsProbabilityMeasure μ')
      (hwint : Integrable w μ'),
      ∫⁻ x in {x : Pos | R < w x}, ENNReal.ofReal (w x) ∂μ' < ENNReal.ofReal δ →
      ∫ x in {x : Pos | R < w x}, w x ∂μ' < δ := by
    intro μ' hprob hwint hUI'
    letI := hprob
    have hconv : ∫ x in {x : Pos | R < w x}, w x ∂μ'
        = (∫⁻ x in {x : Pos | R < w x}, ENNReal.ofReal (w x) ∂μ').toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun x => hw_nonneg x)
        hwcont.measurable.aestronglyMeasurable
    rw [hconv]
    have hto := (ENNReal.toReal_lt_toReal (ne_top_of_lt hUI')
      (by simp : ENNReal.ofReal δ ≠ ⊤)).mpr hUI'
    simpa [ENNReal.toReal_ofReal hδpos.le] using hto
  have htail0 : ∫ x in {x : Pos | R < w x}, w x ∂μ < δ :=
    htail_real_of μ hprob0 hwint0 hUI0
  have htails : ∀ᶠ n in atTop,
      ∫ x in {x : Pos | R < w x}, w x ∂μs n < δ := by
    filter_upwards [hUIs] with n hn
    exact htail_real_of (μs n) (hprob_s n) (hwint_s n) hn
  have hclose : ∀ᶠ n in atTop,
      ‖∫ x, K x ∂μs n - ∫ x, K_R x ∂μs n‖ ≤ 2 * C * δ ∧
      ‖∫ x, K x ∂μ - ∫ x, K_R x ∂μ‖ ≤ 2 * C * δ := by
    filter_upwards [htails] with n hn
    have hrem := fun (μ' : Measure Pos) (hprob : IsProbabilityMeasure μ')
        (hwint : Integrable w μ') (htail : ∫ x in {x : Pos | R < w x}, w x ∂μ' < δ) =>
      show ‖∫ x, K x ∂μ' - ∫ x, K_R x ∂μ'‖ ≤ 2 * C * δ from by
        letI := hprob
        have h1w : Integrable (fun x : Pos => (1 : ℝ) + w x) μ' :=
          (integrable_const (1 : ℝ)).add hwint
        have hKint : Integrable K μ' :=
          (h1w.const_mul C).mono' hKcont.measurable.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by
              simpa [Real.norm_eq_abs] using hKbound x)
        have hKRint : Integrable K_R μ' :=
          Integrable.of_bound hKRcont.measurable.aestronglyMeasurable (C * (1 + 2 * R))
            (Filter.Eventually.of_forall fun x => by
              simpa [Real.norm_eq_abs] using hKRb_bound x)
        rw [← integral_sub hKint hKRint]
        have hnorm := norm_integral_le_integral_norm (fun x => K x - K_R x) (μ := μ')
        have hTmeas : MeasurableSet {x : Pos | R < w x} :=
          measurableSet_lt measurable_const hwcont.measurable
        have hmajor_int : Integrable ({x : Pos | R < w x}.indicator
            (fun x => 2 * C * w x)) μ' := by
          refine Integrable.indicator ?_ hTmeas
          exact hwint.const_mul (2 * C)
        have hpt : ∀ x : Pos, ‖K x - K_R x‖ ≤
            ({x : Pos | R < w x}.indicator (fun x => 2 * C * w x)) x := by
          intro x
          by_cases hx : R < w x
          · rw [Set.indicator_of_mem hx]
            have hdiff : K x - K_R x = K x * (1 - χ x) := by
              simp [K_R]; ring
            rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχb x).2)]
            have hle1 : 1 - χ x ≤ 1 := by linarith [(hχb x).1]
            have hnonneg : 0 ≤ 1 - χ x := by linarith [(hχb x).2]
            have h1 : |K x| * (1 - χ x) ≤ |K x| := by
              calc |K x| * (1 - χ x) ≤ |K x| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
                _ = |K x| := mul_one _
            have hwge : (1 : ℝ) ≤ w x := by linarith
            calc |K x| * (1 - χ x) ≤ |K x| := h1
              _ ≤ C * (1 + w x) := hKbound x
              _ ≤ C * (2 * w x) := by
                    refine mul_le_mul_of_nonneg_left ?_ hC
                    linarith
              _ = 2 * C * w x := by ring
          · rw [Set.indicator_of_notMem hx]
            have hle : w x ≤ R := le_of_not_gt hx
            have hchi1 : χ x = 1 := trkL_weightCutoff_eq_one hRpos hle
            have hKdiff : K x - K_R x = 0 := by simp [K_R, hchi1]
            rw [hKdiff, norm_zero]
        have hnorm_int : Integrable (fun x => ‖K x - K_R x‖) μ' :=
          (hKint.sub hKRint).norm
        have hmono_int : ∫ x, ‖K x - K_R x‖ ∂μ'
            ≤ ∫ x, ({x : Pos | R < w x}.indicator (fun x => 2 * C * w x)) x ∂μ' :=
          integral_mono hnorm_int hmajor_int hpt
        have hInd : ∫ x, ({x : Pos | R < w x}.indicator (fun x => 2 * C * w x)) x ∂μ'
            = 2 * C * ∫ x in {x : Pos | R < w x}, w x ∂μ' := by
          rw [integral_indicator hTmeas, integral_const_mul]
        have h2Cnn : 0 ≤ 2 * C := by positivity
        calc ‖∫ x, (K x - K_R x) ∂μ'‖
            ≤ ∫ x, ‖K x - K_R x‖ ∂μ' := hnorm
          _ ≤ ∫ x, ({x : Pos | R < w x}.indicator (fun x => 2 * C * w x)) x ∂μ' :=
              hmono_int
          _ = 2 * C * ∫ x in {x : Pos | R < w x}, w x ∂μ' := hInd
          _ ≤ 2 * C * δ := mul_le_mul_of_nonneg_left htail.le h2Cnn
    exact ⟨hrem (μs n) (hprob_s n) (hwint_s n) hn, hrem μ hprob0 hwint0 htail0⟩
  have htr : ∀ᶠ n in atTop,
      dist (∫ x, K_R x ∂μs n) (∫ x, K_R x ∂μ) < ε / 2 := by
    have := Metric.tendsto_nhds.mp hweakR (ε / 2) (by linarith)
    exact this
  filter_upwards [hclose, htr] with n hn htrn
  rw [dist_eq_norm]
  have htr' : ‖∫ x, K_R x ∂μs n - ∫ x, K_R x ∂μ‖ < ε / 2 := by
    simpa [dist_eq_norm] using htrn
  have hstep : ‖∫ x, K x ∂μs n - ∫ x, K x ∂μ‖
      ≤ ‖∫ x, K x ∂μs n - ∫ x, K_R x ∂μs n‖
        + ‖∫ x, K_R x ∂μs n - ∫ x, K_R x ∂μ‖
        + ‖∫ x, K_R x ∂μ - ∫ x, K x ∂μ‖ := by
    have hEq : ∫ x, K x ∂μs n - ∫ x, K x ∂μ
        = (∫ x, K x ∂μs n - ∫ x, K_R x ∂μs n)
          + (∫ x, K_R x ∂μs n - ∫ x, K_R x ∂μ)
          + (∫ x, K_R x ∂μ - ∫ x, K x ∂μ) := by abel
    rw [hEq]
    calc ‖(∫ x, K x ∂μs n - ∫ x, K_R x ∂μs n)
          + (∫ x, K_R x ∂μs n - ∫ x, K_R x ∂μ)
          + (∫ x, K_R x ∂μ - ∫ x, K x ∂μ)‖
        ≤ ‖(∫ x, K x ∂μs n - ∫ x, K_R x ∂μs n)
          + (∫ x, K_R x ∂μs n - ∫ x, K_R x ∂μ)‖
          + ‖∫ x, K_R x ∂μ - ∫ x, K x ∂μ‖ := norm_add_le _ _
      _ ≤ (‖∫ x, K x ∂μs n - ∫ x, K_R x ∂μs n‖
          + ‖∫ x, K_R x ∂μs n - ∫ x, K_R x ∂μ‖)
          + ‖∫ x, K_R x ∂μ - ∫ x, K x ∂μ‖ :=
          add_le_add (norm_add_le _ _) (le_refl _)
  have hthird : ‖∫ x, K_R x ∂μ - ∫ x, K x ∂μ‖
      = ‖∫ x, K x ∂μ - ∫ x, K_R x ∂μ‖ := norm_sub_rev _ _
  have h4C : 4 * C * δ < ε / 2 := by
    dsimp [δ]
    have hC1 : 0 < C + 1 := by linarith
    rw [show 4 * C * (ε / (24 * (C + 1))) = (C / (C + 1)) * (ε / 6) by
      field_simp [hC1.ne']
      ring]
    have hratio : C / (C + 1) < 1 := by
      rw [div_lt_one hC1]; linarith
    have hratio0 : 0 ≤ C / (C + 1) := by positivity
    nlinarith
  have hfinal : ‖∫ x, K x ∂μs n - ∫ x, K x ∂μ‖ < ε := by
    have h1 := hn.1
    have h2 := hn.2
    rw [hthird] at hstep
    nlinarith [hstep, h1, h2, htr', h4C]
  exact hfinal

/-- First standard basis vector of `Pos = ℝ³`. -/
noncomputable def trkL_escape_e1 : Pos := EuclideanSpace.single 0 (1 : ℝ)

lemma trkL_escape_e1_norm : ‖trkL_escape_e1‖ = 1 :=
  EuclideanSpace.orthonormal_single.1 0

/-- Escaping spike weight `1/(n+1)`. -/
noncomputable def trkL_escape_weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Escaping spike point `(n+1) e₁`. -/
noncomputable def trkL_escape_point (n : ℕ) : Pos := ((n : ℝ) + 1) • trkL_escape_e1

/-- The probability measure `(1 - 1/(n+1)) δ₀ + (1/(n+1)) δ_{(n+1)e₁}`. -/
noncomputable def trkL_escape_measure (n : ℕ) : Measure Pos :=
  ENNReal.ofReal (1 - trkL_escape_weight n) • Measure.dirac (0 : Pos) +
    ENNReal.ofReal (trkL_escape_weight n) • Measure.dirac (trkL_escape_point n)

lemma trkL_escape_weight_pos (n : ℕ) : 0 < trkL_escape_weight n := by
  unfold trkL_escape_weight; positivity

lemma trkL_escape_weight_le_one (n : ℕ) : trkL_escape_weight n ≤ 1 := by
  unfold trkL_escape_weight
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma trkL_escape_measure_isProbability (n : ℕ) :
    IsProbabilityMeasure (trkL_escape_measure n) := by
  constructor
  unfold trkL_escape_measure
  have h0 : 0 ≤ 1 - trkL_escape_weight n := by linarith [trkL_escape_weight_le_one n]
  have h1 : 0 ≤ trkL_escape_weight n := (trkL_escape_weight_pos n).le
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 h1]
  norm_num

lemma trkL_escape_point_norm (n : ℕ) : ‖trkL_escape_point n‖ = (n : ℝ) + 1 := by
  unfold trkL_escape_point
  rw [norm_smul, trkL_escape_e1_norm, mul_one, Real.norm_eq_abs]
  have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [abs_of_nonneg hnn]

lemma trkL_escape_integral {G : Pos → ℝ} (n : ℕ) :
    ∫ x, G x ∂(trkL_escape_measure n)
      = (1 - trkL_escape_weight n) * G 0
        + trkL_escape_weight n * G (trkL_escape_point n) := by
  have hint0 : Integrable G (ENNReal.ofReal (1 - trkL_escape_weight n) • Measure.dirac (0 : Pos)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint1 : Integrable G
      (ENNReal.ofReal (trkL_escape_weight n) • Measure.dirac (trkL_escape_point n)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold trkL_escape_measure
  rw [integral_add_measure hint0 hint1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have h0 : 0 ≤ 1 - trkL_escape_weight n := by linarith [trkL_escape_weight_le_one n]
  have h1 : 0 ≤ trkL_escape_weight n := (trkL_escape_weight_pos n).le
  rw [ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h1, smul_eq_mul, smul_eq_mul]

/-- The escaping spike measures converge weakly to `δ₀` against every bounded
continuous (in fact every bounded) test function. -/
lemma trkL_escape_weak : trkL_WeakConverges trkL_escape_measure (Measure.dirac (0 : Pos)) := by
  intro G hG hGb
  obtain ⟨B, hB⟩ := hGb
  have hBnonneg : 0 ≤ B := (abs_nonneg (G 0)).trans (hB 0)
  have hw : Tendsto trkL_escape_weight atTop (𝓝 (0 : ℝ)) := by
    unfold trkL_escape_weight
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hw1 : Tendsto (fun n => 1 - trkL_escape_weight n) atTop (𝓝 (1 - 0 : ℝ)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hw
  -- the spike contribution tends to zero because the weight does, uniformly in the point
  have hspike : Tendsto (fun n : ℕ => trkL_escape_weight n * G (trkL_escape_point n))
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hbound : Tendsto (fun n : ℕ => trkL_escape_weight n * B) atTop (𝓝 0) := by
      simpa using hw.mul_const B
    refine squeeze_zero' ?_ ?_ hbound
    · exact Filter.Eventually.of_forall fun n => norm_nonneg _
    · filter_upwards with n
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (trkL_escape_weight_pos n).le]
      exact mul_le_mul_of_nonneg_left (hB _) (trkL_escape_weight_pos n).le
  have hsum : Tendsto (fun n : ℕ => ∫ x, G x ∂(trkL_escape_measure n)) atTop
      (𝓝 ((1 - 0 : ℝ) * G 0 + 0)) := by
    have h1 := hw1.mul (tendsto_const_nhds (x := G 0) : Tendsto (fun _ : ℕ => G 0) atTop (𝓝 (G 0)))
    have h2 := h1.add hspike
    refine h2.congr' ?_
    filter_upwards with n
    rw [trkL_escape_integral]
  simpa [integral_dirac] using hsum

/-- **Sharpness of the moment/tightness hypothesis.** The escaping spike measures converge
weakly to `δ₀`, but `∫ ‖x‖²` tends to infinity while its value at `δ₀` is zero. -/
theorem trkL_escape_sq_sharpness :
    trkL_WeakConverges trkL_escape_measure (Measure.dirac (0 : Pos)) ∧
    (∀ n : ℕ, IsProbabilityMeasure (trkL_escape_measure n)) ∧
    ¬ Tendsto (fun n : ℕ => ∫ x, ‖x‖ ^ 2 ∂(trkL_escape_measure n)) atTop
        (𝓝 (∫ x, ‖x‖ ^ 2 ∂(Measure.dirac (0 : Pos)))) := by
  refine ⟨trkL_escape_weak, trkL_escape_measure_isProbability, ?_⟩
  have h0 : ∫ x, ‖x‖ ^ 2 ∂(Measure.dirac (0 : Pos)) = 0 := by
    simp [integral_dirac]
  rw [h0]
  intro hconv
  have hval : ∀ n : ℕ, ∫ x, ‖x‖ ^ 2 ∂(trkL_escape_measure n) = (n : ℝ) + 1 := by
    intro n
    rw [trkL_escape_integral (G := fun x : Pos => ‖x‖ ^ 2) n]
    have hzero : ‖(0 : Pos)‖ ^ 2 = 0 := by simp
    rw [hzero, mul_zero, zero_add]
    have hsq : ‖trkL_escape_point n‖ ^ 2 = ((n : ℝ) + 1) ^ 2 := by
      rw [trkL_escape_point_norm]
    rw [hsq]
    unfold trkL_escape_weight
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  have hbad : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop (𝓝 (0 : ℝ)) := by
    refine hconv.congr' ?_
    filter_upwards with n
    exact hval n
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hbad) 1 one_pos)
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hN'
  have hpos : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  rw [abs_of_nonneg hpos] at hN'
  linarith

end VPFPChaos.Tracking

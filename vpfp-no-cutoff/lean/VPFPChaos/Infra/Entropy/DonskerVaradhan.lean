module

public import VPFPChaos.Infra.Entropy.Gibbs
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Donsker-Varadhan bound (the converse of the Gibbs inequality)

If `C ≥ 0` and `∫ f dμ ≤ C + log ∫ exp f dν` for every bounded continuous `f` on a metric Borel
space, then `KL(μ | ν) ≤ C` (`klDiv_le_of_bcf`).

Route: (1) the inequality extends to bounded measurable `V` by approximation in `L¹(μ + ν)` by
bounded continuous functions, truncated to the range of `V` (`integral_le_of_measurable`);
(2) absolute continuity from `V = n · 1_A`; (3) the truncated log-likelihood ratio
`V_n = min n (log (max (dμ/dν) (exp (-n))))`, then Fatou and dominated convergence.
-/

@[expose] public section

namespace VPFPChaos

open MeasureTheory InformationTheory Real Filter Topology
open scoped ENNReal

/-- `exp` is Lipschitz with constant `exp M` on `(-∞, M]`, in the ordered form. -/
theorem exp_sub_exp_le_of_le {a b M : ℝ} (hab : a ≤ b) (hbM : b ≤ M) :
    Real.exp b - Real.exp a ≤ Real.exp M * (b - a) := by
  have h1 : 1 + (a - b) ≤ Real.exp (a - b) := by linarith [Real.add_one_le_exp (a - b)]
  have h2 : Real.exp a = Real.exp b * Real.exp (a - b) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
    rw [h2]
    nlinarith [Real.exp_pos b]
  have h4 : Real.exp b ≤ Real.exp M := Real.exp_le_exp.mpr hbM
  nlinarith [Real.exp_pos b]

/-- Lipschitz bound for `exp` on a symmetric interval. -/
theorem abs_exp_sub_exp_le {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  rcases le_total a b with h | h
  · have hh := exp_sub_exp_le_of_le h hb'.2
    have e1 : |Real.exp a - Real.exp b| = Real.exp b - Real.exp a := by
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [Real.exp_le_exp.mpr h])
    have e2 : |a - b| = b - a := by
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [e1, e2]; linarith
  · have hh := exp_sub_exp_le_of_le h ha'.2
    have e1 : |Real.exp a - Real.exp b| = Real.exp a - Real.exp b :=
      abs_of_nonneg (by linarith [Real.exp_le_exp.mpr h])
    have e2 : |a - b| = a - b := abs_of_nonneg (by linarith)
    rw [e1, e2]; linarith

/-- Truncation to `[-M, M]` is a projection, hence does not increase the distance to points of
`[-M, M]`. -/
theorem abs_clamp_sub_le {g v M : ℝ} (hv : |v| ≤ M) :
    |max (-M) (min M g) - v| ≤ |g - v| := by
  have hv' := abs_le.mp hv
  have h1 := le_abs_self (g - v)
  have h2 := neg_abs_le (g - v)
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;>
    linarith [abs_nonneg (g - v)]

/-- A measurable function bounded in absolute value is integrable for a finite measure. -/
theorem integrable_of_measurable_bound' {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {V : E → ℝ} (hV : Measurable V) {C : ℝ} (hC : ∀ x, |V x| ≤ C) :
    Integrable V μ :=
  Integrable.of_bound hV.aestronglyMeasurable C (ae_of_all _ fun x => by
    simpa [Real.norm_eq_abs] using hC x)

/-- A bounded continuous real function is integrable for a finite measure. -/
theorem bcf_integrable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] (g : BoundedContinuousFunction E ℝ) :
    Integrable g μ :=
  Integrable.of_bound g.continuous.measurable.aestronglyMeasurable ‖g‖
    (ae_of_all _ fun x => g.norm_coe_le_norm x)

/-- Approximation: a bounded measurable `V` with `|V| ≤ M` is approximated, in
`∫ ‖V - g‖ d(μ + ν)`, by bounded continuous functions `g` with `|g| ≤ M`. -/
theorem exists_bcf_approx {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {V : E → ℝ} (hV : Measurable V)
    {M : ℝ} (hM0 : 0 ≤ M) (hVM : ∀ x, |V x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : BoundedContinuousFunction E ℝ, (∫ x, ‖V x - g x‖ ∂(μ + ν)) ≤ ε ∧ ∀ x, |g x| ≤ M := by
  have : (μ + ν).WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure _
  have hVi : Integrable V (μ + ν) := integrable_of_measurable_bound' hV hVM
  obtain ⟨g, hg, hgi⟩ := Integrable.exists_boundedContinuous_integral_sub_le hVi hε
  let f : C(E, ℝ) :=
    ⟨fun x => max (-M) (min M (g x)), by fun_prop⟩
  refine ⟨BoundedContinuousFunction.mkOfBound f (2 * M) ?_, ?_, ?_⟩
  · intro x y
    have hx : |max (-M) (min M (g x))| ≤ M := abs_le.mpr ⟨le_max_left _ _,
      max_le (by linarith) (min_le_left _ _)⟩
    have hy : |max (-M) (min M (g y))| ≤ M := abs_le.mpr ⟨le_max_left _ _,
      max_le (by linarith) (min_le_left _ _)⟩
    rw [Real.dist_eq]
    show |max (-M) (min M (g x)) - max (-M) (min M (g y))| ≤ 2 * M
    have := abs_le.mp hx
    have := abs_le.mp hy
    rw [abs_le]
    constructor <;> linarith
  · show (∫ x, ‖V x - max (-M) (min M (g x))‖ ∂(μ + ν)) ≤ ε
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
      (hVi.sub hgi).norm (ae_of_all _ fun x => ?_)) hg
    show ‖V x - max (-M) (min M (g x))‖ ≤ ‖V x - g x‖
    simp only [Real.norm_eq_abs]
    rw [abs_sub_comm (V x) (max (-M) (min M (g x))), abs_sub_comm (V x) (g x)]
    exact abs_clamp_sub_le (hVM x)
  · intro x
    show |max (-M) (min M (g x))| ≤ M
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- **Donsker-Varadhan inequality for bounded measurable test functions.** If the inequality
`∫ f dμ ≤ C + log ∫ exp f dν` holds for all bounded continuous `f`, it holds for all bounded
measurable `V`. -/
theorem integral_le_of_measurable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C : ℝ}
    (H : ∀ f : BoundedContinuousFunction E ℝ,
      ∫ x, f x ∂μ ≤ C + Real.log (∫ x, Real.exp (f x) ∂ν))
    {V : E → ℝ} (hV : Measurable V) {M : ℝ} (hVM : ∀ x, |V x| ≤ M) :
    ∫ x, V x ∂μ ≤ C + Real.log (∫ x, Real.exp (V x) ∂ν) := by
  set M' := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hVM' : ∀ x, |V x| ≤ M' := fun x => (hVM x).trans (le_max_left _ _)
  have hexpV : Integrable (fun x => Real.exp (V x)) ν :=
    integrable_exp_of_measurable_bound hV hVM'
  have hZpos : 0 < ∫ x, Real.exp (V x) ∂ν := integral_exp_pos hexpV
  have hVμ : Integrable V μ := integrable_of_measurable_bound' hV hVM'
  have hVν : Integrable V ν := integrable_of_measurable_bound' hV hVM'
  have hVL : Integrable V (μ + ν) := integrable_of_measurable_bound' hV hVM'
  -- for each `ε > 0`, a bounded continuous approximation gives a quantitative bound
  have key : ∀ ε : ℝ, 0 < ε →
      ∫ x, V x ∂μ ≤ C + Real.log ((∫ x, Real.exp (V x) ∂ν) + Real.exp M' * ε) + ε := by
    intro ε hε
    obtain ⟨g, hg, hgM⟩ := exists_bcf_approx (μ := μ) (ν := ν) hV hM0 hVM' hε
    have hgμ : Integrable (fun x => g x) μ := bcf_integrable g
    have hgν : Integrable (fun x => g x) ν := bcf_integrable g
    have hgL : Integrable (fun x => g x) (μ + ν) := bcf_integrable g
    have hdμ : Integrable (fun x => ‖V x - g x‖) μ := (hVμ.sub hgμ).norm
    have hdν : Integrable (fun x => ‖V x - g x‖) ν := (hVν.sub hgν).norm
    have hdL : Integrable (fun x => ‖V x - g x‖) (μ + ν) := (hVL.sub hgL).norm
    -- (i) `∫ V dμ ≤ ∫ g dμ + ε`
    have hi1 : ∫ x, ‖V x - g x‖ ∂μ ≤ ∫ x, ‖V x - g x‖ ∂(μ + ν) :=
      integral_mono_measure (Measure.le_add_right le_rfl)
        (ae_of_all _ fun x => norm_nonneg _) hdL
    have hi2 : ∫ x, (V x - g x) ∂μ ≤ ∫ x, ‖V x - g x‖ ∂μ :=
      integral_mono (hVμ.sub hgμ) hdμ (fun x => le_norm_self _)
    have hi : ∫ x, V x ∂μ ≤ ∫ x, g x ∂μ + ε := by
      have hsub := integral_sub hVμ hgμ
      linarith [hi1, hi2, hg, hsub]
    -- (ii) the Donsker-Varadhan inequality for `g`
    have hii := H g
    -- (iii) `∫ exp g dν ≤ ∫ exp V dν + exp M' ε`
    have hgexp : Integrable (fun x => Real.exp (g x)) ν :=
      integrable_exp_of_measurable_bound g.continuous.measurable hgM
    have hpt : ∀ x, Real.exp (g x) ≤ Real.exp (V x) + Real.exp M' * ‖V x - g x‖ := by
      intro x
      have h1 := abs_exp_sub_exp_le (hgM x) (hVM' x)
      have h2 : Real.exp (g x) - Real.exp (V x) ≤ Real.exp M' * |g x - V x| :=
        le_trans (le_abs_self _) h1
      rw [Real.norm_eq_abs, abs_sub_comm (V x) (g x)]
      linarith
    have hiii1 : ∫ x, Real.exp (g x) ∂ν
        ≤ ∫ x, (Real.exp (V x) + Real.exp M' * ‖V x - g x‖) ∂ν :=
      integral_mono hgexp (hexpV.add (hdν.const_mul _)) hpt
    have hiii2 : ∫ x, (Real.exp (V x) + Real.exp M' * ‖V x - g x‖) ∂ν
        = (∫ x, Real.exp (V x) ∂ν) + Real.exp M' * ∫ x, ‖V x - g x‖ ∂ν := by
      rw [integral_add hexpV (hdν.const_mul _), integral_const_mul]
    have hiii3 : ∫ x, ‖V x - g x‖ ∂ν ≤ ∫ x, ‖V x - g x‖ ∂(μ + ν) :=
      integral_mono_measure (Measure.le_add_left le_rfl)
        (ae_of_all _ fun x => norm_nonneg _) hdL
    have hiii4 : ∫ x, Real.exp (g x) ∂ν ≤ (∫ x, Real.exp (V x) ∂ν) + Real.exp M' * ε := by
      have := mul_le_mul_of_nonneg_left (hiii3.trans hg) (Real.exp_pos M').le
      linarith [hiii1, hiii2]
    -- (iv) monotonicity of `log`
    have hpos : 0 < ∫ x, Real.exp (g x) ∂ν := integral_exp_pos hgexp
    have hlog := Real.log_le_log hpos hiii4
    linarith [hi, hii, hlog]
  -- let `ε ↓ 0`
  set Z := ∫ x, Real.exp (V x) ∂ν with hZ
  set D := C + Real.log Z with hD
  by_contra hcon
  rw [not_le] at hcon
  set δ := ∫ x, V x ∂μ - D with hδ
  set φ : ℝ → ℝ := fun ε => C + Real.log (Z + Real.exp M' * ε) + ε with hφ
  have hcont : ContinuousAt φ 0 := by
    apply ContinuousAt.add
    · apply ContinuousAt.add continuousAt_const
      apply ContinuousAt.log (by fun_prop)
      simp [hZpos.ne']
    · exact continuousAt_id
  have hφ0 : φ 0 = D := by simp [φ, hD]
  have hlt : φ 0 < D + δ := by rw [hφ0]; linarith
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), φ ε < D + δ :=
    hcont.eventually (gt_mem_nhds hlt)
  obtain ⟨ε, hεlt, hεpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (a := (0 : ℝ))
      (s := Set.Ioi 0))).exists
  have hk := key ε (Set.mem_Ioi.mp hεpos)
  have hφε : φ ε = C + Real.log (Z + Real.exp M' * ε) + ε := rfl
  linarith

/-! ### Absolute continuity -/

/-- Absolute continuity from the inequality for bounded measurable test functions, with the
test functions `V = n · 1_A`. -/
theorem absolutelyContinuous_of_bcf {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C : ℝ}
    (H : ∀ f : BoundedContinuousFunction E ℝ,
      ∫ x, f x ∂μ ≤ C + Real.log (∫ x, Real.exp (f x) ∂ν)) :
    μ ≪ ν := by
  have hA : ∀ A : Set E, MeasurableSet A → ν A = 0 → μ A = 0 := by
    intro A hAm hν
    have hae : ∀ᵐ x ∂ν, x ∉ A := by
      rw [ae_iff]; simpa using hν
    have hbound : ∀ n : ℕ, (n : ℝ) * μ.real A ≤ C := by
      intro n
      have hmeas : Measurable (A.indicator (fun _ : E => (n : ℝ))) :=
        measurable_const.indicator hAm
      have hVb : ∀ x, |A.indicator (fun _ : E => (n : ℝ)) x| ≤ (n : ℝ) := by
        intro x
        by_cases hx : x ∈ A
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx]
      have hV := integral_le_of_measurable H hmeas hVb
      have hexp1 : ∫ x, Real.exp (A.indicator (fun _ : E => (n : ℝ)) x) ∂ν = 1 := by
        rw [integral_congr_ae (g := fun _ => (1 : ℝ))]
        · simp
        · filter_upwards [hae] with x hx
          simp [Set.indicator_of_notMem hx]
      rw [hexp1, Real.log_one, add_zero, integral_indicator_const _ hAm, smul_eq_mul] at hV
      linarith
    by_contra hne
    have hpos : 0 < μ.real A := ENNReal.toReal_pos hne (measure_ne_top μ A)
    obtain ⟨n, hn⟩ := exists_nat_gt (C / μ.real A)
    have h1 := hbound n
    have h2 : C < (n : ℝ) * μ.real A := by
      have := (div_lt_iff₀ hpos).mp hn
      linarith
    linarith
  intro s hs
  exact measure_mono_null (subset_toMeasurable ν s)
    (hA _ (measurableSet_toMeasurable ν s) (by rw [measure_toMeasurable]; exact hs))

/-! ### Real-variable lemmas for the truncated log-likelihood ratio -/

/-- The truncated logarithm `min n (log (max t (exp (-n))))` of a value `t ≥ 0`. -/
noncomputable def truncLLR (t : ℝ) (n : ℕ) : ℝ :=
  min (n : ℝ) (Real.log (max t (Real.exp (-(n : ℝ)))))

theorem measurable_truncLLR (n : ℕ) : Measurable (fun t : ℝ => truncLLR t n) :=
  measurable_const.min (measurable_id.max measurable_const).log

theorem truncLLR_abs (t : ℝ) (n : ℕ) : |truncLLR t n| ≤ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hup : truncLLR t n ≤ n := min_le_left _ _
  have hlo : -(n : ℝ) ≤ truncLLR t n := by
    refine le_min (by linarith) ?_
    have := Real.log_le_log (Real.exp_pos (-(n : ℝ))) (le_max_right t (Real.exp (-(n : ℝ))))
    rw [Real.log_exp] at this
    exact this
  exact abs_le.mpr ⟨hlo, hup⟩

theorem truncLLR_le_pos (t : ℝ) (n : ℕ) : truncLLR t n ≤ max (Real.log t) 0 := by
  unfold truncLLR
  refine (min_le_right _ _).trans ?_
  rcases le_total (Real.exp (-(n : ℝ))) t with h | h
  · rw [max_eq_left h]
    exact le_max_left _ _
  · rw [max_eq_right h, Real.log_exp]
    exact le_max_of_le_right (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem exp_truncLLR_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Real.exp (truncLLR t n) ≤ t + Real.exp (-(n : ℝ)) := by
  have hpos : 0 < max t (Real.exp (-(n : ℝ))) :=
    lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  calc Real.exp (truncLLR t n)
      ≤ Real.exp (Real.log (max t (Real.exp (-(n : ℝ))))) :=
        Real.exp_le_exp.mpr (min_le_right _ _)
    _ = max t (Real.exp (-(n : ℝ))) := Real.exp_log hpos
    _ ≤ t + Real.exp (-(n : ℝ)) :=
        max_le (by linarith [Real.exp_pos (-(n : ℝ))]) (by linarith [Real.exp_pos (-(n : ℝ))])

/-- Lower bound: for `t > 0`, the truncation is above `-max (-log t) 0`. -/
theorem neg_max_le_truncLLR {t : ℝ} (ht : 0 < t) (n : ℕ) :
    -max (-Real.log t) 0 ≤ truncLLR t n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN0 : 0 ≤ max (-Real.log t) 0 := le_max_right _ _
  have hNL : -Real.log t ≤ max (-Real.log t) 0 := le_max_left _ _
  unfold truncLLR
  rcases le_total (Real.exp (-(n : ℝ))) t with h | h
  · rw [max_eq_left h]
    refine le_min ?_ ?_
    · linarith
    · linarith
  · rw [max_eq_right h, Real.log_exp]
    refine le_min ?_ ?_
    · linarith
    · have hlog : Real.log t ≤ -(n : ℝ) := by
        have := Real.log_le_log ht h
        rwa [Real.log_exp] at this
      linarith

/-- For `t > 0`, the truncation converges to `log t` as `n → ∞`. -/
theorem truncLLR_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => truncLLR t n) atTop (𝓝 (Real.log t)) := by
  have hT : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in atTop, Real.log t ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.log t)
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ)) < t :=
    hT.eventually (gt_mem_nhds ht)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev1, hev2] with n h1 h2
  unfold truncLLR
  rw [max_eq_left h2.le, min_eq_right h1]

/-- Pointwise bound used for the absolute values: `(-log t)⁺ · t ≤ 1`. -/
theorem mul_max_neg_log_le_one {t : ℝ} (ht : 0 ≤ t) :
    t * max (-Real.log t) 0 ≤ 1 := by
  rcases eq_or_lt_of_le ht with h0 | hpos
  · rw [← h0]; simp
  · rcases le_total (-Real.log t) 0 with hl | hl
    · rw [max_eq_right hl]; simp
    · rw [max_eq_left hl]
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at h1
      nlinarith [mul_le_mul_of_nonneg_left h1 ht, mul_inv_cancel₀ hpos.ne']

/-- `|max a 0| ≤ b` whenever `|a| ≤ b`. -/
theorem abs_max_zero_le (a b : ℝ) (hb : |a| ≤ b) : |max a 0| ≤ b := by
  have hb0 : 0 ≤ b := (abs_nonneg a).trans hb
  rw [abs_le]
  exact ⟨le_max_of_le_right (by linarith), max_le (le_trans (le_abs_self a) hb) hb0⟩

/-- **Donsker-Varadhan bound.** Let `C ≥ 0` and suppose `∫ f dμ ≤ C + log ∫ exp f dν` for every
bounded continuous `f`. Then `KL(μ | ν) ≤ C`. -/
theorem klDiv_le_of_bcf {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C : ℝ} (_hC : 0 ≤ C)
    (H : ∀ f : BoundedContinuousFunction E ℝ,
      ∫ x, f x ∂μ ≤ C + Real.log (∫ x, Real.exp (f x) ∂ν)) :
    klDiv μ ν ≤ ENNReal.ofReal C := by
  have hac : μ ≪ ν := absolutelyContinuous_of_bcf H
  set F : E → ℝ := fun x => (μ.rnDeriv ν x).toReal with hFdef
  have hFm : Measurable F := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hFnn : ∀ x, 0 ≤ F x := fun x => ENNReal.toReal_nonneg
  have hFint : Integrable F ν := by
    have := (integrable_rnDeriv_smul_iff (f := fun _ : E => (1 : ℝ)) hac).mpr
      (integrable_const 1)
    simpa using this
  have hFpos : ∀ᵐ x ∂μ, 0 < F x := by
    filter_upwards [Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_lt_top μ ν)]
      with x hx1 hx2
    exact ENNReal.toReal_pos hx1.ne' hx2.ne
  -- (1) the bounds for the truncated log-likelihood ratios `h n = truncLLR (F ·) n`
  have hhm : ∀ n : ℕ, Measurable (fun x => truncLLR (F x) n) :=
    fun n => (measurable_truncLLR n).comp hFm
  have hbound_n : ∀ n : ℕ, ∫ x, truncLLR (F x) n ∂μ ≤ C + Real.exp (-(n : ℝ)) := by
    intro n
    have hV := integral_le_of_measurable H (hhm n) (fun x => truncLLR_abs (F x) n)
    have hexp_int : Integrable (fun x => Real.exp (truncLLR (F x) n)) ν :=
      integrable_exp_of_measurable_bound (hhm n) (fun x => truncLLR_abs (F x) n)
    have hpos : 0 < ∫ x, Real.exp (truncLLR (F x) n) ∂ν := integral_exp_pos hexp_int
    have hle : ∫ x, Real.exp (truncLLR (F x) n) ∂ν ≤ 1 + Real.exp (-(n : ℝ)) := by
      have hint2 : Integrable (fun x => F x + Real.exp (-(n : ℝ))) ν :=
        hFint.add (integrable_const _)
      have h1 := integral_mono hexp_int hint2 (fun x => exp_truncLLR_le (hFnn x) n)
      rw [integral_add hFint (integrable_const _), integral_const] at h1
      have hF1 : ∫ x, F x ∂ν = 1 := by
        rw [Measure.integral_toReal_rnDeriv hac]; simp
      simp only [hFdef] at hF1
      rw [hF1] at h1
      simpa using h1
    have hlog : Real.log (∫ x, Real.exp (truncLLR (F x) n) ∂ν) ≤ Real.exp (-(n : ℝ)) := by
      have h2 := Real.log_le_log hpos hle
      have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp (-(n : ℝ)))
      linarith
    linarith
  -- (2) integrability of the negative part of `log (dμ/dν)` under `μ`
  have hLm : Measurable (fun x => Real.log (F x)) := hFm.log
  have hNm : Measurable (fun x => max (-Real.log (F x)) 0) := (hLm.neg).max measurable_const
  have hPm : Measurable (fun x => max (Real.log (F x)) 0) := hLm.max measurable_const
  have hNlint : ∫⁻ x, ENNReal.ofReal (max (-Real.log (F x)) 0) ∂μ ≤ 1 := by
    have hmeas : Measurable (fun x => ENNReal.ofReal (max (-Real.log (F x)) 0)) :=
      ENNReal.measurable_ofReal.comp hNm
    calc ∫⁻ x, ENNReal.ofReal (max (-Real.log (F x)) 0) ∂μ
        = ∫⁻ x, μ.rnDeriv ν x * ENNReal.ofReal (max (-Real.log (F x)) 0) ∂ν :=
          (lintegral_rnDeriv_mul hac hmeas.aemeasurable).symm
      _ ≤ ∫⁻ _x, 1 ∂ν := by
          refine lintegral_mono (fun x => ?_)
          by_cases htop : μ.rnDeriv ν x = ⊤
          · simp [htop, hFdef]
          · rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_le_one]
            exact mul_max_neg_log_le_one ENNReal.toReal_nonneg
      _ = 1 := by simp
  have hNint : Integrable (fun x => max (-Real.log (F x)) 0) μ := by
    refine ⟨hNm.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => le_max_right _ _)).mpr
      (lt_of_le_of_lt hNlint ENNReal.one_lt_top)
  -- (3) Fatou for the positive part
  have hid : ∀ a : ℝ, max a 0 = a + max (-a) 0 := by
    intro a
    rcases le_total 0 a with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hpos_bd : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (max (truncLLR (F x) n) 0) ∂μ
      ≤ ENNReal.ofReal (C + 1 + ∫ x, max (-Real.log (F x)) 0 ∂μ) := by
    intro n
    have hi1 : Integrable (fun x => truncLLR (F x) n) μ :=
      integrable_of_measurable_bound' (hhm n) (fun x => truncLLR_abs (F x) n)
    have hi2 : Integrable (fun x => max (-truncLLR (F x) n) 0) μ :=
      integrable_of_measurable_bound' ((hhm n).neg.max measurable_const)
        (fun x => abs_max_zero_le _ _ (by rw [abs_neg]; exact truncLLR_abs (F x) n))
    have hi3 : Integrable (fun x => max (truncLLR (F x) n) 0) μ :=
      integrable_of_measurable_bound' ((hhm n).max measurable_const)
        (fun x => abs_max_zero_le _ _ (truncLLR_abs (F x) n))
    have hsplit : ∫ x, max (truncLLR (F x) n) 0 ∂μ
        = ∫ x, truncLLR (F x) n ∂μ + ∫ x, max (-truncLLR (F x) n) 0 ∂μ := by
      rw [← integral_add hi1 hi2]
      exact integral_congr_ae (ae_of_all _ fun x => hid _)
    have hneg : ∫ x, max (-truncLLR (F x) n) 0 ∂μ ≤ ∫ x, max (-Real.log (F x)) 0 ∂μ := by
      refine integral_mono_ae hi2 hNint (hFpos.mono fun x hx => ?_)
      have hl := neg_max_le_truncLLR hx n
      exact max_le (by linarith) (le_max_right _ _)
    have hexp_le : Real.exp (-(n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
    have hnn : (0 : ℝ) ≤ ∫ x, max (truncLLR (F x) n) 0 ∂μ := integral_nonneg fun x => le_max_right _ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi3 (ae_of_all _ fun x => le_max_right _ _)]
    apply ENNReal.ofReal_le_ofReal
    have := hbound_n n
    rw [hsplit]
    linarith
  have hFatou : ∫⁻ x, ENNReal.ofReal (max (Real.log (F x)) 0) ∂μ
      ≤ ENNReal.ofReal (C + 1 + ∫ x, max (-Real.log (F x)) 0 ∂μ) := by
    have hlim_pt : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => ENNReal.ofReal (max (truncLLR (F x) n) 0))
        atTop (𝓝 (ENNReal.ofReal (max (Real.log (F x)) 0))) :=
      hFpos.mono fun x hx =>
        ENNReal.tendsto_ofReal ((truncLLR_tendsto hx).max tendsto_const_nhds)
    have hF := lintegral_liminf_le (μ := μ) (u := atTop)
      (f := fun (n : ℕ) (x : E) => ENNReal.ofReal (max (truncLLR (F x) n) 0))
      (fun n => ENNReal.measurable_ofReal.comp ((hhm n).max measurable_const))
    calc ∫⁻ x, ENNReal.ofReal (max (Real.log (F x)) 0) ∂μ
        = ∫⁻ x, Filter.liminf (fun n : ℕ => ENNReal.ofReal (max (truncLLR (F x) n) 0)) atTop ∂μ :=
          lintegral_congr_ae (hlim_pt.mono fun x hx => hx.liminf_eq.symm)
      _ ≤ Filter.liminf (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (max (truncLLR (F x) n) 0) ∂μ) atTop :=
          hF
      _ ≤ ENNReal.ofReal (C + 1 + ∫ x, max (-Real.log (F x)) 0 ∂μ) :=
          Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hpos_bd).frequently
  have hPint : Integrable (fun x => max (Real.log (F x)) 0) μ := by
    refine ⟨hPm.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => le_max_right _ _)).mpr
      (lt_of_le_of_lt hFatou ENNReal.ofReal_lt_top)
  have hLint : Integrable (fun x => Real.log (F x)) μ := by
    have heq : (fun x => Real.log (F x))
        = fun x => max (Real.log (F x)) 0 - max (-Real.log (F x)) 0 := by
      funext x
      rcases le_total 0 (Real.log (F x)) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [heq]
    exact hPint.sub hNint
  -- (4) dominated convergence for the truncations
  have hbd : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖truncLLR (F x) n‖
      ≤ max (Real.log (F x)) 0 + max (-Real.log (F x)) 0 := fun n =>
    hFpos.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_le]
      have hu := truncLLR_le_pos (F x) n
      have hl := neg_max_le_truncLLR hx n
      have h1 : 0 ≤ max (-Real.log (F x)) 0 := le_max_right _ _
      have h2 : 0 ≤ max (Real.log (F x)) 0 := le_max_right _ _
      constructor <;> linarith
  have hDCT : Tendsto (fun n : ℕ => ∫ x, truncLLR (F x) n ∂μ) atTop
      (𝓝 (∫ x, Real.log (F x) ∂μ)) :=
    tendsto_integral_of_dominated_convergence
      (fun x => max (Real.log (F x)) 0 + max (-Real.log (F x)) 0)
      (fun n => (hhm n).aestronglyMeasurable) (hPint.add hNint) hbd
      (hFpos.mono fun x hx => truncLLR_tendsto hx)
  have hexp0 : Tendsto (fun n : ℕ => C + Real.exp (-(n : ℝ))) atTop (𝓝 (C + 0)) :=
    tendsto_const_nhds.add (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
  have hL_le : ∫ x, Real.log (F x) ∂μ ≤ C + 0 :=
    le_of_tendsto_of_tendsto' hDCT hexp0 (fun n => hbound_n n)
  -- (5) conclusion
  have hllr : llr μ ν = fun x => Real.log (F x) := rfl
  have hint : Integrable (llr μ ν) μ := by rw [hllr]; exact hLint
  have hI : ∫ x, llr μ ν x ∂μ = ∫ x, Real.log (F x) ∂μ := by rw [hllr]
  rw [klDiv_of_ac_of_integrable hac hint]
  simp only [probReal_univ, add_sub_cancel_right]
  apply ENNReal.ofReal_le_ofReal
  linarith

end VPFPChaos

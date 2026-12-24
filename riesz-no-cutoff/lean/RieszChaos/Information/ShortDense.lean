module

public import RieszChaos.Information.Fixed
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import RieszChaos.Information.Fixed
public import RieszChaos.Infra.TV
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Short times and dense perturbations (`cor:short` and `cor:dense`)

Statements and supporting definitions for Corollaries 16 and 17 of
`Coulomb-subcritical-rev1.tex`: the short-time necessity of `t_N log N → 0`
(TeX 2767–2773), and the dense-`Gδ` divergence after discarding a vanishing
fraction of observations (TeX 2787–2807).

The analytic headlines `corollary_short` and `corollary_dense` are explicitly
OPEN. All other declarations are proved. The total definitions record the
conventions at `N=0,1`, `k>N`, and early zero radii; the asymptotic statements
are insensitive to these finite prefixes.
-/

set_option linter.style.haveILetI false
set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Topology BigOperators ENNReal

namespace RieszChaos

/-! ## Affinity–total-variation comparison (support for `cor:short`) -/

/-- Pointwise arithmetic mean–geometric mean inequality for nonnegative
reals: `2 √(a b) ≤ a + b`. -/
lemma two_mul_sqrt_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  have hs := sq_nonneg (Real.sqrt a - Real.sqrt b)
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
  rw [hmul]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- **Affinity–total-variation comparison.**  For probability measures
`μ = lam.withDensity (ofReal j)`, `ν = lam.withDensity (ofReal q)` with
measurable nonnegative densities `j, q` and σ-finite `lam`,
`1 − 𝒜(μ, ν) ≤ ‖μ − ν‖_TV` in the paper's convention. -/
theorem one_sub_rnAffinityReal_le_tvDistPaper_withDensity
    {α : Type*} [MeasurableSpace α] {lam : Measure α} [SigmaFinite lam]
    {j q : α → ℝ} (hj : Measurable j) (hq : Measurable q)
    (hj0 : ∀ x, 0 ≤ j x) (hq0 : ∀ x, 0 ≤ q x)
    (hF : IsProbabilityMeasure (lam.withDensity (fun x => ENNReal.ofReal (j x))))
    (hQ : IsProbabilityMeasure (lam.withDensity (fun x => ENNReal.ofReal (q x)))) :
    1 - rnAffinityReal lam (lam.withDensity (fun x => ENNReal.ofReal (j x)))
                          (lam.withDensity (fun x => ENNReal.ofReal (q x)))
      ≤ tvDistPaper (lam.withDensity (fun x => ENNReal.ofReal (j x)))
                    (lam.withDensity (fun x => ENNReal.ofReal (q x))) := by
  let μ : Measure α := lam.withDensity (fun x => ENNReal.ofReal (j x))
  let ν : Measure α := lam.withDensity (fun x => ENNReal.ofReal (q x))
  haveI hμ_prob : IsProbabilityMeasure μ := hF
  haveI hν_prob : IsProbabilityMeasure ν := hQ
  have hj_meas_enn : Measurable (fun x : α => ENNReal.ofReal (j x)) :=
    ENNReal.measurable_ofReal.comp hj
  have hq_meas_enn : Measurable (fun x : α => ENNReal.ofReal (q x)) :=
    ENNReal.measurable_ofReal.comp hq
  -- lintegrals and integrals equal to one
  have hμ_lintegral : ∫⁻ x, ENNReal.ofReal (j x) ∂lam = 1 := by
    have h := withDensity_apply (μ := lam) (f := fun x => ENNReal.ofReal (j x))
      MeasurableSet.univ
    have h' : μ Set.univ = ∫⁻ x, ENNReal.ofReal (j x) ∂lam := by simpa using h
    rw [← h', measure_univ]
  have hν_lintegral : ∫⁻ x, ENNReal.ofReal (q x) ∂lam = 1 := by
    have h := withDensity_apply (μ := lam) (f := fun x => ENNReal.ofReal (q x))
      MeasurableSet.univ
    have h' : ν Set.univ = ∫⁻ x, ENNReal.ofReal (q x) ∂lam := by simpa using h
    rw [← h', measure_univ]
  have hj_int : Integrable j lam :=
    (lintegral_ofReal_ne_top_iff_integrable hj.aestronglyMeasurable
      (Eventually.of_forall hj0)).mp (by rw [hμ_lintegral]; exact ENNReal.one_ne_top)
  have hq_int : Integrable q lam :=
    (lintegral_ofReal_ne_top_iff_integrable hq.aestronglyMeasurable
      (Eventually.of_forall hq0)).mp (by rw [hν_lintegral]; exact ENNReal.one_ne_top)
  have hj_integral : ∫ x, j x ∂lam = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hj0)
      hj.aestronglyMeasurable, hμ_lintegral]
    simp
  have hq_integral : ∫ x, q x ∂lam = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hq0)
      hq.aestronglyMeasurable, hν_lintegral]
    simp
  -- the affinity is the integral of sqrt (j q)
  have hrnj : μ.rnDeriv lam =ᵐ[lam] fun x => ENNReal.ofReal (j x) :=
    Measure.rnDeriv_withDensity lam hj_meas_enn
  have hrnq : ν.rnDeriv lam =ᵐ[lam] fun x => ENNReal.ofReal (q x) :=
    Measure.rnDeriv_withDensity lam hq_meas_enn
  have hsqrt_meas : AEStronglyMeasurable (fun x => Real.sqrt (j x * q x)) lam :=
    (Real.continuous_sqrt.measurable.comp (hj.mul hq)).aestronglyMeasurable
  have h_aff : rnAffinityReal lam μ ν = ∫ x, Real.sqrt (j x * q x) ∂lam := by
    unfold rnAffinityReal rnAffinity
    have hae : (fun x => ENNReal.ofReal (Real.sqrt
        (((μ.rnDeriv lam x).toReal) * ((ν.rnDeriv lam x).toReal))))
        =ᵐ[lam] fun x => ENNReal.ofReal (Real.sqrt (j x * q x)) := by
      filter_upwards [hrnj, hrnq] with x hx1 hx2
      rw [hx1, hx2, ENNReal.toReal_ofReal (hj0 x), ENNReal.toReal_ofReal (hq0 x)]
    rw [lintegral_congr_ae hae]
    rw [integral_eq_lintegral_of_nonneg_ae
      (μ := lam) (f := fun x => Real.sqrt (j x * q x))
      (Eventually.of_forall fun x => Real.sqrt_nonneg _) hsqrt_meas]
  -- integrability of min (j, q) and of sqrt (j q)
  have hmin_meas : Measurable (fun x => min (j x) (q x)) := hj.min hq
  have hmin_nonneg : ∀ x, 0 ≤ min (j x) (q x) := fun x => le_min (hj0 x) (hq0 x)
  have hmin_int : Integrable (fun x => min (j x) (q x)) lam :=
    hj_int.mono' hmin_meas.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hmin_nonneg x)]
      exact min_le_left _ _)
  have hsqrt_int : Integrable (fun x => Real.sqrt (j x * q x)) lam := by
    have hle := ((hj_int.add hq_int).div_const 2).mono'
      hsqrt_meas (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h := two_mul_sqrt_mul_le_add (hj0 x) (hq0 x)
        have h' : Real.sqrt (j x * q x) ≤ (j x + q x) / 2 := by linarith
        simpa using h')
    exact hle
  -- the set A = {q ≤ j}
  let A : Set α := {x | q x ≤ j x}
  have hA : MeasurableSet A := measurableSet_le hq hj
  have hμ_real_A : μ.real A = ∫ x in A, j x ∂lam := by
    rw [show μ.real A = (∫⁻ x in A, ENNReal.ofReal (j x) ∂lam).toReal from
      withDensity_real_apply _ hA]
    exact (integral_eq_lintegral_of_nonneg_ae (μ := lam.restrict A)
      (Eventually.of_forall hj0) hj.aestronglyMeasurable).symm
  have hν_real_A : ν.real A = ∫ x in A, q x ∂lam := by
    rw [show ν.real A = (∫⁻ x in A, ENNReal.ofReal (q x) ∂lam).toReal from
      withDensity_real_apply _ hA]
    exact (integral_eq_lintegral_of_nonneg_ae (μ := lam.restrict A)
      (Eventually.of_forall hq0) hq.aestronglyMeasurable).symm
  have hμ_sub_ν : μ.real A - ν.real A = ∫ x in A, (j x - q x) ∂lam := by
    rw [hμ_real_A, hν_real_A, ← integral_sub hj_int.integrableOn hq_int.integrableOn]
  have hdiff_nonneg : 0 ≤ ∫ x in A, (j x - q x) ∂lam := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hA] with x hx
    exact sub_nonneg.mpr hx
  have htv_ge : ∫ x in A, (j x - q x) ∂lam ≤ tvDistPaper μ ν := by
    have habs : |μ.real A - ν.real A| = ∫ x in A, (j x - q x) ∂lam := by
      rw [hμ_sub_ν, abs_of_nonneg hdiff_nonneg]
    rw [← habs]
    exact abs_measureReal_sub_le_tvDistPaper μ ν A hA
  -- splitting the integrals along A
  have hj_split : ∫ x in A, j x ∂lam + ∫ x in Aᶜ, j x ∂lam = 1 := by
    rw [integral_add_compl hA hj_int, hj_integral]
  have hmin_split : ∫ x, min (j x) (q x) ∂lam
      = ∫ x in A, q x ∂lam + ∫ x in Aᶜ, j x ∂lam := by
    rw [← integral_add_compl hA hmin_int]
    congr 1
    · apply setIntegral_congr_fun hA
      intro x hx
      exact min_eq_right hx
    · apply setIntegral_congr_fun hA.compl
      intro x hx
      have hlt : j x < q x := not_le.mp hx
      exact min_eq_left (le_of_lt hlt)
  have hsplit : ∫ x in A, (j x - q x) ∂lam = 1 - ∫ x, min (j x) (q x) ∂lam := by
    have h1 : ∫ x in A, (j x - q x) ∂lam = ∫ x in A, j x ∂lam - ∫ x in A, q x ∂lam :=
      integral_sub hj_int.integrableOn hq_int.integrableOn
    rw [h1, hmin_split]
    linarith
  -- min ≤ sqrt (j q)
  have hmin_le_sqrt : ∀ x, min (j x) (q x) ≤ Real.sqrt (j x * q x) := by
    intro x
    rw [Real.le_sqrt (hmin_nonneg x) (mul_nonneg (hj0 x) (hq0 x))]
    have h1 : min (j x) (q x) ≤ j x := min_le_left _ _
    have h2 : min (j x) (q x) ≤ q x := min_le_right _ _
    have h3 : 0 ≤ min (j x) (q x) := hmin_nonneg x
    have hmul : min (j x) (q x) * min (j x) (q x) ≤ j x * q x :=
      mul_le_mul h1 h2 h3 (hj0 x)
    nlinarith
  have hmin_integral_le :
      ∫ x, min (j x) (q x) ∂lam ≤ ∫ x, Real.sqrt (j x * q x) ∂lam :=
    integral_mono hmin_int hsqrt_int hmin_le_sqrt
  calc 1 - rnAffinityReal lam μ ν
      = 1 - ∫ x, Real.sqrt (j x * q x) ∂lam := by rw [h_aff]
    _ ≤ 1 - ∫ x, min (j x) (q x) ∂lam := by linarith
    _ = ∫ x in A, (j x - q x) ∂lam := by rw [hsplit]
    _ ≤ tvDistPaper μ ν := htv_ge

/-! ## Total definitions for `cor:short` -/

/-- The scale `t_N log N` of TeX 2768–2772, computed with `Real.log` on `ℝ`.
At `N = 0` and `N = 1` it vanishes (`shortScale_zero`, `shortScale_one`). -/
noncomputable def shortScale (t : ℕ → ℝ) (N : ℕ) : ℝ :=
  t N * Real.log (N : ℝ)

/-- `t_N ↓ 0`: a positive, antitone sequence of times tending to zero
(TeX 2767). -/
structure IsShortTimeNullSequence (t : ℕ → ℝ) : Prop where
  positive : ∀ N : ℕ, 0 < t N
  antitone : Antitone t
  tendsto_zero : Tendsto t atTop (𝓝 0)

/-- The total-variation distance `‖F_t − Q_t‖_TV` of TeX 2767–2773 for an
arbitrary total flow `S` and profile `f`, with `F_t = (S_t)_# G_0`
(`particleLaw S (f 0) t`) and the reference law `Q_t`
(`fixedReferenceLaw choice f N t`), in the paper's convention
`tvDistPaper` of `RieszChaos.Infra.TV`. -/
noncomputable def fixedTVLawOf (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  tvDistPaper (particleLaw S (f 0) t) (fixedReferenceLaw choice f N t)

/-- The total-variation distance `‖F_{t} − Q_{t}‖_TV` of TeX 2767–2773 for
the bundled datum `x`. -/
noncomputable def fixedTVLaw (N : ℕ) (choice : FixedQChoice)
    (x : FixedDatumRaw) (t : ℝ) : ℝ :=
  fixedTVLawOf N choice (fixedDatumFlows x N) (fixedDatumProfile x) t

/-- The all-data convergence hypothesis of the first assertion of
`cor:short` (TeX 2768–2770): for every horizon `T > 0`, every datum of the
finite-regularity class with fixed `M` (`IsFiniteFixedDatum M T`) and both
choices of `Q_t`, `‖F_{t_N} − Q_{t_N}‖_TV → 0`. -/
def ShortTVLimitZero (M : ℕ) (t : ℕ → ℝ) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ x : FixedDatumRaw, IsFiniteFixedDatum M T x →
    ∀ choice : FixedQChoice,
      Tendsto (fun N : ℕ => fixedTVLaw N choice x (t N)) atTop (𝓝 0)

/-- The scale `t_N log N` is unbounded above.  This is deliberately **not**
`Tendsto (shortScale t) atTop atTop`: `cor:short` only assumes
unboundedness (TeX 2770–2771). -/
def ShortScaleUnbounded (t : ℕ → ℝ) : Prop :=
  ¬ BddAbove (Set.range (shortScale t))

/-- Convergence of `‖F_{t_{s j}} − Q_{t_{s j}}‖_TV` to one along a
subsequence `s`. -/
def ShortTVLimitOneAlong (t : ℕ → ℝ) (s : ℕ → ℕ) (choice : FixedQChoice)
    (x : FixedDatumRaw) : Prop :=
  Tendsto (fun j : ℕ => fixedTVLaw (s j) choice x (t (s j))) atTop (𝓝 1)

/-! ## Headline statement (`cor:short`, TeX 2767–2773) -/

/-- **OPEN analytic node (`cor:short`, TeX 2767–2773).**

Let `t_N ↓ 0`.  If `‖F_{t_N} − Q_{t_N}‖_TV → 0` for all data of the
finite regularity class in `theo:fixed` with fixed `M ≥ 6`, then
`t_N log N → 0`.  If `t_N log N` is unbounded, there is a fixed smooth
datum in that theorem for which this distance tends to one along a
subsequence (simultaneously for both choices of `Q_t`).

The proof is the one of TeX 2775–2785: `eq:average` with `m ≍ N ^ ε`
along a subsequence with `t_N log N ≥ δ > 0` contradicts
`1 − 𝒜 ≤ ‖·‖_TV` and dominated convergence; in the unbounded case choose
`t_{N_j} log N_j ≥ j^3` and increasing dyadic scales
`m_j ≍ N_j ^ (ε / (D + j))`, `a_{m_j} := m_j ^ (−D − j)`, for which the
affinities are summable by `eq:average`, giving total-variation distance
tending to `1` along `(N_j)`. -/
theorem corollary_short (M : ℕ) (hM : 6 ≤ M) (t : ℕ → ℝ)
    (ht : IsShortTimeNullSequence t) :
    (ShortTVLimitZero M t → Tendsto (shortScale t) atTop (𝓝 0)) ∧
    (ShortScaleUnbounded t →
      ∃ (T : ℝ) (x : FixedDatumRaw) (s : ℕ → ℕ),
        0 < T ∧ IsSmoothFixedDatum T x ∧ StrictMono s ∧
          ∀ choice : FixedQChoice, ShortTVLimitOneAlong t s choice x) := by
  sorry

/-! ## Elementary facts on the scale `t_N log N` -/

lemma shortScale_zero (t : ℕ → ℝ) : shortScale t 0 = 0 := by
  simp [shortScale]

lemma shortScale_one (t : ℕ → ℝ) : shortScale t 1 = 0 := by
  simp [shortScale]

/-- The degenerate indices `N = 0` and `N = 1` do not contribute to
`t_N log N` (both `Real.log 0` and `Real.log 1` vanish in Lean). -/
lemma shortScale_eq_zero_of_le_one (t : ℕ → ℝ) {N : ℕ} (hN : N ≤ 1) :
    shortScale t N = 0 := by
  interval_cases N <;> simp [shortScale]

lemma shortScale_pos_of_three_le {t : ℕ → ℝ} (ht : IsShortTimeNullSequence t)
    {N : ℕ} (hN : 3 ≤ N) : 0 < shortScale t N := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  exact mul_pos (ht.positive N) (Real.log_pos hN1)

lemma shortScale_nonneg_of_three_le {t : ℕ → ℝ} (ht : IsShortTimeNullSequence t)
    {N : ℕ} (hN : 3 ≤ N) : 0 ≤ shortScale t N :=
  le_of_lt (shortScale_pos_of_three_le ht hN)

/-- Unboundedness of `t_N log N` written as an explicit `∀ B ∃ N`; this is
the form used in the proof of `cor:short` (choose `N_j` with
`t_{N_j} log N_j ≥ j^3`). -/
lemma shortScaleUnbounded_iff (t : ℕ → ℝ) :
    ShortScaleUnbounded t ↔ ∀ B : ℝ, ∃ N : ℕ, B ≤ shortScale t N := by
  unfold ShortScaleUnbounded
  rw [not_bddAbove_iff]
  constructor
  · intro h B
    obtain ⟨x, ⟨N, rfl⟩, hx⟩ := h (B + 1)
    exact ⟨N, le_of_lt (by linarith : B < shortScale t N)⟩
  · intro h B
    obtain ⟨N, hN⟩ := h (B + 1)
    exact ⟨shortScale t N, ⟨N, rfl⟩, by linarith⟩

lemma shortScaleUnbounded_iff_forall_exists_ge (t : ℕ → ℝ) :
    ShortScaleUnbounded t ↔ ∀ B : ℝ, ∃ N : ℕ, 3 ≤ N ∧ B ≤ shortScale t N := by
  rw [shortScaleUnbounded_iff]
  constructor
  · intro h B
    have hsum : 0 ≤ |shortScale t 0| + |shortScale t 1| + |shortScale t 2| := by positivity
    obtain ⟨N, hN⟩ := h (max B 0 + (|shortScale t 0| + |shortScale t 1| + |shortScale t 2|) + 1)
    refine ⟨N, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have h0 := shortScale_zero t
      have h1 := shortScale_one t
      interval_cases N
      · rw [h0, h1] at hN
        have hmax : 0 ≤ max B 0 := le_max_right B 0
        have h2 : 0 ≤ |shortScale t 2| := abs_nonneg _
        simp only [abs_zero, zero_add] at hN
        linarith
      · rw [h0, h1] at hN
        have hmax : 0 ≤ max B 0 := le_max_right B 0
        have h2 : 0 ≤ |shortScale t 2| := abs_nonneg _
        simp only [abs_zero, zero_add] at hN
        linarith
      · nlinarith [le_max_right B 0, abs_nonneg (shortScale t 0),
          abs_nonneg (shortScale t 1), abs_nonneg (shortScale t 2),
          le_abs_self (shortScale t 2)]
    · have := le_max_left B 0
      linarith
  · intro h B
    obtain ⟨N, _, hN⟩ := h B
    exact ⟨N, hN⟩

/-! ## Order-theoretic extraction of the subsequence -/

/-- A sequence tending to `0` has bounded range. -/
lemma bddAbove_range_of_tendsto_zero {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) : BddAbove (Set.range u) := by
  rw [Metric.tendsto_atTop] at hu
  obtain ⟨N, hN⟩ := hu 1 zero_lt_one
  refine ⟨max 1 (∑ k ∈ Finset.range N, |u k|), ?_⟩
  rintro x ⟨n, rfl⟩
  by_cases hn : n < N
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
    have hle : |u n| ≤ ∑ k ∈ Finset.range N, |u k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (u k)) hmem
    have h1 : u n ≤ |u n| := le_abs_self (u n)
    exact le_trans (le_trans h1 hle) (le_max_right _ _)
  · have hn' : N ≤ n := le_of_not_gt hn
    have hdist : dist (u n) (0 : ℝ) < 1 := hN n hn'
    rw [Real.dist_eq, sub_zero] at hdist
    have hlt : u n < 1 := lt_of_le_of_lt (le_abs_self (u n)) hdist
    exact le_of_lt (lt_of_lt_of_le hlt (le_max_left _ _))

lemma not_tendsto_zero_of_shortScaleUnbounded {t : ℕ → ℝ}
    (hu : ShortScaleUnbounded t) : ¬ Tendsto (shortScale t) atTop (𝓝 0) :=
  fun h => hu (bddAbove_range_of_tendsto_zero h)

/-- If `f : ℕ → ℝ` is unbounded above, then it exceeds any prescribed bound
arbitrarily late: for every `N₀` and `B` there is `N ≥ N₀` with `B ≤ f N`. -/
lemma exists_ge_of_unbounded {f : ℕ → ℝ} (hf : ∀ B : ℝ, ∃ N : ℕ, B ≤ f N)
    (N₀ : ℕ) (B : ℝ) : ∃ N : ℕ, N₀ ≤ N ∧ B ≤ f N := by
  let C : ℝ := max B 0 + (∑ k ∈ Finset.range N₀, |f k|) + 1
  have hC : B ≤ C := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range N₀, |f k| :=
      Finset.sum_nonneg (fun k _ => abs_nonneg (f k))
    have hB0 : B ≤ max B 0 := le_max_left B 0
    dsimp [C]
    linarith
  obtain ⟨N, hN⟩ := hf C
  refine ⟨N, ?_, le_trans hC hN⟩
  by_contra hlt
  push Not at hlt
  have hmem : N ∈ Finset.range N₀ := Finset.mem_range.mpr hlt
  have hle_sum : |f N| ≤ ∑ k ∈ Finset.range N₀, |f k| :=
    Finset.single_le_sum (fun k _ => abs_nonneg (f k)) hmem
  have hle_abs : f N ≤ |f N| := le_abs_self (f N)
  have h0 : 0 ≤ (∑ k ∈ Finset.range N₀, |f k|) :=
    Finset.sum_nonneg (fun k _ => abs_nonneg (f k))
  have hmax : 0 ≤ max B 0 := le_max_right B 0
  dsimp [C] at hN
  linarith

/-- From an unbounded sequence `f` and any comparison sequence `g` one can
extract a strictly increasing subsequence `s` with `g j ≤ f (s j)`; with
`g j = j^3` this is the choice `t_{N_j} log N_j ≥ j^3` of TeX 2780. -/
lemma exists_strictMono_ge_of_unbounded {f : ℕ → ℝ}
    (hf : ∀ B : ℝ, ∃ N : ℕ, B ≤ f N) (g : ℕ → ℝ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j : ℕ, g j ≤ f (s j) := by
  classical
  let s0 : ℕ := Classical.choose (exists_ge_of_unbounded hf 0 (g 0))
  have hs0 : g 0 ≤ f s0 :=
    (Classical.choose_spec (exists_ge_of_unbounded hf 0 (g 0))).2
  let s : ℕ → ℕ := fun j => Nat.rec s0
    (fun k prev => Classical.choose (exists_ge_of_unbounded hf (prev + 1) (g (k + 1)))) j
  have hstep : ∀ k : ℕ, s k + 1 ≤ s (k + 1) ∧ g (k + 1) ≤ f (s (k + 1)) := by
    intro k
    exact Classical.choose_spec (exists_ge_of_unbounded hf (s k + 1) (g (k + 1)))
  refine ⟨s, strictMono_nat_of_lt_succ (fun k => by
    have h := (hstep k).1
    omega), ?_⟩
  intro j
  cases j with
  | zero => exact hs0
  | succ k => exact (hstep k).2

/-- Subsequence extraction from `∀ N, ∃ n ≥ N, P n`. -/
lemma exists_strictMono_of_forall_exists_ge {P : ℕ → Prop}
    (h : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ P n) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j : ℕ, P (s j) := by
  classical
  let s0 : ℕ := Classical.choose (h 0)
  have hs0 : P s0 := (Classical.choose_spec (h 0)).2
  let s : ℕ → ℕ := fun j => Nat.rec s0
    (fun _ prev => Classical.choose (h (prev + 1))) j
  have hstep : ∀ k : ℕ, s k + 1 ≤ s (k + 1) ∧ P (s (k + 1)) := by
    intro k
    exact Classical.choose_spec (h (s k + 1))
  refine ⟨s, strictMono_nat_of_lt_succ (fun k => by
    have h := (hstep k).1
    omega), ?_⟩
  intro j
  cases j with
  | zero => exact hs0
  | succ k => exact (hstep k).2

/-- If a real sequence does not tend to `0`, some `ε > 0` is exceeded in
absolute value along a strictly increasing subsequence. -/
lemma exists_subsequence_abs_ge_of_not_tendsto_zero {u : ℕ → ℝ}
    (hu : ¬ Tendsto u atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j : ℕ, ε ≤ |u (s j)| := by
  classical
  rw [Metric.tendsto_atTop] at hu
  push Not at hu
  obtain ⟨ε, hε, hN⟩ := hu
  have hge : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ε ≤ |u n| := by
    intro N
    obtain ⟨n, hn, hx⟩ := hN N
    rw [Real.dist_eq, sub_zero] at hx
    exact ⟨n, hn, hx⟩
  obtain ⟨s, hs, hP⟩ := exists_strictMono_of_forall_exists_ge hge
  exact ⟨ε, hε, s, hs, hP⟩

/-- Concrete form of the unbounded subsequence of TeX 2780: if `t_N log N`
is unbounded there is a strictly increasing `s` with `(j:ℝ)^3 ≤ t_{s j} log (s j)`
for every `j`. -/
lemma exists_strictMono_cube_le_of_shortScaleUnbounded {t : ℕ → ℝ}
    (hu : ShortScaleUnbounded t) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j : ℕ, (j : ℝ) ^ 3 ≤ shortScale t (s j) := by
  obtain ⟨s, hs, hge⟩ :=
    exists_strictMono_ge_of_unbounded ((shortScaleUnbounded_iff t).mp hu)
      (fun j : ℕ => (j : ℝ) ^ 3)
  exact ⟨s, hs, hge⟩

/-! ## Elementary properties of the total-variation distance `fixedTVLaw` -/

lemma fixedTVLawOf_nonneg (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ) :
    0 ≤ fixedTVLawOf N choice S f t :=
  tvDistPaper_nonneg _ _

lemma fixedTVLaw_nonneg (N : ℕ) (choice : FixedQChoice)
    (x : FixedDatumRaw) (t : ℝ) : 0 ≤ fixedTVLaw N choice x t :=
  fixedTVLawOf_nonneg N choice _ _ t

/-- `‖F_t − Q_t‖_TV ≤ 1` for probability laws; the paper's convention makes
`tvDistPaper` take values in `[0,1]`. -/
lemma fixedTVLawOf_le_one (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ)
    (hF : IsProbabilityMeasure (particleLaw S (f 0) t))
    (hQ : IsProbabilityMeasure (fixedReferenceLaw choice f N t)) :
    fixedTVLawOf N choice S f t ≤ 1 :=
  tvDistPaper_le_one _ _

lemma fixedTVLaw_le_one {T : ℝ} (x : FixedDatumRaw) (hx : FixedDatumCore T x)
    (choice : FixedQChoice) (N : ℕ) {t : ℝ} (ht : t ∈ fixedTimeInterval T) :
    fixedTVLaw N choice x t ≤ 1 :=
  fixedTVLawOf_le_one N choice _ _ t
    (hx.particleLaw_isProbability_profile N t)
    (hx.referenceLaw_isProbability choice N ht)

lemma fixedTVLawOf_eq_zero_of_eq (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ)
    (_hF : IsProbabilityMeasure (particleLaw S (f 0) t))
    (_hQ : IsProbabilityMeasure (fixedReferenceLaw choice f N t))
    (heq : particleLaw S (f 0) t = fixedReferenceLaw choice f N t) :
    fixedTVLawOf N choice S f t = 0 := by
  unfold fixedTVLawOf tvDistPaper
  rw [heq, MeasureTheory.tvDist_self]
  norm_num

/-! ## Affinity–TV comparison specialised to the `theo:fixed` laws -/

lemma measurable_fixedQ (choice : FixedQChoice) {f : ℝ → Phase → ℝ} {N : ℕ} {t : ℝ}
    (hf : Measurable (f t)) : Measurable (fixedQ choice f N t) := by
  cases choice with
  | pure => exact hf
  | mixture =>
      have h : fixedQ FixedQChoice.mixture f N t
          = fun z : Phase => (1 - (N : ℝ)⁻¹) * f t z + (N : ℝ)⁻¹ * fixedW z :=
        funext fun z => fixedQ_mixture f N t z
      rw [h]
      exact (hf.const_mul (1 - (N : ℝ)⁻¹)).add
        (fixedW_measurable.const_mul ((N : ℝ)⁻¹))

lemma measurable_productDensity {N : ℕ} {g : Phase → ℝ} (hg : Measurable g) :
    Measurable (fun Z : Config N => productDensity g Z) := by
  unfold productDensity
  exact Finset.measurable_prod _ (fun i _ => hg.comp (measurable_pi_apply i))

/-- The reference law `Q_t = q_t^{⊗N}` has its product density with respect
to Lebesgue measure on `Config N`, without any extra hypothesis beyond
measurability and nonnegativity of the one-particle profile `f t`. -/
lemma fixedReferenceLaw_eq_withDensity_productDensity (choice : FixedQChoice)
    (f : ℝ → Phase → ℝ) (N : ℕ) (t : ℝ)
    (hf : Measurable (f t)) (hnn : ∀ z : Phase, 0 ≤ f t z) :
    fixedReferenceLaw choice f N t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (productDensity (fixedQ choice f N t) Z)) :=
  productLaw_eq_withDensity_productDensity (measurable_fixedQ choice hf)
    (fixedQ_nonneg choice hnn)

/-- `1 − 𝒜(F_t, Q_t) ≤ ‖F_t − Q_t‖_TV` in the `theo:fixed` setting of
`cor:short`, under the density representation of `F_t` and the explicit
product-density representation of `Q_t` (the form already used by
`fixedEventProbability_le_exp_mul_affinity` and
`theorem_fixed_affinity_modulus`). -/
theorem one_sub_fixedAffinity_le_fixedTVLawOf
    (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ)
    (hF : particleLaw S (f 0) t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (jointDensity S (f 0) t Z)))
    (hQ : fixedReferenceLaw choice f N t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (productDensity (fixedQ choice f N t) Z)))
    (hFprob : IsProbabilityMeasure (particleLaw S (f 0) t))
    (hQprob : IsProbabilityMeasure (fixedReferenceLaw choice f N t))
    (hjoint_meas : Measurable (fun Z : Config N => jointDensity S (f 0) t Z))
    (hprod_meas : Measurable (fun Z : Config N =>
      productDensity (fixedQ choice f N t) Z))
    (hjoint_nonneg : ∀ Z : Config N, 0 ≤ jointDensity S (f 0) t Z)
    (hprod_nonneg : ∀ Z : Config N, 0 ≤ productDensity (fixedQ choice f N t) Z) :
    1 - fixedAffinity N choice S f t ≤ fixedTVLawOf N choice S f t := by
  haveI : SigmaFinite (volume : Measure (Config N)) := sigmaFinite_volume_config N
  have h := one_sub_rnAffinityReal_le_tvDistPaper_withDensity
    (lam := (volume : Measure (Config N)))
    (j := fun Z : Config N => jointDensity S (f 0) t Z)
    (q := fun Z : Config N => productDensity (fixedQ choice f N t) Z)
    hjoint_meas hprod_meas hjoint_nonneg hprod_nonneg ?_ ?_
  · simpa [fixedAffinity, fixedTVLawOf, hF, hQ] using h
  · rwa [← hF]
  · rwa [← hQ]

/-- Datum-level form of `one_sub_fixedAffinity_le_fixedTVLawOf` for a
finite-regularity datum of `theo:fixed`: the `Q_t` density representation is
derived from the datum's regularity, and positivity of `F_t, Q_t` from the
probability-measure instances of `FixedDatumCore`. -/
theorem one_sub_fixedAffinity_le_fixedTVLaw
    {M : ℕ} {T : ℝ} (x : FixedDatumRaw) (hx : IsFiniteFixedDatum M T x)
    (choice : FixedQChoice) (N : ℕ) {t : ℝ} (ht : t ∈ fixedTimeInterval T)
    (hF : particleLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal
          (jointDensity (fixedDatumFlows x N) (fixedDatumProfile x 0) t Z)))
    (hjoint_meas : Measurable (fun Z : Config N =>
      jointDensity (fixedDatumFlows x N) (fixedDatumProfile x 0) t Z))
    (hjoint_nonneg : ∀ Z : Config N,
      0 ≤ jointDensity (fixedDatumFlows x N) (fixedDatumProfile x 0) t Z) :
    1 - fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) t
      ≤ fixedTVLaw N choice x t := by
  have hf_meas : Measurable (fixedDatumProfile x t) :=
    (hx.contDiff_time t ht).continuous.measurable
  have hf_nn : ∀ z : Phase, 0 ≤ fixedDatumProfile x t z :=
    fun z => le_of_lt (hx.positive t ht z)
  have hQ : fixedReferenceLaw choice (fixedDatumProfile x) N t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal
          (productDensity (fixedQ choice (fixedDatumProfile x) N t) Z)) :=
    fixedReferenceLaw_eq_withDensity_productDensity choice (fixedDatumProfile x) N t
      hf_meas hf_nn
  exact one_sub_fixedAffinity_le_fixedTVLawOf N choice
    (fixedDatumFlows x N) (fixedDatumProfile x) t hF hQ
    (hx.particleLaw_isProbability_profile N t)
    (hx.referenceLaw_isProbability choice N ht)
    hjoint_meas
    (measurable_productDensity (measurable_fixedQ choice hf_meas))
    hjoint_nonneg
    (fun Z => productDensity_nonneg (fun z => fixedQ_nonneg choice hf_nn z) Z)

/-! ## Consistency of the two assertions of `cor:short` -/

/-- The first assertion of `cor:short` plus unboundedness of `t_N log N`
already yields a **single datum** and a **subsequence** along which the
total-variation distance stays bounded below by a positive constant: the
contrapositive of the all-data convergence statement.  (The second assertion
of `cor:short` is the stronger conclusion that the distance tends to `1`.) -/
lemma exists_datum_subsequence_bounded_of_unbounded
    {M : ℕ} {t : ℕ → ℝ} (hu : ShortScaleUnbounded t)
    (h1 : ShortTVLimitZero M t → Tendsto (shortScale t) atTop (𝓝 0)) :
    ∃ (T : ℝ) (x : FixedDatumRaw) (choice : FixedQChoice) (s : ℕ → ℕ) (ε : ℝ),
      0 < T ∧ IsFiniteFixedDatum M T x ∧ StrictMono s ∧ 0 < ε ∧
        ∀ j : ℕ, ε ≤ fixedTVLaw (s j) choice x (t (s j)) := by
  classical
  have hnot : ¬ ShortTVLimitZero M t := fun h =>
    not_tendsto_zero_of_shortScaleUnbounded hu (h1 h)
  unfold ShortTVLimitZero at hnot
  push Not at hnot
  obtain ⟨T, hT, x, hx, choice, hchoice⟩ := hnot
  obtain ⟨ε, hε, s, hs, hge⟩ :=
    exists_subsequence_abs_ge_of_not_tendsto_zero hchoice
  refine ⟨T, x, choice, s, ε, hT, hx, hs, hε, ?_⟩
  intro j
  have hnn : 0 ≤ fixedTVLaw (s j) choice x (t (s j)) := fixedTVLaw_nonneg _ _ _ _
  have := hge j
  rwa [abs_of_nonneg hnn] at this

/-- The second assertion of `cor:short` is incompatible with its first
hypothesis: a datum with convergence to `1` along a subsequence witnesses
`¬ ShortTVLimitZero M t`. -/
lemma not_ShortTVLimitZero_of_shortTVLimitOne
    {M : ℕ} {t : ℕ → ℝ} {T : ℝ} {x : FixedDatumRaw}
    {s : ℕ → ℕ} (hx : IsSmoothFixedDatum T x) (hs : StrictMono s)
    (h1 : ∀ choice : FixedQChoice, ShortTVLimitOneAlong t s choice x) :
    ¬ ShortTVLimitZero M t := by
  intro hzero
  have hT : (0 : ℝ) < T := hx.toFixedDatumCore.hT
  have hfin : IsFiniteFixedDatum M T x := hx.toFinite M
  have h0 : Tendsto (fun N : ℕ => fixedTVLaw N FixedQChoice.pure x (t N))
      atTop (𝓝 0) := hzero T hT x hfin FixedQChoice.pure
  have hsub : Tendsto (fun j : ℕ => fixedTVLaw (s j) FixedQChoice.pure x (t (s j)))
      atTop (𝓝 0) := h0.comp hs.tendsto_atTop
  have h1' : Tendsto (fun j : ℕ => fixedTVLaw (s j) FixedQChoice.pure x (t (s j)))
      atTop (𝓝 1) := h1 FixedQChoice.pure
  have : (0 : ℝ) = 1 := tendsto_nhds_unique hsub h1'
  norm_num at this

/-! ## Regularity class monotonicity and `T = 0` degeneracy -/

/-- A `C^{M'}` datum with `M ≤ M'` is a `C^M` datum: the finite-regularity
classes of `theo:fixed` decrease with `M`. -/
lemma IsFiniteFixedDatum.of_le {M M' : ℕ} {T : ℝ} {x : FixedDatumRaw}
    (hx : IsFiniteFixedDatum M' T x) (hMM' : M ≤ M') :
    IsFiniteFixedDatum M T x where
  toFixedDatumCore := hx.toFixedDatumCore
  contDiff_initial := hx.contDiff_initial.of_le (by exact_mod_cast hMM')
  contDiff_time t ht := (hx.contDiff_time t ht).of_le (by exact_mod_cast hMM')
  rapid_decay j hj k := hx.rapid_decay j (le_trans hj hMM') k

/-- The all-data hypothesis of `cor:short` for a smaller regularity `M` is
stronger: it implies the hypothesis for any `M' ≥ M`. -/
lemma ShortTVLimitZero.mono {M M' : ℕ} {t : ℕ → ℝ} (hMM' : M ≤ M')
    (h : ShortTVLimitZero M t) : ShortTVLimitZero M' t :=
  fun T hT x hx choice => h T hT x (hx.of_le hMM') choice

/-- The horizon `T = 0` datum class is empty (`FixedDatumCore.hT : 0 < T`),
so `ShortTVLimitZero M t` over `T > 0` loses no data at `T = 0`. -/
lemma not_isFiniteFixedDatum_zero (M : ℕ) (x : FixedDatumRaw) :
    ¬ IsFiniteFixedDatum M 0 x := by
  intro hx
  have h := hx.toFixedDatumCore.hT
  norm_num at h

lemma not_isFiniteFixedDatum_of_nonpos {M : ℕ} {T : ℝ} (hT : T ≤ 0)
    (x : FixedDatumRaw) : ¬ IsFiniteFixedDatum M T x := by
  intro hx
  have h := hx.toFixedDatumCore.hT
  linarith

/-! ## Non-vacuity checks -/

/-- `t_N = 1/(N+1)` is a positive null sequence (`t_N ↓ 0`). -/
lemma isShortTimeNullSequence_inv_succ :
    IsShortTimeNullSequence (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) := by
  refine ⟨fun N => by positivity, ?_, ?_⟩
  · intro a b hab
    have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    exact one_div_le_one_div_of_le ha hab'
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- `log N / N → 0` along the naturals. -/
lemma tendsto_log_div_nat_atTop_zero :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using h
  exact h'.comp tendsto_natCast_atTop_atTop

/-- For `t_N = 1/(N+1)` the scale `t_N log N` tends to `0`: a witness that
the conclusion of the first assertion of `cor:short` is attained. -/
lemma shortScale_inv_succ_tendsto_zero :
    Tendsto (fun N : ℕ =>
        shortScale (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) N) atTop (𝓝 0) := by
  have hfun : (fun N : ℕ => shortScale (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) N)
      = fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1) * Real.log (N : ℝ) := rfl
  rw [hfun]
  refine squeeze_zero' ?_ ?_ tendsto_log_div_nat_atTop_zero
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN'
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have h := div_le_div_of_nonneg_left (a := Real.log (N : ℝ)) hlog hNpos
      (by linarith : (N : ℝ) ≤ (N : ℝ) + 1)
    calc (1 : ℝ) / ((N : ℝ) + 1) * Real.log (N : ℝ)
        = Real.log (N : ℝ) / ((N : ℝ) + 1) := by ring
      _ ≤ Real.log (N : ℝ) / (N : ℝ) := h

/-- The conclusion of the first assertion of `cor:short` is attained:
`t_N = 1/(N+1)` satisfies `t_N ↓ 0` and `t_N log N → 0`. -/
lemma exists_shortTimeNullSequence_tendsto_shortScale_zero :
    ∃ t : ℕ → ℝ, IsShortTimeNullSequence t ∧ Tendsto (shortScale t) atTop (𝓝 0) :=
  ⟨fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1), isShortTimeNullSequence_inv_succ,
    shortScale_inv_succ_tendsto_zero⟩

/-- Tending to `+∞` is strictly stronger than being unbounded: every
`t_N log N → +∞` is unbounded, but `cor:short` only assumes the latter
(explicit non-implication examples are recorded in `B16_audit.md`). -/
lemma shortScaleUnbounded_of_tendsto_atTop {t : ℕ → ℝ}
    (h : Tendsto (shortScale t) atTop atTop) : ShortScaleUnbounded t := by
  rw [shortScaleUnbounded_iff]
  intro B
  rw [Filter.tendsto_atTop_atTop] at h
  obtain ⟨N, hN⟩ := h B
  exact ⟨N, hN N le_rfl⟩

/-- The unshifted sequence `t_N = 1/N` is *not* a null sequence at `N = 0`
(Lean's inverse gives `1/0 = 0`, and `t` is not antitone through `0`); this
records why the shifted form `1/(N+1)` is used above. -/
example : ¬ IsShortTimeNullSequence (fun N : ℕ => (1 : ℝ) / (N : ℝ)) := by
  intro h
  have h1 := h.positive 0
  simp at h1

/-- `t_N = 1 / sqrt (log (N + 2))`: a positive null sequence with `t_N log N`
unbounded (the second branch of `cor:short` is non-vacuous). -/
noncomputable def shortScaleExample (N : ℕ) : ℝ :=
  1 / Real.sqrt (Real.log ((N : ℝ) + 2))

lemma shortScaleExample_pos (N : ℕ) : 0 < shortScaleExample N := by
  unfold shortScaleExample
  apply one_div_pos.mpr
  apply Real.sqrt_pos.mpr
  apply Real.log_pos
  have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

lemma shortScaleExample_antitone : Antitone shortScaleExample := by
  intro a b hab
  unfold shortScaleExample
  have hpos_a : (1 : ℝ) < (a : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    linarith
  have hpos_b : (1 : ℝ) < (b : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  have hle : Real.log ((a : ℝ) + 2) ≤ Real.log ((b : ℝ) + 2) := by
    apply Real.log_le_log (by linarith)
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  have hsq : Real.sqrt (Real.log ((a : ℝ) + 2)) ≤ Real.sqrt (Real.log ((b : ℝ) + 2)) :=
    Real.sqrt_le_sqrt hle
  have hpos : 0 < Real.sqrt (Real.log ((a : ℝ) + 2)) := Real.sqrt_pos.mpr (Real.log_pos hpos_a)
  exact one_div_le_one_div_of_le hpos hsq

lemma shortScaleExample_tendsto_zero : Tendsto shortScaleExample atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp h1
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (Real.log ((N : ℝ) + 2))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hinv : Tendsto (fun N : ℕ => (Real.sqrt (Real.log ((N : ℝ) + 2)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  change Tendsto (fun N : ℕ => 1 / Real.sqrt (Real.log ((N : ℝ) + 2))) atTop (𝓝 0)
  simpa [one_div] using hinv

lemma shortScaleExample_sqrt_two_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

lemma shortScaleExample_two_div_sqrt_two : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_eq_iff (ne_of_gt hpos)]
  linarith [shortScaleExample_sqrt_two_mul_self]

lemma shortScaleExample_shortScale_unbounded :
    ¬ BddAbove (Set.range (fun N : ℕ => shortScaleExample N * Real.log (N : ℝ))) := by
  rw [not_bddAbove_iff]
  intro B
  set M : ℝ := max (4 * (B + 1) ^ 2) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMB : 4 * (B + 1) ^ 2 ≤ M := le_max_left _ _
  have hexp_gt_one : (1 : ℝ) < Real.exp M := by
    have hpos : 0 < M := by linarith
    exact Real.one_lt_exp_iff.mpr hpos
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp M)
  have hNgt : Real.exp M < (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos M) hNgt
  have hNge2 : 2 ≤ N := by
    have h1 : (1 : ℝ) < (N : ℝ) := lt_trans hexp_gt_one hNgt
    have h2 : (1 : ℕ) < N := by exact_mod_cast h1
    omega
  have hlogN_ge_M : M ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos M) (le_of_lt hNgt)
    rwa [Real.log_exp] at h
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by linarith : (0 : ℝ) < M) hlogN_ge_M
  have hlogN_ge_4B : 4 * (B + 1) ^ 2 ≤ Real.log (N : ℝ) := le_trans hMB hlogN_ge_M
  have hNge2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge2
  -- log (N + 2) ≤ 2 log N
  have hlog_le : Real.log ((N : ℝ) + 2) ≤ 2 * Real.log (N : ℝ) := by
    have hle : (N : ℝ) + 2 ≤ (N : ℝ) * (N : ℝ) := by nlinarith
    calc Real.log ((N : ℝ) + 2) ≤ Real.log ((N : ℝ) * (N : ℝ)) :=
          Real.log_le_log (by linarith) hle
      _ = 2 * Real.log (N : ℝ) := by
          rw [Real.log_mul (ne_of_gt hNpos) (ne_of_gt hNpos)]
          ring
  have hlog2pos : 0 ≤ Real.log ((N : ℝ) + 2) := by
    apply Real.log_nonneg
    linarith
  have hsqrt_le : Real.sqrt (Real.log ((N : ℝ) + 2)) ≤
      Real.sqrt (2 * Real.log (N : ℝ)) := Real.sqrt_le_sqrt hlog_le
  -- lower bound on t_N log N
  have hden_pos : 0 < Real.sqrt (Real.log ((N : ℝ) + 2)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by linarith))
  have hden2_pos : 0 < Real.sqrt (2 * Real.log (N : ℝ)) :=
    Real.sqrt_pos.mpr (by linarith)
  have hinv_ge : 1 / Real.sqrt (2 * Real.log (N : ℝ)) ≤
      1 / Real.sqrt (Real.log ((N : ℝ) + 2)) :=
    one_div_le_one_div_of_le hden_pos hsqrt_le
  have hratio1 : Real.log (N : ℝ) / Real.sqrt (2 * Real.log (N : ℝ)) ≤
      shortScaleExample N * Real.log (N : ℝ) := by
    unfold shortScaleExample
    have hmul := mul_le_mul_of_nonneg_left hinv_ge (le_of_lt hlogN_pos)
    calc Real.log (N : ℝ) / Real.sqrt (2 * Real.log (N : ℝ))
        = Real.log (N : ℝ) * (1 / Real.sqrt (2 * Real.log (N : ℝ))) := by ring
      _ ≤ Real.log (N : ℝ) * (1 / Real.sqrt (Real.log ((N : ℝ) + 2))) := hmul
      _ = 1 / Real.sqrt (Real.log ((N : ℝ) + 2)) * Real.log (N : ℝ) := by ring
  -- identify L / sqrt (2 L) with sqrt L / sqrt 2
  have hratio2 : Real.log (N : ℝ) / Real.sqrt (2 * Real.log (N : ℝ)) =
      Real.sqrt (Real.log (N : ℝ)) / Real.sqrt 2 := by
    have hsplit : Real.sqrt (2 * Real.log (N : ℝ)) =
        Real.sqrt 2 * Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_mul (by norm_num) _
    rw [hsplit]
    have hsq : Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ)) =
        Real.log (N : ℝ) := Real.mul_self_sqrt (le_of_lt hlogN_pos)
    have h1 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have h2 : Real.sqrt (Real.log (N : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlogN_pos)
    field_simp
    rw [sq, hsq]
  -- bound B ≤ sqrt L / sqrt 2
  have hsqrt4B : Real.sqrt (4 * (B + 1) ^ 2) = 2 * |B + 1| := by
    have h4 : Real.sqrt (4 * (B + 1) ^ 2) = Real.sqrt 4 * Real.sqrt ((B + 1) ^ 2) :=
      Real.sqrt_mul (by norm_num) _
    have hsqrt4 : Real.sqrt 4 = 2 := by
      have h := Real.sqrt_sq (x := (2 : ℝ)) (by norm_num)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact h
    rw [h4, hsqrt4, Real.sqrt_sq_eq_abs]
  have hsqrtL_ge : 2 * |B + 1| ≤ Real.sqrt (Real.log (N : ℝ)) := by
    have h := Real.sqrt_le_sqrt hlogN_ge_4B
    rwa [hsqrt4B] at h
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hB_le : B + 1 ≤ Real.sqrt (Real.log (N : ℝ)) / Real.sqrt 2 := by
    have habsB : B + 1 ≤ |B + 1| := le_abs_self (B + 1)
    have h1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have h2 : |B + 1| ≤ Real.sqrt 2 * |B + 1| := by nlinarith [abs_nonneg (B + 1)]
    have h3 : Real.sqrt 2 * |B + 1| = 2 * |B + 1| / Real.sqrt 2 := by
      rw [eq_div_iff (ne_of_gt hsqrt2pos)]
      calc Real.sqrt 2 * |B + 1| * Real.sqrt 2
          = (Real.sqrt 2 * Real.sqrt 2) * |B + 1| := by ring
        _ = 2 * |B + 1| := by rw [shortScaleExample_sqrt_two_mul_self]
    have h4 : 2 * |B + 1| / Real.sqrt 2 ≤
        Real.sqrt (Real.log (N : ℝ)) / Real.sqrt 2 :=
      div_le_div_of_nonneg_right hsqrtL_ge (Real.sqrt_nonneg 2)
    calc B + 1 ≤ |B + 1| := habsB
      _ ≤ Real.sqrt 2 * |B + 1| := h2
      _ = 2 * |B + 1| / Real.sqrt 2 := h3
      _ ≤ Real.sqrt (Real.log (N : ℝ)) / Real.sqrt 2 := h4
  refine ⟨shortScaleExample N * Real.log (N : ℝ), ⟨N, rfl⟩, ?_⟩
  have h1 : B + 1 ≤ shortScaleExample N * Real.log (N : ℝ) := by
    rw [← hratio2] at hB_le
    exact le_trans hB_le hratio1
  linarith


/-- A positive null sequence with `t_N log N` unbounded (indeed tending to
`+∞`): the hypotheses of the second assertion of `cor:short` are non-vacuous. -/
lemma shortScaleExample_isShortTimeNullSequence :
    IsShortTimeNullSequence shortScaleExample :=
  ⟨shortScaleExample_pos, shortScaleExample_antitone, shortScaleExample_tendsto_zero⟩

lemma exists_shortTimeNullSequence_shortScaleUnbounded :
    ∃ t : ℕ → ℝ, IsShortTimeNullSequence t ∧ ShortScaleUnbounded t :=
  ⟨shortScaleExample, shortScaleExample_isShortTimeNullSequence,
    shortScaleExample_shortScale_unbounded⟩


/-- `F_t = (S_t)_# G_0` with `G_0 = f_0^{⊗N}` and `f_0 = profile x 0`; for a
datum of `FixedDatumCore` this agrees with `fixedDatumInitial x`
(`hx.initial_eq`), so `fixedTVLaw` uses the paper's `G_0 = f_in^{⊗N}`. -/
lemma particleLaw_profile_zero_eq_initial {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) (N : ℕ) (t : ℝ) :
    particleLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) t =
      particleLaw (fixedDatumFlows x N) (fixedDatumInitial x) t := by
  rw [hx.initial_eq]

/-- The simultaneous form of the second conjunct implies the weaker
choice-wise reading `∀ choice, ∃ s, StrictMono s ∧ …` (same datum `x`,
possibly different subsequences for the two choices of `Q_t`). -/
lemma choicewise_of_shortTVLimitOneAlong {t : ℕ → ℝ} {x : FixedDatumRaw}
    {s : ℕ → ℕ} (hs : StrictMono s)
    (h : ∀ choice : FixedQChoice, ShortTVLimitOneAlong t s choice x) :
    ∀ choice : FixedQChoice, ∃ s' : ℕ → ℕ, StrictMono s' ∧
      ShortTVLimitOneAlong t s' choice x :=
  fun choice => ⟨s, hs, h choice⟩


/-- If `t` is antitone, eventually positive and tends to `0`, then its finite
prefix can be altered so that it is positive everywhere; the resulting `t'`
is a `IsShortTimeNullSequence` equal to `t` eventually.  Hence any statement
proved for `t_N ↓ 0` with positivity for all `N` (as in `corollary_short`)
also applies to the reading where positivity is only eventual. -/
lemma exists_shortTimeNullSequence_eventuallyEq_of_eventually_positive
    {t : ℕ → ℝ} (hanti : Antitone t) (hev : ∀ᶠ N in atTop, 0 < t N)
    (htend : Tendsto t atTop (𝓝 0)) :
    ∃ t' : ℕ → ℝ, IsShortTimeNullSequence t' ∧ t' =ᶠ[atTop] t := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨fun N => if N < N₀ then t N₀ else t N, ?_, ?_⟩
  · refine ⟨fun N => ?_, ?_, ?_⟩
    · by_cases h : N < N₀
      · simp only [h, ite_true]
        exact hN₀ N₀ le_rfl
      · simp only [h, ite_false]
        exact hN₀ N (le_of_not_gt h)
    · intro a b hab
      by_cases ha : a < N₀
      · by_cases hb : b < N₀
        · simp only [ha, hb, ite_true]
          exact le_rfl
        · have hN₀b : N₀ ≤ b := le_of_not_gt hb
          simp only [ha, hb, ite_true, ite_false]
          exact hanti hN₀b
      · have hb : ¬ b < N₀ := by omega
        simp only [ha, hb, ite_false]
        exact hanti hab
    · refine htend.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have h : ¬ N < N₀ := by omega
      simp only [h, ite_false]
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    have h : ¬ N < N₀ := by omega
    simp only [h, ite_false]

/-! ## Dense perturbations (`cor:dense`, TeX 2787–2807) -/

/-! ## The space `C_b^∞(ℝ^6)` and its Fréchet topology (TeX 2788–2790) -/

/-- A function on phase space is `C_b^∞` when it is `C^∞` and every
iterated derivative is bounded on all of `ℝ^6`.  This is the space
`C_b^∞(ℝ^6)` of TeX 2788–2790, with `ℝ^6` represented by `Phase`. -/
def IsCbSmooth (u : Phase → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, ‖iteratedFDeriv ℝ n u z‖ ≤ C

lemma isCbSmooth_zero : IsCbSmooth (0 : Phase → ℝ) := by
  refine ⟨contDiff_const, fun n => ⟨0, le_rfl, fun z => ?_⟩⟩
  rw [iteratedFDeriv_zero]
  simp

lemma isCbSmooth_neg {u : Phase → ℝ} (hu : IsCbSmooth u) :
    IsCbSmooth (-u) := by
  refine ⟨hu.1.neg, fun n => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hu.2 n
  refine ⟨C, hC0, fun z => ?_⟩
  have hderiv : (iteratedFDeriv ℝ n (-u)) z = -(iteratedFDeriv ℝ n u z) := by
    rw [iteratedFDeriv_neg]
    rfl
  rw [hderiv, norm_neg]
  exact hC z

lemma isCbSmooth_add {u v : Phase → ℝ} (hu : IsCbSmooth u) (hv : IsCbSmooth v) :
    IsCbSmooth (u + v) := by
  refine ⟨hu.1.add hv.1, fun n => ?_⟩
  obtain ⟨Cu, hCu0, hCu⟩ := hu.2 n
  obtain ⟨Cv, hCv0, hCv⟩ := hv.2 n
  refine ⟨Cu + Cv, add_nonneg hCu0 hCv0, fun z => ?_⟩
  have hderiv : iteratedFDeriv ℝ n (u + v) z =
      iteratedFDeriv ℝ n u z + iteratedFDeriv ℝ n v z := by
    rw [iteratedFDeriv_add (hu.1.of_le (by simp)) (hv.1.of_le (by simp))]
    rfl
  rw [hderiv]
  calc ‖iteratedFDeriv ℝ n u z + iteratedFDeriv ℝ n v z‖
      ≤ ‖iteratedFDeriv ℝ n u z‖ + ‖iteratedFDeriv ℝ n v z‖ := norm_add_le _ _
    _ ≤ Cu + Cv := add_le_add (hCu z) (hCv z)

lemma isCbSmooth_smul (a : ℝ) {u : Phase → ℝ} (hu : IsCbSmooth u) :
    IsCbSmooth (a • u) := by
  refine ⟨hu.1.const_smul a, fun n => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hu.2 n
  refine ⟨‖a‖ * C, mul_nonneg (norm_nonneg a) hC0, fun z => ?_⟩
  have hderiv : (iteratedFDeriv ℝ n (a • u)) z =
      a • iteratedFDeriv ℝ n u z := by
    rw [iteratedFDeriv_const_smul_apply
      (hu.1.of_le (by simp) |>.contDiffAt (x := z))]
  rw [hderiv, norm_smul]
  exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg a)

/-- The subspace `C_b^∞(ℝ^6)` of `Phase → ℝ`, with inherited vector
space operations. -/
noncomputable def cbSmoothSubmodule : Submodule ℝ (Phase → ℝ) where
  carrier := {u | IsCbSmooth u}
  zero_mem' := isCbSmooth_zero
  add_mem' := fun hu hv => isCbSmooth_add hu hv
  smul_mem' := fun a _ hu => isCbSmooth_smul a hu

/-- The type `C_b^∞(ℝ^6)` of TeX 2788–2790. -/
abbrev CbSmoothProfile : Type := cbSmoothSubmodule

/-! ## The `C_b^M` seminorms and the Fréchet topology -/

/-- The `n`-th derivative sup-seminorm `sup_z ‖D^n u(z)‖` on
`C_b^∞(ℝ^6)`.  Boundedness of the range is part of `IsCbSmooth`. -/
noncomputable def cbDerivSup (n : ℕ) (u : CbSmoothProfile) : ℝ :=
  sSup (Set.range fun z : Phase =>
    ‖iteratedFDeriv ℝ n (u : Phase → ℝ) z‖)

lemma cbDerivSup_nonneg (n : ℕ) (u : CbSmoothProfile) : 0 ≤ cbDerivSup n u := by
  unfold cbDerivSup
  have hbdd : BddAbove (Set.range fun z : Phase =>
      ‖iteratedFDeriv ℝ n (u : Phase → ℝ) z‖) := by
    obtain ⟨C, _, hC⟩ := u.2.2 n
    exact ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩
  have hmem : ‖iteratedFDeriv ℝ n (u : Phase → ℝ) (0 : Phase)‖ ∈
      Set.range fun z : Phase => ‖iteratedFDeriv ℝ n (u : Phase → ℝ) z‖ :=
    ⟨(0 : Phase), rfl⟩
  exact le_trans (norm_nonneg _) (le_csSup hbdd hmem)

lemma cbDerivSup_le {n : ℕ} {u : CbSmoothProfile} {C : ℝ}
    (hC : ∀ z : Phase, ‖iteratedFDeriv ℝ n (u : Phase → ℝ) z‖ ≤ C) :
    cbDerivSup n u ≤ C := by
  unfold cbDerivSup
  apply csSup_le
  · exact ⟨‖iteratedFDeriv ℝ n (u : Phase → ℝ) (0 : Phase)‖, ⟨(0 : Phase), rfl⟩⟩
  · rintro _ ⟨z, rfl⟩
    exact hC z

lemma cbDerivSup_zero (n : ℕ) : cbDerivSup n (0 : CbSmoothProfile) = 0 := by
  apply le_antisymm
  · refine cbDerivSup_le (fun z => ?_)
    have h0 : ((0 : CbSmoothProfile) : Phase → ℝ) = (0 : Phase → ℝ) := rfl
    rw [h0, iteratedFDeriv_zero]
    simp
  · exact cbDerivSup_nonneg n 0

lemma cbDerivSup_add_le (n : ℕ) (u v : CbSmoothProfile) :
    cbDerivSup n (u + v) ≤ cbDerivSup n u + cbDerivSup n v := by
  refine cbDerivSup_le (fun z => ?_)
  have hderiv : iteratedFDeriv ℝ n ((u + v : CbSmoothProfile) : Phase → ℝ) z =
      iteratedFDeriv ℝ n (u : Phase → ℝ) z +
        iteratedFDeriv ℝ n (v : Phase → ℝ) z := by
    have hfun : ((u + v : CbSmoothProfile) : Phase → ℝ) =
        (u : Phase → ℝ) + (v : Phase → ℝ) := rfl
    rw [hfun, iteratedFDeriv_add (u.2.1.of_le (by simp)) (v.2.1.of_le (by simp))]
    rfl
  rw [hderiv]
  have hbdu : BddAbove (Set.range fun z : Phase =>
      ‖iteratedFDeriv ℝ n (u : Phase → ℝ) z‖) := by
    obtain ⟨C, _, hC⟩ := u.2.2 n
    exact ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩
  have hbdv : BddAbove (Set.range fun z : Phase =>
      ‖iteratedFDeriv ℝ n (v : Phase → ℝ) z‖) := by
    obtain ⟨C, _, hC⟩ := v.2.2 n
    exact ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩
  calc ‖iteratedFDeriv ℝ n (u : Phase → ℝ) z +
        iteratedFDeriv ℝ n (v : Phase → ℝ) z‖
      ≤ ‖iteratedFDeriv ℝ n (u : Phase → ℝ) z‖ +
          ‖iteratedFDeriv ℝ n (v : Phase → ℝ) z‖ := norm_add_le _ _
    _ ≤ cbDerivSup n u + cbDerivSup n v :=
        add_le_add (le_csSup hbdu ⟨z, rfl⟩) (le_csSup hbdv ⟨z, rfl⟩)

lemma cbDerivSup_smul_le (n : ℕ) (a : ℝ) (u : CbSmoothProfile) :
    cbDerivSup n (a • u) ≤ ‖a‖ * cbDerivSup n u := by
  refine cbDerivSup_le (fun z => ?_)
  have hfun : ((a • u : CbSmoothProfile) : Phase → ℝ) = a • (u : Phase → ℝ) := rfl
  have hderiv : iteratedFDeriv ℝ n ((a • u : CbSmoothProfile) : Phase → ℝ) z =
      a • iteratedFDeriv ℝ n (u : Phase → ℝ) z := by
    rw [hfun, iteratedFDeriv_const_smul_apply
      (u.2.1.of_le (by simp) |>.contDiffAt (x := z))]
  rw [hderiv, norm_smul]
  have hbdu : BddAbove (Set.range fun z : Phase =>
      ‖iteratedFDeriv ℝ n (u : Phase → ℝ) z‖) := by
    obtain ⟨C, _, hC⟩ := u.2.2 n
    exact ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩
  exact mul_le_mul_of_nonneg_left (le_csSup hbdu ⟨z, rfl⟩) (norm_nonneg a)

lemma cbDerivSup_smul (n : ℕ) (a : ℝ) (u : CbSmoothProfile) :
    cbDerivSup n (a • u) = ‖a‖ * cbDerivSup n u := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_smul, norm_zero, zero_mul]
    exact cbDerivSup_zero n
  · have hnorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
    refine le_antisymm (cbDerivSup_smul_le n a u) ?_
    have h := cbDerivSup_smul_le n a⁻¹ (a • u)
    have hinv : a⁻¹ • (a • u) = u := by
      rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [hinv] at h
    have hmul : ‖a‖ * cbDerivSup n u ≤
        ‖a‖ * (‖a⁻¹‖ * cbDerivSup n (a • u)) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg a)
    have hcoef : ‖a‖ * ‖a⁻¹‖ = 1 := by
      rw [norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha)]
    calc ‖a‖ * cbDerivSup n u
        ≤ ‖a‖ * (‖a⁻¹‖ * cbDerivSup n (a • u)) := hmul
      _ = (‖a‖ * ‖a⁻¹‖) * cbDerivSup n (a • u) := by ring
      _ = cbDerivSup n (a • u) := by rw [hcoef, one_mul]

/-- The `n`-th derivative seminorm on `C_b^∞(ℝ^6)`. -/
noncomputable def cbSmoothSeminorm (n : ℕ) : Seminorm ℝ CbSmoothProfile :=
  Seminorm.of (cbDerivSup n) (cbDerivSup_add_le n) (cbDerivSup_smul n)

lemma cbSmoothSeminorm_apply (n : ℕ) (u : CbSmoothProfile) :
    cbSmoothSeminorm n u = cbDerivSup n u := rfl

lemma cbSmoothSeminorm_nonneg (n : ℕ) (u : CbSmoothProfile) : 0 ≤ cbSmoothSeminorm n u :=
  cbDerivSup_nonneg n u

lemma cbSmoothSeminorm_zero (n : ℕ) : cbSmoothSeminorm n (0 : CbSmoothProfile) = 0 :=
  cbDerivSup_zero n

lemma cbSmoothSeminorm_add_le (n : ℕ) (u v : CbSmoothProfile) :
    cbSmoothSeminorm n (u + v) ≤ cbSmoothSeminorm n u + cbSmoothSeminorm n v :=
  cbDerivSup_add_le n u v

lemma cbSmoothSeminorm_smul (n : ℕ) (a : ℝ) (u : CbSmoothProfile) :
    cbSmoothSeminorm n (a • u) = ‖a‖ * cbSmoothSeminorm n u :=
  cbDerivSup_smul n a u

lemma cbSmoothSeminorm_zero_eq_imp_eq_zero (u : CbSmoothProfile)
    (h : cbSmoothSeminorm 0 u = 0) : u = 0 := by
  have hleft : ∀ z : Phase,
      ‖iteratedFDeriv ℝ 0 (u : Phase → ℝ) z‖ = 0 := by
    intro z
    have hbdd : BddAbove (Set.range fun z : Phase =>
        ‖iteratedFDeriv ℝ 0 (u : Phase → ℝ) z‖) := by
      obtain ⟨C, _, hC⟩ := u.2.2 0
      exact ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩
    have hle : ‖iteratedFDeriv ℝ 0 (u : Phase → ℝ) z‖ ≤ cbSmoothSeminorm 0 u := by
      rw [cbSmoothSeminorm_apply]
      exact le_csSup hbdd ⟨z, rfl⟩
    rw [h] at hle
    exact le_antisymm hle (norm_nonneg _)
  have hfun : (u : Phase → ℝ) = 0 := by
    funext z
    have hnorm : ‖(u : Phase → ℝ) z‖ = 0 := by
      have := hleft z
      rwa [norm_iteratedFDeriv_zero] at this
    exact norm_eq_zero.mp hnorm
  exact Subtype.ext hfun

lemma cbSmoothSeminorm_separating (u : CbSmoothProfile) (hu : u ≠ 0) :
    ∃ n : ℕ, cbSmoothSeminorm n u ≠ 0 := by
  by_contra h
  have h0 : cbSmoothSeminorm 0 u = 0 := by
    by_contra hne
    exact h ⟨0, hne⟩
  exact hu (cbSmoothSeminorm_zero_eq_imp_eq_zero u h0)

/-- The countable seminorm family defining the topology of uniform
convergence of all derivatives, including order zero (TeX 2788–2790). -/
noncomputable def cbSmoothSeminormFamily : SeminormFamily ℝ CbSmoothProfile ℕ :=
  fun n => cbSmoothSeminorm n

/-- The topology on `C_b^∞(ℝ^6)`: uniform convergence of all derivatives,
including order zero. -/
noncomputable instance cbSmoothTopology : TopologicalSpace CbSmoothProfile :=
  cbSmoothSeminormFamily.moduleFilterBasis.topology

lemma cbSmooth_withSeminorms : WithSeminorms cbSmoothSeminormFamily :=
  ⟨rfl⟩

instance cbSmooth_isTopologicalAddGroup : IsTopologicalAddGroup CbSmoothProfile :=
  cbSmooth_withSeminorms.isTopologicalAddGroup

instance cbSmooth_continuousSMul : ContinuousSMul ℝ CbSmoothProfile :=
  cbSmooth_withSeminorms.continuousSMul

noncomputable instance cbSmoothMeasurableSpace : MeasurableSpace CbSmoothProfile :=
  borel CbSmoothProfile

instance cbSmooth_borelSpace : BorelSpace CbSmoothProfile :=
  ⟨rfl⟩

instance cbSmooth_t1Space : T1Space CbSmoothProfile :=
  cbSmooth_withSeminorms.T1_of_separating cbSmoothSeminorm_separating

lemma cbSmoothSeminorm_continuous (n : ℕ) : Continuous (cbSmoothSeminorm n) :=
  cbSmooth_withSeminorms.continuous_seminorm n

/-! ## The `C_b^{16}` norm, `O_A`, and elementary topology -/

/-- The `C_b^M` norm `∑_{n=0}^{M} sup_z ‖D^n u(z)‖` on `C_b^∞(ℝ^6)`.
For `M = 16` this is the norm used in `O_A = {‖u‖_{C_b^{16}} < A}`
of TeX 2790. -/
noncomputable def cbNormUpTo (M : ℕ) (u : CbSmoothProfile) : ℝ :=
  ∑ n ∈ Finset.range (M + 1), cbSmoothSeminorm n u

/-- The `C_b^{16}` norm of TeX 2790. -/
noncomputable def cbNorm16 (u : CbSmoothProfile) : ℝ := cbNormUpTo 16 u

lemma cbNormUpTo_nonneg (M : ℕ) (u : CbSmoothProfile) : 0 ≤ cbNormUpTo M u := by
  unfold cbNormUpTo
  exact Finset.sum_nonneg fun n _ => cbSmoothSeminorm_nonneg n u

lemma cbNormUpTo_zero (M : ℕ) : cbNormUpTo M (0 : CbSmoothProfile) = 0 := by
  unfold cbNormUpTo
  simp [cbSmoothSeminorm_zero]

lemma cbNorm16_nonneg (u : CbSmoothProfile) : 0 ≤ cbNorm16 u :=
  cbNormUpTo_nonneg 16 u

lemma cbNorm16_zero : cbNorm16 (0 : CbSmoothProfile) = 0 :=
  cbNormUpTo_zero 16

lemma cbNormUpTo_add_le (M : ℕ) (u v : CbSmoothProfile) :
    cbNormUpTo M (u + v) ≤ cbNormUpTo M u + cbNormUpTo M v := by
  unfold cbNormUpTo
  calc ∑ n ∈ Finset.range (M + 1), cbSmoothSeminorm n (u + v)
      ≤ ∑ n ∈ Finset.range (M + 1), (cbSmoothSeminorm n u + cbSmoothSeminorm n v) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact cbSmoothSeminorm_add_le n u v
    _ = (∑ n ∈ Finset.range (M + 1), cbSmoothSeminorm n u) +
        (∑ n ∈ Finset.range (M + 1), cbSmoothSeminorm n v) := by
        rw [Finset.sum_add_distrib]

lemma cbNormUpTo_smul (M : ℕ) (a : ℝ) (u : CbSmoothProfile) :
    cbNormUpTo M (a • u) = ‖a‖ * cbNormUpTo M u := by
  unfold cbNormUpTo
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact cbSmoothSeminorm_smul n a u

/-- The continuous `C_b^M` norm as a function on `C_b^∞(ℝ^6)`. -/
lemma cbNormUpTo_continuous (M : ℕ) :
    Continuous (fun u : CbSmoothProfile => cbNormUpTo M u) := by
  unfold cbNormUpTo
  have hsum : ∀ s : Finset ℕ, Continuous (fun u : CbSmoothProfile =>
      ∑ n ∈ s, cbSmoothSeminorm n u) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using continuous_const (y := (0 : ℝ))
    · intro a s ha ih
      have h : Continuous (fun u : CbSmoothProfile => cbSmoothSeminorm a u +
          ∑ n ∈ s, cbSmoothSeminorm n u) := (cbSmoothSeminorm_continuous a).add ih
      simpa [Finset.sum_insert ha] using h
  exact hsum (Finset.range (M + 1))

lemma cbNorm16_continuous : Continuous (fun u : CbSmoothProfile => cbNorm16 u) :=
  cbNormUpTo_continuous 16

/-- The open `C_b^M`-ball `{‖u‖_{C_b^M} < A}`. -/
noncomputable def profileBall (M : ℕ) (A : ℝ) : Set CbSmoothProfile :=
  {u | cbNormUpTo M u < A}

/-- `O_A := {‖u‖_{C_b^{16}} < A}` of TeX 2790. -/
noncomputable def profileOA (A : ℝ) : Set CbSmoothProfile :=
  profileBall 16 A

lemma isOpen_profileBall (M : ℕ) (A : ℝ) : IsOpen (profileBall M A) :=
  isOpen_lt (cbNormUpTo_continuous M) continuous_const

lemma isOpen_profileOA (A : ℝ) : IsOpen (profileOA A) :=
  isOpen_profileBall 16 A

lemma zero_mem_profileBall {M : ℕ} {A : ℝ} (hA : 0 < A) :
    (0 : CbSmoothProfile) ∈ profileBall M A := by
  simp [profileBall, cbNormUpTo_zero, hA]

lemma zero_mem_profileOA {A : ℝ} (hA : 0 < A) :
    (0 : CbSmoothProfile) ∈ profileOA A :=
  zero_mem_profileBall (M := 16) hA

lemma profileBall_eq_empty_of_nonpos {M : ℕ} {A : ℝ} (hA : A ≤ 0) :
    profileBall M A = ∅ := by
  ext u
  simp only [profileBall, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  have h0 := cbNormUpTo_nonneg M u
  linarith

lemma profileOA_eq_empty_of_nonpos {A : ℝ} (hA : A ≤ 0) :
    profileOA A = ∅ :=
  profileBall_eq_empty_of_nonpos (M := 16) hA

lemma profileBall_mono {M : ℕ} {A B : ℝ} (hAB : A ≤ B) :
    profileBall M A ⊆ profileBall M B := by
  intro u hu
  simp only [profileBall, Set.mem_ofPred_eq] at hu ⊢
  linarith

lemma profileBall_add_mem {M : ℕ} {A B : ℝ} {u v : CbSmoothProfile}
    (hu : u ∈ profileBall M A) (hv : v ∈ profileBall M B) :
    u + v ∈ profileBall M (A + B) := by
  simp only [profileBall, Set.mem_ofPred_eq] at hu hv ⊢
  have h := cbNormUpTo_add_le M u v
  linarith

/-! ## The exponential profile density `f₀^u` (TeX 2788–2790) -/

/-- The normalising constant `Z_u = ∫ exp(-⟨z⟩ + u(z)) dz` of
TeX 2788–2790.  It is defined for every `u : CbSmoothProfile`; the
integral is the Bochner integral over `Phase = ℝ^6`. -/
noncomputable def expPartition (u : CbSmoothProfile) : ℝ :=
  ∫ z : Phase, Real.exp (-(japaneseBracket z) + (u : Phase → ℝ) z)

/-- The initial density `f₀^u(z) = Z_u⁻¹ exp(-⟨z⟩ + u(z))` of
TeX 2788–2790.  Division by zero is Lean's total convention; on the
`C_b^∞` profiles considered in `cor:dense` the partition function is
finite and positive (`expPartition_pos`, OPEN SUPPORT NODE below). -/
noncomputable def normalizedExpDensity (u : CbSmoothProfile) : Phase → ℝ :=
  fun z => (expPartition u)⁻¹ * Real.exp (-(japaneseBracket z) + (u : Phase → ℝ) z)

lemma normalizedExpDensity_apply (u : CbSmoothProfile) (z : Phase) :
    normalizedExpDensity u z =
      (expPartition u)⁻¹ * Real.exp (-(japaneseBracket z) + (u : Phase → ℝ) z) := rfl

/-! ## The scale `R_N` (TeX 2795–2796) -/

/-- `R_N := log(N / max(1, N - k_N))` of TeX 2795–2796, with `N` and
`k_N` cast to `ℝ`.  Total at `N = 0, 1`; for large `N` under
`k_N/N → 1` and `k_N ≤ N` it is positive and equals
`log(N/(N-k_N))` whenever `N - k_N ≥ 1`. -/
noncomputable def denseRN (k : ℕ → ℕ) (N : ℕ) : ℝ :=
  Real.log ((N : ℝ) / max (1 : ℝ) ((N : ℝ) - (k N : ℝ)))

lemma denseRN_zero (k : ℕ → ℕ) : denseRN k 0 = 0 := by
  unfold denseRN
  norm_num

lemma denseRN_one {k : ℕ → ℕ} (hk : k 1 ≤ 1) : denseRN k 1 = 0 := by
  unfold denseRN
  have hk1 : (k 1 : ℝ) ≤ 1 := by exact_mod_cast hk
  have hmax : max (1 : ℝ) ((1 : ℕ) - (k 1 : ℝ)) = 1 := by
    apply max_eq_left
    rw [Nat.cast_one]
    linarith
  rw [hmax]
  norm_num

/-- Under `k_N ≤ N` and `k_N/N → 1`, the scale `R_N` is eventually
strictly positive (indeed `log(N / max(1, N-k_N))` has numerator
strictly larger than the denominator for large `N`). -/
lemma eventually_denseRN_pos {k : ℕ → ℕ} (hkN : ∀ N, k N ≤ N)
    (hkn : Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ N : ℕ in atTop, 0 < denseRN k N := by
  have hhalf : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) < (k N : ℝ) / (N : ℝ) :=
    hkn.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hhalf, eventually_ge_atTop 2] with N hhalfN hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN2)
  have hkgt : (N : ℝ) / 2 < (k N : ℝ) := by
    have := mul_lt_mul_of_pos_right hhalfN hNpos
    field_simp [ne_of_gt hNpos] at this
    linarith
  have hk1 : (1 : ℝ) < (k N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    nlinarith
  have hkNle : (k N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN N
  have hmaxpos : 0 < max (1 : ℝ) ((N : ℝ) - (k N : ℝ)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmaxlt : max (1 : ℝ) ((N : ℝ) - (k N : ℝ)) < (N : ℝ) := by
    apply max_lt
    · have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    · linarith
  have hratio : 1 < (N : ℝ) / max (1 : ℝ) ((N : ℝ) - (k N : ℝ)) := by
    rw [one_lt_div hmaxpos]
    exact hmaxlt
  exact Real.log_pos hratio

lemma eventually_denseRN_nonneg {k : ℕ → ℕ} (hkN : ∀ N, k N ≤ N)
    (hkn : Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ denseRN k N :=
  (eventually_denseRN_pos hkN hkn).mono fun _ h => le_of_lt h

/-! ## Dense subsets and open perturbation neighbourhoods -/

/-- `G` is dense in `S` when `G ⊆ S` and every point of `S` lies in
the closure of `G`.  For `S = O_A` this is the paper's “dense in
`O_A`”. -/
def IsDenseSubset {α : Type*} [TopologicalSpace α] (G S : Set α) : Prop :=
  G ⊆ S ∧ S ⊆ closure G

/-- Every prescribed neighbourhood of zero in `C_b^∞(ℝ^6)` contains a
smaller open neighbourhood `W` such that `u + W ⊆ O_A`, for any
`u ∈ O_A`.  Thus the paper's “random perturbation whose distribution
can be supported in any prescribed neighbourhood of zero” can always be
taken inside `O_A - u`. -/
lemma exists_open_perturbation_neighbourhood {A : ℝ} {u : CbSmoothProfile}
    {V : Set CbSmoothProfile} (hu : u ∈ profileOA A)
    (hV : IsOpen V) (h0 : (0 : CbSmoothProfile) ∈ V) :
    ∃ W : Set CbSmoothProfile,
      IsOpen W ∧ (0 : CbSmoothProfile) ∈ W ∧ W ⊆ V ∧
        ∀ v ∈ W, u + v ∈ profileOA A := by
  have hcont : Continuous (fun v : CbSmoothProfile => u + v) :=
    continuous_const.add continuous_id
  have hpre : IsOpen ((fun v : CbSmoothProfile => u + v) ⁻¹' profileOA A) :=
    hcont.isOpen_preimage _ (isOpen_profileOA A)
  have hmem0 : (0 : CbSmoothProfile) ∈ ((fun v : CbSmoothProfile => u + v) ⁻¹' profileOA A) := by
    simpa using hu
  refine ⟨V ∩ ((fun v : CbSmoothProfile => u + v) ⁻¹' profileOA A),
    hV.inter hpre, ⟨h0, hmem0⟩, Set.inter_subset_left, ?_⟩
  intro v hv
  exact hv.2

/-! ## Marginal event probabilities `F_t^{(k)}` (TeX 2485–2489, 2793–2807) -/

/-- Measurability of `Λ_t^{(k)} = log(F_t^{(k)}/Q_t^{(k)})` in the
configuration variable.  This is the `k`-marginal analogue of
`fixedLogLikelihood_measurable`. -/
lemma fixedMarginalLogLikelihood_measurable {N : ℕ} (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) {k : ℕ} (hk : k ≤ N)
    (t : ℝ) : Measurable (fixedMarginalLogLikelihood choice S f hk t) := by
  unfold fixedMarginalLogLikelihood
  exact rnLogLikelihood_measurable _ _

/-- The probability `F_t^{(k)}{Λ_t^{(k)} ≤ x}` of TeX 2496/2503 at the
`k`-particle marginal.  Total for all `N, k`: when `k > N` (outside the
range of observation counts) the value is defined to be `0`. -/
noncomputable def denseMarginalEventProbability (choice : FixedQChoice) (N k : ℕ)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ :=
  if hk : k ≤ N then
    (marginalLaw S (f 0) t k hk).real
      {Z : Config k | fixedMarginalLogLikelihood choice S f hk t Z ≤ x}
  else 0

/-- The probability `F_t^{(k)}{Λ_t^{(k)} / r ≤ x}`.  The division by
`r` is Lean's total real division; for `r > 0` this is the event
`{Λ_t^{(k)} ≤ x * r}` (`denseMarginalRatioEventProbability_eq_of_pos`).
Whenever `r = 0`, the total division convention makes the expression
equal to `Λ/0 = 0`, so the set is `{0 ≤ x}`; the statement of
`corollary_dense` assumes `1 ≤ r_N` eventually. -/
noncomputable def denseMarginalRatioEventProbability (choice : FixedQChoice) (N k : ℕ)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (r t x : ℝ) : ℝ :=
  if hk : k ≤ N then
    (marginalLaw S (f 0) t k hk).real
      {Z : Config k | fixedMarginalLogLikelihood choice S f hk t Z / r ≤ x}
  else 0

lemma denseMarginalEventProbability_of_le {choice : FixedQChoice} {N k : ℕ}
    {S : ℝ → Config N → Config N} {f : ℝ → Phase → ℝ} (hk : k ≤ N) (t x : ℝ) :
    denseMarginalEventProbability choice N k S f t x =
      (marginalLaw S (f 0) t k hk).real
        {Z : Config k | fixedMarginalLogLikelihood choice S f hk t Z ≤ x} := by
  unfold denseMarginalEventProbability
  rw [dite_eq_left hk]

lemma denseMarginalRatioEventProbability_of_le {choice : FixedQChoice} {N k : ℕ}
    {S : ℝ → Config N → Config N} {f : ℝ → Phase → ℝ} (hk : k ≤ N)
    (r t x : ℝ) :
    denseMarginalRatioEventProbability choice N k S f r t x =
      (marginalLaw S (f 0) t k hk).real
        {Z : Config k | fixedMarginalLogLikelihood choice S f hk t Z / r ≤ x} := by
  unfold denseMarginalRatioEventProbability
  rw [dite_eq_left hk]

lemma denseMarginalEventProbability_nonneg (choice : FixedQChoice) (N k : ℕ)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t x : ℝ) :
    0 ≤ denseMarginalEventProbability choice N k S f t x := by
  unfold denseMarginalEventProbability
  split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

lemma denseMarginalRatioEventProbability_nonneg (choice : FixedQChoice) (N k : ℕ)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (r t x : ℝ) :
    0 ≤ denseMarginalRatioEventProbability choice N k S f r t x := by
  unfold denseMarginalRatioEventProbability
  split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

lemma denseMarginalRatioEventProbability_eq_of_pos {choice : FixedQChoice} {N k : ℕ}
    {S : ℝ → Config N → Config N} {f : ℝ → Phase → ℝ} {r t x : ℝ}
    (hr : 0 < r) :
    denseMarginalRatioEventProbability choice N k S f r t x =
      denseMarginalEventProbability choice N k S f t (x * r) := by
  unfold denseMarginalRatioEventProbability denseMarginalEventProbability
  by_cases hk : k ≤ N
  · rw [dite_eq_left hk, dite_eq_left hk]
    congr 1
    ext Z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      rwa [div_le_iff₀ hr] at h
    · intro h
      rwa [div_le_iff₀ hr]
  · rw [dite_eq_right hk, dite_eq_right hk]

lemma measurableSet_denseMarginalRatioEvent {choice : FixedQChoice} {N k : ℕ}
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (hk : k ≤ N)
    (r t x : ℝ) :
    MeasurableSet {Z : Config k | fixedMarginalLogLikelihood choice S f hk t Z / r ≤ x} :=
  measurableSet_le ((fixedMarginalLogLikelihood_measurable choice S f hk t).div_const r)
    measurable_const

lemma measurableSet_denseMarginalEvent {choice : FixedQChoice} {N k : ℕ}
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (hk : k ≤ N)
    (t x : ℝ) :
    MeasurableSet {Z : Config k | fixedMarginalLogLikelihood choice S f hk t Z ≤ x} :=
  measurableSet_le (fixedMarginalLogLikelihood_measurable choice S f hk t) measurable_const

lemma isProbabilityMeasure_marginalLaw {N k : ℕ} (hk : k ≤ N)
    (S : ℝ → Config N → Config N) (fin : Phase → ℝ) (t : ℝ)
    [IsProbabilityMeasure (particleLaw S fin t)] :
    IsProbabilityMeasure (marginalLaw S fin t k hk) := by
  unfold marginalLaw firstKMarginal
  infer_instance

lemma denseMarginalEventProbability_le_one {choice : FixedQChoice} {N k : ℕ}
    {S : ℝ → Config N → Config N} {f : ℝ → Phase → ℝ} (hk : k ≤ N)
    (t x : ℝ) [IsProbabilityMeasure (marginalLaw S (f 0) t k hk)] :
    denseMarginalEventProbability choice N k S f t x ≤ 1 := by
  rw [denseMarginalEventProbability_of_le hk]
  have hle : marginalLaw S (f 0) t k hk
      {Z : Config k | fixedMarginalLogLikelihood choice S f hk t Z ≤ x} ≤
      marginalLaw S (f 0) t k hk Set.univ := measure_mono (Set.subset_univ _)
  have hfin : marginalLaw S (f 0) t k hk Set.univ ≠ ⊤ := by
    rw [measure_univ]; simp
  calc (marginalLaw S (f 0) t k hk
        {Z : Config k | fixedMarginalLogLikelihood choice S f hk t Z ≤ x}).toReal
      ≤ (marginalLaw S (f 0) t k hk Set.univ).toReal :=
        ENNReal.toReal_mono hfin hle
    _ = (1 : ℝ≥0∞).toReal := by rw [measure_univ]
    _ = 1 := by simp

lemma denseMarginalRatioEventProbability_le_one {choice : FixedQChoice} {N k : ℕ}
    {S : ℝ → Config N → Config N} {f : ℝ → Phase → ℝ} (hk : k ≤ N)
    (r t x : ℝ) [IsProbabilityMeasure (marginalLaw S (f 0) t k hk)] :
    denseMarginalRatioEventProbability choice N k S f r t x ≤ 1 := by
  rw [denseMarginalRatioEventProbability_of_le hk]
  have hle : marginalLaw S (f 0) t k hk
      {Z : Config k | fixedMarginalLogLikelihood choice S f hk t Z / r ≤ x} ≤
      marginalLaw S (f 0) t k hk Set.univ := measure_mono (Set.subset_univ _)
  have hfin : marginalLaw S (f 0) t k hk Set.univ ≠ ⊤ := by
    rw [measure_univ]; simp
  calc (marginalLaw S (f 0) t k hk
        {Z : Config k | fixedMarginalLogLikelihood choice S f hk t Z / r ≤ x}).toReal
      ≤ (marginalLaw S (f 0) t k hk Set.univ).toReal :=
        ENNReal.toReal_mono hfin hle
    _ = (1 : ℝ≥0∞).toReal := by rw [measure_univ]
    _ = 1 := by simp

/-! ## Convergence to `+∞` in `F_t^{(k)}`-probability (TeX 2798–2802) -/

/-- For a datum family `X`, profile index `u`, subsequence `φ` and time
`t`, the likelihood ratios `Λ_t^{(k_{φ(j)})}/r_{φ(j)}` tend to `+∞` in
`F_t^{(k_{φ(j)})}`-probability along `φ`, simultaneously for both
reference choices and against every real threshold.

Concretely, for every `choice : FixedQChoice` and every `x : ℝ`,
`F_t^{(k_{φ(j)})}{Λ_t^{(k_{φ(j)})}/r_{φ(j)} ≤ x} → 0` as `j → ∞`.
This is the standard equivalent form of convergence to `+∞` in
probability (`∀ x : ℝ`, not only `x > 0`; the two agree because the
events are monotone in `x`). -/
def denseTendsToInfinityInProbability
    (k : ℕ → ℕ) (r : ℕ → ℝ)
    (X : CbSmoothProfile → FixedDatumRaw) (u : CbSmoothProfile)
    (φ : ℕ → ℕ) (t : ℝ) : Prop :=
  ∀ choice : FixedQChoice, ∀ x : ℝ,
    Tendsto (fun j : ℕ =>
      denseMarginalRatioEventProbability choice (φ j) (k (φ j))
        (fixedDatumFlows (X u) (φ j)) (fixedDatumProfile (X u))
        (r (φ j)) t x) atTop (𝓝 0)

/-- The conclusion of `cor:dense` for a single profile `u`: there is a
strictly increasing subsequence `φ` along which
`Λ_t^{(k_{φ(j)})}/r_{φ(j)} → +∞` in `F_t^{(k_{φ(j)})}`-probability,
for both reference choices, simultaneously for every `t ∈ D` and for
Lebesgue-almost every `t ∈ (0, T]` (measure `volume` restricted to
`(0, T]`). -/
def CorDenseSubsequenceProperty
    (T : ℝ) (k : ℕ → ℕ) (r : ℕ → ℝ) (D : Set ℝ)
    (X : CbSmoothProfile → FixedDatumRaw) (u : CbSmoothProfile) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    (∀ t ∈ D, denseTendsToInfinityInProbability k r X u φ t) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      denseTendsToInfinityInProbability k r X u φ t)

/-- The dense-`G_δ` assertion of `cor:dense`: the set of profiles in
`O_A` with the subsequence property contains a dense `G_δ` of `O_A`.
“Dense `G_δ` of `O_A`” is expressed as `IsGδ G` together with
`IsDenseSubset G (profileOA A)`; since `profileOA A` is open, this is
equivalent to `G` being a countable intersection of relatively open
subsets of `O_A` dense in `O_A`. -/
def CorDenseDenseGdelta
    (T : ℝ) (k : ℕ → ℕ) (r : ℕ → ℝ) (D : Set ℝ)
    (X : CbSmoothProfile → FixedDatumRaw) (A : ℝ) : Prop :=
  ∃ G : Set CbSmoothProfile,
    IsGδ G ∧ IsDenseSubset G (profileOA A) ∧
      ∀ u ∈ G, CorDenseSubsequenceProperty T k r D X u

/-- The random-perturbation assertion of `cor:dense`.

Interpretation of the paper's sentence “The same holds almost surely
after adding to any given `u ∈ O_A` a random perturbation whose
distribution can be supported in any prescribed neighbourhood of
zero”: for every `u ∈ O_A` and every prescribed open neighbourhood
`V₀` of `0` in `C_b^∞(ℝ^6)`, there is an open neighbourhood `V ⊆ V₀`
of `0` such that `u + V ⊆ O_{A+1}` (so that the datum family `X` is
smooth there) and a probability measure `ν` on `C_b^∞(ℝ^6)` supported
in `V` for which `ν`-almost every perturbation `v` satisfies the
subsequence property for `u + v`.

This is the literal existential reading of “a random perturbation whose
distribution can be supported in any prescribed neighbourhood of
zero”; it is not a claim for every measure supported in `V₀` (a Dirac
mass at `0` when `u ∉ G` would fail).  See `REPORT.md` for the
statement-difference analysis. -/
def CorDenseRandomPerturbation
    (T : ℝ) (k : ℕ → ℕ) (r : ℕ → ℝ) (D : Set ℝ)
    (X : CbSmoothProfile → FixedDatumRaw) (A : ℝ) : Prop :=
  ∀ u ∈ profileOA A, ∀ V₀ : Set CbSmoothProfile,
    IsOpen V₀ → (0 : CbSmoothProfile) ∈ V₀ →
      ∃ V : Set CbSmoothProfile,
        IsOpen V ∧ (0 : CbSmoothProfile) ∈ V ∧ V ⊆ V₀ ∧
        (∀ v ∈ V, u + v ∈ profileOA (A + 1)) ∧
        ∃ ν : Measure CbSmoothProfile,
          IsProbabilityMeasure ν ∧
          (∀ᵐ v ∂ν, v ∈ V) ∧
          (∀ᵐ v ∂ν, CorDenseSubsequenceProperty T k r D X (u + v))

/-! ## Headline statement of `cor:dense` (TeX 2793–2807) -/

/-- **OPEN analytic node — B17 headline** (`cor:dense`, TeX 2793–2807,
proof TeX 2809–2888).

For every `A > 0` there is `T_A > 0` such that, for every sequence
`k_N` with `k_N ≤ N` and `k_N/N → 1`, every sequence `r_N` with
`1 ≤ r_N` eventually and `r_N = o(R_N)` where
`R_N = log(N / max(1, N - k_N))`, every countable set `D` dense in
`(0, T_A]`, and every family `X` of smooth data of Theorem 14 whose
initial density at the profile `u ∈ O_{A+1}` is
`f₀^u = Z_u⁻¹ exp(-⟨z⟩ + u(z))` and which is smooth on
`O_{A+1}`:

* there is a dense `G_δ` set `G ⊆ O_A` such that every `u ∈ G` has a
  subsequence `φ` along which `Λ_t^{(k_{φ(j)})}/r_{φ(j)} → +∞` in
  `F_t^{(k_{φ(j)})}`-probability, simultaneously for both reference
  laws `Q_t` (`FixedQChoice`), for every `t ∈ D` and for
  Lebesgue-almost every `t ∈ (0, T_A]`;
* for every `u ∈ O_A` and every prescribed neighbourhood `V₀` of zero
  there is a probability distribution of a random perturbation,
  supported in an arbitrarily small open `V ⊆ V₀` keeping `u + V`
  inside `O_{A+1}`, such that almost surely the perturbed profile
  `u + v` has the subsequence property (TeX 2804–2807).

The paper's datum at each `u` is the classical Vlasov solution together
with its Newton flows.  As in `theorem_fixed` (B14) and the standing
universal-quantification convention, the Lean statement quantifies
universally over every compatible family `X` rather than choosing one.
The existence of such a family `X` on `O_{A+1}` is the uniform
short-time Vlasov/flow existence used in the proof (open at the level of
Phase 3, not assumed as a hypothesis of the paper).
-/
theorem corollary_dense :
    ∀ A : ℝ, 0 < A →
      ∃ T_A : ℝ, 0 < T_A ∧
        ∀ (k : ℕ → ℕ) (r : ℕ → ℝ),
          (∀ N : ℕ, k N ≤ N) →
          Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1) →
          (∀ᶠ N : ℕ in atTop, 1 ≤ r N) →
          Tendsto (fun N : ℕ => r N / denseRN k N) atTop (𝓝 0) →
          ∀ (D : Set ℝ),
            IsDenseSubset D (Set.Ioc (0 : ℝ) T_A) →
            D.Countable →
            ∀ (X : CbSmoothProfile → FixedDatumRaw),
              (∀ u ∈ profileOA (A + 1),
                fixedDatumInitial (X u) = normalizedExpDensity u) →
              (∀ u ∈ profileOA (A + 1), IsSmoothFixedDatum T_A (X u)) →
                CorDenseDenseGdelta T_A k r D X A ∧
                CorDenseRandomPerturbation T_A k r D X A := by
  sorry

/-- The Gaussian-polynomial domination used to integrate the exponential
profile weight: `exp(-⟨z⟩)` is bounded by a constant times
`(1 + ‖w‖)^{-8}` on `WNormE = WithLp 2 (Pos × Pos)`, which is integrable
in dimension `6 < 8`. -/
lemma exp_neg_japaneseBracket_le (w : WNormE) :
    Real.exp (-(japaneseBracket (WithLp.ofLp w))) ≤
      ((Nat.factorial 8 : ℝ) * 16) * (1 + ‖w‖) ^ (-(8 : ℝ)) := by
  set r : ℝ := ‖w‖ with hrdef
  have hr0 : 0 ≤ r := norm_nonneg w
  have hbr : japaneseBracket (WithLp.ofLp w) = Real.sqrt (1 + r ^ 2) := by
    unfold japaneseBracket
    rw [phaseNormSq_ofLp]
  rw [hbr]
  have hlower : (1 + r) / Real.sqrt 2 ≤ Real.sqrt (1 + r ^ 2) := by
    have h := one_add_norm_le_sqrt_two_mul_sqrt (E := WNormE) w
    have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_iff₀ hsq2]
    linarith
  have hexp_le : Real.exp (-(Real.sqrt (1 + r ^ 2))) ≤
      Real.exp (-((1 + r) / Real.sqrt 2)) := by
    apply Real.exp_le_exp.mpr
    linarith
  set x : ℝ := (1 + r) / Real.sqrt 2 with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hpow := Real.pow_div_factorial_le_exp x hx0 8
  have hfact : (0 : ℝ) < (Nat.factorial 8 : ℝ) := by positivity
  have hx8 : x ^ (8 : ℕ) = (1 + r) ^ (8 : ℕ) / 16 := by
    rw [hxdef, div_pow]
    have hsqrt2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2pow : (Real.sqrt 2) ^ (8 : ℕ) = 16 := by
      calc (Real.sqrt 2) ^ (8 : ℕ) = ((Real.sqrt 2) ^ 2) ^ 4 := by ring
        _ = 2 ^ 4 := by rw [hsqrt2sq]
        _ = 16 := by norm_num
    rw [hsqrt2pow]
  rw [hx8] at hpow
  have hr8pos : 0 < (1 + r) ^ (8 : ℕ) := by positivity
  have hupper : Real.exp (-x) ≤ ((Nat.factorial 8 : ℝ) * 16) *
      ((1 + r) ^ (8 : ℕ))⁻¹ := by
    have hpos : 0 < ((1 + r) ^ (8 : ℕ) / 16) / (Nat.factorial 8 : ℝ) := by positivity
    have hinv : (Real.exp x)⁻¹ ≤ (((1 + r) ^ (8 : ℕ) / 16) / (Nat.factorial 8 : ℝ))⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos x) hpos).mpr hpow
    have hsimp : (((1 + r) ^ (8 : ℕ) / 16) / (Nat.factorial 8 : ℝ))⁻¹ =
        ((Nat.factorial 8 : ℝ) * 16) * ((1 + r) ^ (8 : ℕ))⁻¹ := by
      field_simp [hfact.ne', hr8pos.ne']
    rw [hsimp] at hinv
    simpa [Real.exp_neg] using hinv
  have hrw : (1 + r) ^ (-(8 : ℝ)) = ((1 + r) ^ (8 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  calc Real.exp (-(Real.sqrt (1 + r ^ 2)))
      ≤ Real.exp (-x) := hexp_le
    _ ≤ ((Nat.factorial 8 : ℝ) * 16) * ((1 + r) ^ (8 : ℕ))⁻¹ := hupper
    _ = ((Nat.factorial 8 : ℝ) * 16) * (1 + r) ^ (-(8 : ℝ)) := by rw [hrw]

/-- `exp(-⟨z⟩)` is integrable on `Phase = ℝ^6`. -/
lemma integrable_exp_neg_japaneseBracket :
    Integrable (fun z : Phase => Real.exp (-(japaneseBracket z)))
      (volume : Measure Phase) := by
  have hmp := WithLp.volume_preserving_ofLp Pos Pos
  have hEmb : MeasurableEmbedding (WithLp.ofLp : WNormE → Phase) :=
    (WithLp.prod_continuous_ofLp (p := 2) (α := Pos) (β := Pos)).measurableEmbedding
      (WithLp.ofLp_injective 2)
  have hpoly : Integrable (fun w : WNormE => (1 + ‖w‖) ^ (-(8 : ℝ)))
      (volume : Measure WNormE) :=
    integrable_one_add_norm (μ := (volume : Measure WNormE))
      (by rw [WNormE_finrank]; norm_num)
  have hcont : Continuous (fun w : WNormE =>
      Real.exp (-(japaneseBracket (WithLp.ofLp w)))) := by
    apply Real.continuous_exp.comp
    apply continuous_neg.comp
    apply japaneseBracket_continuous.comp
    exact WithLp.prod_continuous_ofLp (p := 2) (α := Pos) (β := Pos)
  have hdom : Integrable (fun w : WNormE =>
      Real.exp (-(japaneseBracket (WithLp.ofLp w)))) (volume : Measure WNormE) := by
    refine (hpoly.const_mul ((Nat.factorial 8 : ℝ) * 16)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_neg_japaneseBracket_le w
  exact (hmp.integrable_comp_emb hEmb).mp hdom

/-- For every `C^∞` bounded-derivative profile `u`, the exponential
`exp(-⟨z⟩ + u(z))` is integrable on `Phase`. -/
lemma integrable_exp_neg_japaneseBracket_add (u : CbSmoothProfile) :
    Integrable (fun z : Phase =>
      Real.exp (-(japaneseBracket z) + (u : Phase → ℝ) z))
      (volume : Measure Phase) := by
  obtain ⟨C, _hC0, hC⟩ := u.2.2 0
  have hbound : ∀ z : Phase, (u : Phase → ℝ) z ≤ C := by
    intro z
    have h := hC z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hdom : Integrable (fun z : Phase =>
      Real.exp C * Real.exp (-(japaneseBracket z))) (volume : Measure Phase) :=
    integrable_exp_neg_japaneseBracket.const_mul (Real.exp C)
  have hcont : Continuous (fun z : Phase =>
      Real.exp (-(japaneseBracket z) + (u : Phase → ℝ) z)) := by
    apply Real.continuous_exp.comp
    exact (continuous_neg.comp japaneseBracket_continuous).add u.2.1.continuous
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [hbound z]

/-- `Z_u = ∫ exp(-⟨z⟩ + u(z)) dz` is strictly positive for every
`C_b^∞` profile `u`. -/
lemma expPartition_pos (u : CbSmoothProfile) : 0 < expPartition u := by
  unfold expPartition
  exact MeasureTheory.integral_exp_pos (integrable_exp_neg_japaneseBracket_add u)

/-- The density `f₀^u = Z_u⁻¹ exp(-⟨z⟩ + u(z))` is strictly positive. -/
lemma normalizedExpDensity_pos (u : CbSmoothProfile) (z : Phase) :
    0 < normalizedExpDensity u z := by
  unfold normalizedExpDensity
  exact mul_pos (inv_pos.mpr (expPartition_pos u)) (Real.exp_pos _)

lemma normalizedExpDensity_integrable (u : CbSmoothProfile) :
    Integrable (normalizedExpDensity u) (volume : Measure Phase) := by
  unfold normalizedExpDensity
  exact (integrable_exp_neg_japaneseBracket_add u).const_mul (expPartition u)⁻¹

lemma normalizedExpDensity_integral_eq_one (u : CbSmoothProfile) :
    (∫ z : Phase, normalizedExpDensity u z ∂(volume : Measure Phase)) = 1 := by
  unfold normalizedExpDensity expPartition
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (ne_of_gt (expPartition_pos u))

/-- `normalizedExpDensity u` is a positive probability density on
`Phase` (TeX 2788–2790) for every `u : C_b^∞(ℝ^6)`: positivity,
integrability and total mass one. -/
lemma normalizedExpDensity_probability_density (u : CbSmoothProfile) :
    (∀ z : Phase, 0 < normalizedExpDensity u z) ∧
      Integrable (normalizedExpDensity u) (volume : Measure Phase) ∧
      (∫ z : Phase, normalizedExpDensity u z ∂(volume : Measure Phase)) = 1 :=
  ⟨normalizedExpDensity_pos u, normalizedExpDensity_integrable u,
    normalizedExpDensity_integral_eq_one u⟩

/-! ## Non-vacuity and edge-case lemmas for the scale hypotheses -/

/-- For `k_N = N`, the scale `R_N = log(N / max(1, N - N)) = log N`
for every `N`, including `N = 0` (where `Real.log 0 = 0`). -/
lemma denseRN_id (N : ℕ) : denseRN id N = Real.log (N : ℝ) := by
  unfold denseRN
  simp

/-- The scale hypotheses of `cor:dense` are satisfiable: take
`k_N = N` and `r_N = 1`.  Then `k_N ≤ N`, `k_N/N → 1`,
`1 ≤ r_N` and `r_N = 1 = o(log N) = o(R_N)`. -/
lemma exists_scale_sequences :
    ∃ (k : ℕ → ℕ) (r : ℕ → ℝ),
      (∀ N : ℕ, k N ≤ N) ∧
      Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1) ∧
      (∀ᶠ N : ℕ in atTop, 1 ≤ r N) ∧
      Tendsto (fun N : ℕ => r N / denseRN k N) atTop (𝓝 0) := by
  refine ⟨id, fun _ => 1, fun N => le_rfl, ?_, ?_, ?_⟩
  · have hev : ∀ᶠ N : ℕ in atTop, ((id N : ℕ) : ℝ) / (N : ℝ) = 1 := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (N : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hN))
      exact div_self hNpos
    exact (tendsto_const_nhds (x := (1 : ℝ))).congr' (hev.mono fun _ h => h.symm)
  · exact Eventually.of_forall fun N => by norm_num
  · have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹) atTop (𝓝 0) :=
      hlog.inv_tendsto_atTop
    have hev : ∀ᶠ N : ℕ in atTop,
        (1 : ℝ) / denseRN id N = (Real.log (N : ℝ))⁻¹ := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hlogpos : 0 < Real.log (N : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      rw [denseRN_id, one_div]
    exact hinv.congr' (hev.mono fun _ h => h.symm)

/-- At `r = 0` the total division convention in
`denseMarginalRatioEventProbability` makes the event `{Λ / 0 ≤ x}`
equal to `{0 ≤ x}`, so its probability is `1` for `x ≥ 0` and `0`
otherwise.  This records the `r_N = 0` convention at `N = 0` or `1`
should be used in `cor:dense` with `1 ≤ r_N` eventual. -/
lemma denseMarginalRatioEventProbability_zero {choice : FixedQChoice} {N k : ℕ}
    {S : ℝ → Config N → Config N} {f : ℝ → Phase → ℝ} (hk : k ≤ N) (t x : ℝ)
    [IsProbabilityMeasure (marginalLaw S (f 0) t k hk)] :
    denseMarginalRatioEventProbability choice N k S f 0 t x =
      if 0 ≤ x then 1 else 0 := by
  rw [denseMarginalRatioEventProbability_of_le hk]
  by_cases hx : 0 ≤ x
  · have hset : {Z : Config k |
        fixedMarginalLogLikelihood choice S f hk t Z / (0 : ℝ) ≤ x} = Set.univ := by
      ext Z
      simp [hx]
    rw [hset]
    have hreal : (marginalLaw S (f 0) t k hk).real Set.univ = 1 := by
      rw [Measure.real, measure_univ]
      simp
    rw [hreal, ite_eq_left hx]
  · have hset : {Z : Config k |
        fixedMarginalLogLikelihood choice S f hk t Z / (0 : ℝ) ≤ x} = ∅ := by
      ext Z
      simp [hx]
    rw [hset, measureReal_empty, ite_eq_right hx]

/-- When `k > N`, the total convention in
`denseMarginalEventProbability` and
`denseMarginalRatioEventProbability` returns `0`. -/
lemma denseMarginalEventProbability_of_gt {choice : FixedQChoice} {N k : ℕ}
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (hk : N < k) (t x : ℝ) :
    denseMarginalEventProbability choice N k S f t x = 0 := by
  unfold denseMarginalEventProbability
  rw [dite_eq_right (not_le.mpr hk)]

lemma denseMarginalRatioEventProbability_of_gt {choice : FixedQChoice} {N k : ℕ}
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (hk : N < k)
    (r t x : ℝ) :
    denseMarginalRatioEventProbability choice N k S f r t x = 0 := by
  unfold denseMarginalRatioEventProbability
  rw [dite_eq_right (not_le.mpr hk)]

/-- At full observation (`k = N`), the marginal event probability of
this module coincides with the full-law `fixedEventProbability` of
`Fixed.lean` (B14). -/
lemma denseMarginalEventProbability_self {choice : FixedQChoice} {N : ℕ}
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t x : ℝ) :
    denseMarginalEventProbability choice N N S f t x =
      fixedEventProbability N choice S f t x := by
  rw [denseMarginalEventProbability_of_le le_rfl]
  unfold fixedEventProbability
  rw [marginalLaw_self S (f 0) t,
    fixedMarginalLogLikelihood_self choice S f t]

/-- Ratio-event version at `k = N`. -/
lemma denseMarginalRatioEventProbability_self {choice : FixedQChoice} {N : ℕ}
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (r t x : ℝ) :
    denseMarginalRatioEventProbability choice N N S f r t x =
      (particleLaw S (f 0) t).real
        {Z : Config N | fixedLogLikelihood N choice S f t Z / r ≤ x} := by
  rw [denseMarginalRatioEventProbability_of_le le_rfl]
  rw [marginalLaw_self S (f 0) t,
    fixedMarginalLogLikelihood_self choice S f t]

/-- In the existential reading of the random-perturbation clause, the
random-perturbation assertion follows from the dense-`G_δ` assertion:
given a dense `G_δ` `G ⊆ O_A` of good profiles, for any `u ∈ O_A` and
any prescribed neighbourhood `V₀` of zero, any point of `G` inside a
smaller neighbourhood `u + W ⊆ O_A` gives a Dirac probability measure
supported in `W` for which the good property holds almost surely.
Thus no additional analytic content is hidden in choosing the
distribution of the perturbation. -/
lemma CorDenseRandomPerturbation_of_denseGdelta
    {T : ℝ} {k : ℕ → ℕ} {r : ℕ → ℝ} {D : Set ℝ}
    {X : CbSmoothProfile → FixedDatumRaw} {A : ℝ}
    (hG : CorDenseDenseGdelta T k r D X A) :
    CorDenseRandomPerturbation T k r D X A := by
  rcases hG with ⟨G, _hGδ, hDense, hgood⟩
  intro u hu V₀ hV₀ h0V₀
  obtain ⟨W, hWopen, h0W, hWV₀, hWsub⟩ :=
    exists_open_perturbation_neighbourhood (A := A) hu hV₀ h0V₀
  have htrans_open : IsOpen ((fun v : CbSmoothProfile => u + v) '' W) :=
    (Homeomorph.addLeft u).isOpenMap W hWopen
  have hu_mem : u ∈ closure G := by
    have hAu : u ∈ profileOA A := hu
    exact hDense.2 hAu
  have hu_in_image : u ∈ (fun v : CbSmoothProfile => u + v) '' W := by
    refine ⟨0, h0W, ?_⟩
    simp
  obtain ⟨x, hximg, hxG⟩ :=
    (mem_closure_iff.mp hu_mem) _ htrans_open hu_in_image
  rcases hximg with ⟨v, hvW, rfl⟩
  refine ⟨W, hWopen, h0W, hWV₀, ?_, ?_⟩
  · intro w hw
    exact profileBall_mono (by linarith : A ≤ A + 1) (hWsub w hw)
  · refine ⟨Measure.dirac v, inferInstance, ?_, ?_⟩
    · -- support in W
      have hmeas : MeasurableSet {w : CbSmoothProfile | w ∈ W} := hWopen.measurableSet
      rw [ae_dirac_iff hmeas]
      exact hvW
    · -- almost sure good property
      have hgoodv : CorDenseSubsequenceProperty T k r D X (u + v) := hgood (u + v) hxG
      simpa using hgoodv

lemma isProbabilityMeasure_oneParticleMeasure_normalizedExpDensity (u : CbSmoothProfile) :
    IsProbabilityMeasure (oneParticleMeasure (normalizedExpDensity u)) :=
  isProbabilityMeasure_oneParticleMeasure (normalizedExpDensity_integrable u)
    (fun z => le_of_lt (normalizedExpDensity_pos u z))
    (normalizedExpDensity_integral_eq_one u)

/-- For a smooth datum at horizon `T`, the `k`-particle marginal of the
particle law is a probability measure for every `k ≤ N` and every time
`t` (no time restriction is needed for the marginal law itself). -/
lemma marginalLaw_isProbability_of_smoothFixedDatum {T : ℝ} {x₀ : FixedDatumRaw}
    (hx : IsSmoothFixedDatum T x₀) {N k : ℕ} (hk : k ≤ N) (t : ℝ) :
    IsProbabilityMeasure
      (marginalLaw (fixedDatumFlows x₀ N) (fixedDatumProfile x₀ 0) t k hk) := by
  have hcore : FixedDatumCore T x₀ := hx.toFixedDatumCore
  have hprob : IsProbabilityMeasure
      (particleLaw (fixedDatumFlows x₀ N) (fixedDatumProfile x₀ 0) t) :=
    hcore.particleLaw_isProbability_profile N t
  exact isProbabilityMeasure_marginalLaw hk (fixedDatumFlows x₀ N)
    (fixedDatumProfile x₀ 0) t

/-- The marginal event probabilities attached to a smooth datum are
bounded by `1`. -/
lemma denseMarginalEventProbability_le_one_of_smoothFixedDatum {T : ℝ}
    {x₀ : FixedDatumRaw} (hx : IsSmoothFixedDatum T x₀)
    {choice : FixedQChoice} {N k : ℕ} (hk : k ≤ N) (t x : ℝ) :
    denseMarginalEventProbability choice N k (fixedDatumFlows x₀ N)
      (fixedDatumProfile x₀) t x ≤ 1 := by
  haveI hprob : IsProbabilityMeasure
      (marginalLaw (fixedDatumFlows x₀ N) (fixedDatumProfile x₀ 0) t k hk) :=
    marginalLaw_isProbability_of_smoothFixedDatum hx hk t
  exact denseMarginalEventProbability_le_one (S := fixedDatumFlows x₀ N)
    (f := fixedDatumProfile x₀) hk t x

/-- The compatibility condition `fixedDatumInitial (X u) = f₀^u`
implies `fixedDatumProfile (X u) 0 = f₀^u` for a smooth datum. -/
lemma fixedDatumProfile_zero_eq_normalizedExpDensity {T : ℝ} {x₀ : FixedDatumRaw}
    {u : CbSmoothProfile}
    (hsmooth : IsSmoothFixedDatum T x₀)
    (hinit : fixedDatumInitial x₀ = normalizedExpDensity u) :
    fixedDatumProfile x₀ 0 = normalizedExpDensity u := by
  rw [hsmooth.toFixedDatumCore.initial_eq, hinit]

/-- There exists a countable subset of `(0, T]` dense in `(0, T]` (for
example `ℚ ∩ (0, T]`), so the hypothesis on `D` in `cor:dense` is not
vacuous for `T > 0`. -/
lemma exists_countable_dense_subset_Ioc (T : ℝ) :
    ∃ D : Set ℝ, D.Countable ∧ IsDenseSubset D (Set.Ioc (0 : ℝ) T) := by
  let D : Set ℝ := Set.Ioc (0 : ℝ) T ∩ Set.range (fun q : ℚ => (q : ℝ))
  refine ⟨D, ?_, ?_⟩
  · exact (Set.countable_range (fun q : ℚ => (q : ℝ))).mono fun x hx => hx.2
  · refine ⟨fun x hx => hx.1, ?_⟩
    intro x hx
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    have hx0 : 0 < x := hx.1
    have hxT : x ≤ T := hx.2
    by_cases hxTlt : x < T
    · let ε : ℝ := min (min δ (x / 2)) ((T - x) / 2)
      have hεpos : 0 < ε := by
        apply lt_min
        · apply lt_min hδpos (by linarith)
        · linarith
      let I : Set ℝ := Set.Ioo (x - ε) (x + ε)
      have hIopen : IsOpen I := isOpen_Ioo
      have hIne : I.Nonempty := ⟨x, by constructor <;> linarith⟩
      obtain ⟨q, hqI⟩ :=
        (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hIopen hIne
      have hq_ball : (q : ℝ) ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        have hεδ : ε ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
        have hqx : |(q : ℝ) - x| < ε := by
          rw [abs_lt]
          constructor <;> linarith [hqI.1, hqI.2]
        linarith
      have hq_mem : (q : ℝ) ∈ Set.Ioc (0 : ℝ) T := by
        constructor
        · have hεx : ε ≤ x / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith [hqI.1]
        · have hεT : ε ≤ (T - x) / 2 := le_trans (min_le_right _ _) (le_refl _)
          linarith [hqI.2]
      exact ⟨(q : ℝ), hball hq_ball, hq_mem, ⟨q, rfl⟩⟩
    · have hxeq : x = T := le_antisymm hxT (le_of_not_gt hxTlt)
      let ε : ℝ := min δ (x / 2)
      have hεpos : 0 < ε := lt_min hδpos (by linarith)
      let I : Set ℝ := Set.Ioo (x - ε) x
      have hIopen : IsOpen I := isOpen_Ioo
      have hIne : I.Nonempty := by
        refine ⟨x - ε / 2, ⟨?_, ?_⟩⟩ <;> linarith
      obtain ⟨q, hqI⟩ :=
        (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hIopen hIne
      have hq_ball : (q : ℝ) ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        have hεδ : ε ≤ δ := min_le_left _ _
        have hqx : |(q : ℝ) - x| < ε := by
          rw [abs_lt]
          constructor <;> linarith [hqI.1, hqI.2]
        linarith
      have hq_mem : (q : ℝ) ∈ Set.Ioc (0 : ℝ) T := by
        constructor
        · have hεx : ε ≤ x / 2 := min_le_right _ _
          linarith [hqI.1]
        · rw [← hxeq]
          linarith [hqI.2]
      exact ⟨(q : ℝ), hball hq_ball, hq_mem, ⟨q, rfl⟩⟩

/-- The condition `r_N / R_N → 0` used in `corollary_dense` is exactly
Mathlib's little-o `r =o[atTop] R` for the scale `R_N = denseRN k N`,
under `k_N ≤ N` and `k_N/N → 1` (which make `R_N > 0` eventually). -/
lemma denseRN_littleO_iff {k : ℕ → ℕ} {r : ℕ → ℝ}
    (hkN : ∀ N : ℕ, k N ≤ N)
    (hkn : Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1)) :
    ((fun N : ℕ => r N) =o[atTop] (fun N : ℕ => denseRN k N)) ↔
      Tendsto (fun N : ℕ => r N / denseRN k N) atTop (𝓝 0) := by
  have hpos := eventually_denseRN_pos hkN hkn
  have hgf : ∀ᶠ x : ℕ in atTop, denseRN k x = 0 → r x = 0 := by
    filter_upwards [hpos] with x hx h0
    exact absurd h0 (ne_of_gt hx)
  exact Asymptotics.isLittleO_iff_tendsto' hgf

end RieszChaos

module

public import Mathlib

/-!
# Shared concentration, Gaussian-tail and dyadic Borel--Cantelli interfaces

This module is a standalone, reusable support library for the `B12`--`B15`
part of `Coulomb-subcritical-rev1.tex` (Section 6 `sec:loss`, lines 2272--2471,
and Section 7 `sec:information`, lines 2472--2985).  It does not state any of
the paper's headline theorems; it collects the generic measure-theoretic and
probabilistic estimates that the fixed-time, posterior and path-loss
arguments share:

* `logNWeight N = log N / log (2 + log N)` (the `L_N` of TeX 2497), with
  `logNWeight 0 = logNWeight 1 = 0`, positivity at `N ≥ 2`, a lower bound of
  order `√j` along `N = 2^j`, summability of `exp (-c * logNWeight (2^j))`
  for every `c > 0`, and the resulting first Borel--Cantelli consequence
  (`ae_eventually_notMem_of_dyadic_bound`, TeX 2683--2688 and 2760--2762).
* A Hoeffding inequality for finite sums of independent bounded real random
  variables including the degenerate empty-sum and zero-variance cases.
* Sub-Gaussian two-sided tails for a finite family of coordinates (the
  good-point union bound at TeX 2583--2597).
* Gaussian-tail bounds for `gaussianReal μ v`, in particular the standard
  normal upper and lower tails and the standard normal distribution function
  `standardNormalCDF x = cdf (gaussianReal 0 1) x` with its limits
  (usable for the normal tails and the `λ = ∞` extension in `theo:pathloss`,
  TeX 2294--2313, and for `lem:posterior`).
* A one-dimensional `C^3` Taylor quadratic/cube remainder with the explicit
  constant `1/6` (TeX 2599--2627).
* The likelihood-to-affinity comparison
  `P{g ≤ c} ≤ exp(c/2) * ∫ exp(g/2) dQ` for `P = Q.withDensity (exp g)`
  (the `F_t{Λ_t ≤ x} ≤ e^{x/2} A(F_t,Q_t)` step at TeX 2761), together with
  the named Hellinger affinity `hellingerAffinity μ ν = ∫ √(dμ/dν) dν` and
  its automatic `ν`-integrability for finite measures.

Degenerate cases are built into the statements: `N = 0` and `N = 1` give
`logNWeight = 0`, `Finset.range 0` and the empty `Finset` are allowed,
`v = 0` is covered by the Gaussian tail formula with Lean's real division
convention, `C = 0` is allowed in the Borel--Cantelli bound, and the Bochner
integral in the affinity lemma carries an explicit `Integrable` hypothesis so
that its junk value is never used.

Every declaration here is proved without `sorry`, uses only standard axioms
`[propext, Classical.choice, Quot.sound]`, and is independent of the
`CoulombCutoff` package and of the `Short`/`Long` parts of the repository.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace RieszChaos.Concentration

/-! ## 1. The logarithmic weight `L_N` and dyadic summability -/

/-- `L_N := log N / log (2 + log N)` from Theorem `theo:fixed`
(`Coulomb-subcritical-rev1.tex`, line 2497).  It is total at `N = 0` and
`N = 1`, where it takes the value `0`. -/
def logNWeight (N : ℕ) : ℝ :=
  Real.log (N : ℝ) / Real.log (2 + Real.log (N : ℝ))

lemma logNWeight_zero : logNWeight 0 = 0 := by
  simp [logNWeight]

lemma logNWeight_one : logNWeight 1 = 0 := by
  simp [logNWeight]

lemma logNWeight_denom_pos (N : ℕ) : 0 < Real.log (2 + Real.log (N : ℝ)) := by
  apply Real.log_pos
  have hN : 0 ≤ Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hN)
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

lemma logNWeight_nonneg (N : ℕ) : 0 ≤ logNWeight N := by
  unfold logNWeight
  refine div_nonneg ?_ (logNWeight_denom_pos N).le
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hN)

lemma logNWeight_two_pow_pos {j : ℕ} (hj : 1 ≤ j) : 0 < logNWeight (2 ^ j) := by
  unfold logNWeight
  have hpow : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hN : (1 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < 2 ^ j by omega)
  have hlog : 0 < Real.log ((2 ^ j : ℕ) : ℝ) := Real.log_pos hN
  exact div_pos hlog (logNWeight_denom_pos (2 ^ j))

/-- Elementary denominator bound: for `j ≥ 1`,
`log (2 + log (2^j)) ≤ 2 √(3j)`. -/
lemma log_two_add_log_two_pow_le {j : ℕ} (hj : 1 ≤ j) :
    Real.log (2 + Real.log ((2 ^ j : ℕ) : ℝ)) ≤
      2 * Real.sqrt (3 * (j : ℝ)) := by
  have hpow : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by
    norm_num [Nat.cast_pow]
  have hlogeq : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
    rw [hpow, Real.log_pow]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hxpos : 0 < 2 + Real.log ((2 ^ j : ℕ) : ℝ) := by
    rw [hlogeq]
    positivity
  have hlog_bound : Real.log (2 + Real.log ((2 ^ j : ℕ) : ℝ)) ≤
      2 * Real.sqrt (2 + Real.log ((2 ^ j : ℕ) : ℝ)) := by
    rw [hlogeq]
    have h := Real.log_le_rpow_div (x := 2 + (j : ℝ) * Real.log 2)
      (ε := (1 / 2 : ℝ)) (by positivity) (by norm_num)
    have hsqrt : (2 + (j : ℝ) * Real.log 2) ^ (1 / 2 : ℝ) =
        Real.sqrt (2 + (j : ℝ) * Real.log 2) := by
      rw [Real.sqrt_eq_rpow]
    rw [hsqrt] at h
    have hdiv : Real.sqrt (2 + (j : ℝ) * Real.log 2) / (1 / 2 : ℝ) =
        2 * Real.sqrt (2 + (j : ℝ) * Real.log 2) := by
      field_simp
    linarith
  have hxle : 2 + Real.log ((2 ^ j : ℕ) : ℝ) ≤ 3 * (j : ℝ) := by
    rw [hlogeq]
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  have hsqrt_le : Real.sqrt (2 + Real.log ((2 ^ j : ℕ) : ℝ)) ≤
      Real.sqrt (3 * (j : ℝ)) := Real.sqrt_le_sqrt hxle
  linarith

/-- Along the dyadic sequence `N = 2^j`, `L_N` is at least a fixed positive
multiple of `√j` for all `j ≥ 1`.  This is the quantitative input to the
dyadic summability in `theo:fixed` (TeX 2683--2688, 2760--2762). -/
lemma logNWeight_two_pow_ge_sqrt {j : ℕ} (hj : 1 ≤ j) :
    (Real.log 2 / (2 * Real.sqrt 3)) * Real.sqrt (j : ℝ) ≤
      logNWeight (2 ^ j) := by
  unfold logNWeight
  have hpow : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by
    norm_num [Nat.cast_pow]
  have hlogeq : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
    rw [hpow, Real.log_pow]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdenpos : 0 < Real.log (2 + Real.log ((2 ^ j : ℕ) : ℝ)) :=
    logNWeight_denom_pos (2 ^ j)
  have hdenle := log_two_add_log_two_pow_le hj
  have hdenle' : Real.log (2 + Real.log ((2 ^ j : ℕ) : ℝ)) ≤
      2 * Real.sqrt 3 * Real.sqrt (j : ℝ) := by
    calc Real.log (2 + Real.log ((2 ^ j : ℕ) : ℝ))
        ≤ 2 * Real.sqrt (3 * (j : ℝ)) := hdenle
      _ = 2 * (Real.sqrt 3 * Real.sqrt (j : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      _ = 2 * Real.sqrt 3 * Real.sqrt (j : ℝ) := by ring
  have hnum : 0 ≤ (j : ℝ) * Real.log 2 := by positivity
  have hdenboundpos : 0 < 2 * Real.sqrt 3 * Real.sqrt (j : ℝ) := by
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
    positivity
  calc ((Real.log 2 / (2 * Real.sqrt 3)) * Real.sqrt (j : ℝ))
      = ((j : ℝ) * Real.log 2) / (2 * Real.sqrt 3 * Real.sqrt (j : ℝ)) := by
        have hsq : Real.sqrt (j : ℝ) ^ 2 = (j : ℝ) := Real.sq_sqrt (by positivity)
        have hjsqrt : Real.sqrt (j : ℝ) ≠ 0 := by
          have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
          positivity
        field_simp
        nlinarith [hsq]
    _ ≤ ((j : ℝ) * Real.log 2) / Real.log (2 + Real.log ((2 ^ j : ℕ) : ℝ)) := by
        apply div_le_div_of_nonneg_left hnum hdenpos hdenle'
    _ = logNWeight (2 ^ j) := by
        unfold logNWeight
        rw [hlogeq]

/-- For every `δ > 0`, the sequence `exp (-δ √j)` is summable. -/
lemma summable_exp_neg_mul_sqrt {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun j : ℕ => Real.exp (-δ * Real.sqrt (j : ℝ))) := by
  have hsumm_poly : Summable (fun j : ℕ => ((j : ℝ) ^ (-2 : ℝ))) := by
    exact (Real.summable_nat_rpow (p := (-2 : ℝ))).mpr (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hsumm_poly ?_
  have hlarge : ∀ᶠ j : ℕ in atTop,
      (8 / δ) ≤ (j : ℝ) ^ (1 / 4 : ℝ) := by
    have hcont : Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 / 4 : ℝ))
    exact ((hcont.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (8 / δ)))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlarge] with j hj1 hjlarge
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hlog_bound : Real.log (j : ℝ) ≤ 4 * (j : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div (x := (j : ℝ)) (ε := (1 / 4 : ℝ))
      hjpos.le (by norm_num)
    have hdiv : (j : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) =
        4 * (j : ℝ) ^ (1 / 4 : ℝ) := by
      field_simp
    linarith
  have hlog_le_half : 2 * Real.log (j : ℝ) ≤ δ * Real.sqrt (j : ℝ) := by
    have hprod : (j : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ) ^ (1 / 4 : ℝ) =
        (j : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hjpos]
      norm_num
    have hmul_ge : 8 ≤ δ * (j : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hjlarge hδ.le
      have h2 : δ * (8 / δ) = 8 := by field_simp
      linarith
    have hpow_nonneg : 0 ≤ (j : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hmul : 8 * (j : ℝ) ^ (1 / 4 : ℝ) ≤
        δ * (j : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ) ^ (1 / 4 : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_right hmul_ge hpow_nonneg
      calc 8 * (j : ℝ) ^ (1 / 4 : ℝ)
          ≤ (δ * (j : ℝ) ^ (1 / 4 : ℝ)) * (j : ℝ) ^ (1 / 4 : ℝ) := h3
        _ = δ * (j : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ) ^ (1 / 4 : ℝ) := by ring
    have hsq : δ * Real.sqrt (j : ℝ) =
        δ * (j : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ) ^ (1 / 4 : ℝ) := by
      calc δ * Real.sqrt (j : ℝ) = δ * (j : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
        _ = δ * ((j : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [hprod]
        _ = δ * (j : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ) ^ (1 / 4 : ℝ) := by ring
    rw [hsq]
    linarith
  have hneg : -δ * Real.sqrt (j : ℝ) ≤ -2 * Real.log (j : ℝ) := by linarith
  have hexp_le : Real.exp (-δ * Real.sqrt (j : ℝ)) ≤
      Real.exp (-2 * Real.log (j : ℝ)) := Real.exp_le_exp.mpr hneg
  have hpoly : Real.exp (-2 * Real.log (j : ℝ)) = (j : ℝ) ^ (-2 : ℝ) := by
    rw [Real.rpow_def_of_pos hjpos]
    congr 1
    ring
  calc ‖Real.exp (-δ * Real.sqrt (j : ℝ))‖
      = Real.exp (-δ * Real.sqrt (j : ℝ)) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ (j : ℝ) ^ (-2 : ℝ) := by rw [← hpoly]; exact hexp_le

/-- For every `c > 0`, the dyadic sequence `exp (-c L_{2^j})` is summable.
This is the summability step behind the almost-every-datum dyadic assertion
of `theo:fixed` (TeX 2760--2762). -/
lemma summable_exp_neg_mul_logNWeight_two_pow {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℕ => Real.exp (-c * logNWeight (2 ^ j))) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hδpos : 0 < c * (Real.log 2 / (2 * Real.sqrt 3)) := by positivity
  refine Summable.of_norm_bounded_eventually_nat
    (summable_exp_neg_mul_sqrt hδpos) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj1
  have hL := logNWeight_two_pow_ge_sqrt hj1
  have hcL : c * ((Real.log 2 / (2 * Real.sqrt 3)) * Real.sqrt (j : ℝ)) ≤
      c * logNWeight (2 ^ j) :=
    mul_le_mul_of_nonneg_left hL hc.le
  have hneg : -c * logNWeight (2 ^ j) ≤
      -(c * (Real.log 2 / (2 * Real.sqrt 3))) * Real.sqrt (j : ℝ) := by
    nlinarith
  have hexp_le : Real.exp (-c * logNWeight (2 ^ j)) ≤
      Real.exp (-(c * (Real.log 2 / (2 * Real.sqrt 3))) * Real.sqrt (j : ℝ)) :=
    Real.exp_le_exp.mpr hneg
  calc ‖Real.exp (-c * logNWeight (2 ^ j))‖
      = Real.exp (-c * logNWeight (2 ^ j)) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ Real.exp (-(c * (Real.log 2 / (2 * Real.sqrt 3))) * Real.sqrt (j : ℝ)) := hexp_le

/-- First Borel--Cantelli consequence in the exact dyadic form needed for
`theo:fixed`: if the `j`-th bad event at `N = 2^j` has probability at most
`C exp(-c L_{2^j})` with `c > 0`, then almost every point lies in only
finitely many bad events.  In particular the bound holds for every
sufficiently large dyadic `N` (TeX 2497, 2683--2688, 2760--2762). -/
theorem ae_eventually_notMem_of_dyadic_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {E : ℕ → Set α} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hE : ∀ j : ℕ, μ.real (E j) ≤ C * Real.exp (-c * logNWeight (2 ^ j))) :
    ∀ᵐ ω ∂μ, ∃ J : ℕ, ∀ j ≥ J, ω ∉ E j := by
  let f : ℕ → ℝ := fun j => C * Real.exp (-c * logNWeight (2 ^ j))
  have hf_nonneg : ∀ j, 0 ≤ f j := fun j =>
    mul_nonneg hC (Real.exp_nonneg _)
  have hf_summable : Summable f :=
    (summable_exp_neg_mul_logNWeight_two_pow hc).mul_left C
  have hEE : ∀ j : ℕ, μ (E j) ≤ ENNReal.ofReal (f j) := by
    intro j
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E j))]
    exact ENNReal.ofReal_le_ofReal (hE j)
  have hsum_le : ∑' j, μ (E j) ≤ ENNReal.ofReal (∑' j, f j) := by
    calc ∑' j, μ (E j)
        ≤ ∑' j, ENNReal.ofReal (f j) := tsum_le_tsum hEE
      _ = ENNReal.ofReal (∑' j, f j) :=
          (ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf_summable).symm
  have hsum_ne_top : ∑' j, μ (E j) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
  filter_upwards [MeasureTheory.ae_eventually_notMem hsum_ne_top] with ω hω
  exact eventually_atTop.mp hω

/-! ## 2. Two-sided sub-Gaussian tails and a finite-coordinate union bound -/

/-- Two-sided Chernoff bound for a sub-Gaussian random variable: if `X` has
sub-Gaussian moment-generating function with parameter `c`, then
`P(|X| ≥ ε) ≤ 2 exp(-ε²/(2c))` for every `ε ≥ 0`.  When `c = 0` the right
side is `2`, so the degenerate deterministic case is included. -/
lemma measure_abs_ge_le_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (h : ProbabilityTheory.HasSubgaussianMGF X c μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |X ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (c : ℝ))) := by
  have hsub : {ω | ε ≤ |X ω|} ⊆
      {ω | ε ≤ X ω} ∪ {ω | ε ≤ -X ω} := by
    intro ω hω
    rcases le_total 0 (X ω) with hx | hx
    · exact Or.inl (by simpa [abs_of_nonneg hx] using hω)
    · refine Or.inr ?_
      have habs : |X ω| = -X ω := abs_of_nonpos hx
      simpa [Pi.neg_apply, habs] using hω
  calc μ.real {ω | ε ≤ |X ω|}
      ≤ μ.real ({ω | ε ≤ X ω} ∪ {ω | ε ≤ -X ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ε ≤ X ω} + μ.real {ω | ε ≤ -X ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (c : ℝ))) +
          Real.exp (-ε ^ 2 / (2 * (c : ℝ))) := by
        gcongr
        · exact h.measure_ge_le hε
        · simpa [Pi.neg_apply] using (h.neg.measure_ge_le hε)
    _ = 2 * Real.exp (-ε ^ 2 / (2 * (c : ℝ))) := by ring

/-- The variance parameter appearing in Hoeffding's lemma for a random
variable taking values in `[a,b]`, written in terms of the Mathlib nnnorm
convention. -/
def boundedHoeffdingVar (a b : ℝ) : ℝ :=
  ((‖b - a‖₊ : ℝ) / 2) ^ 2

lemma boundedHoeffdingVar_of_le {a b : ℝ} (hab : a ≤ b) :
    boundedHoeffdingVar a b = ((b - a) / 2) ^ 2 := by
  unfold boundedHoeffdingVar
  have hnorm : (‖b - a‖₊ : ℝ) = b - a := by
    have h1 : (‖b - a‖₊ : ℝ) = ‖b - a‖ := by simp
    rw [h1, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
  rw [hnorm]

/-- Hoeffding's inequality for a finite sum of independent centred bounded
random variables, in the two-sided form needed for the good-point estimates
of `lem:posterior` (TeX 2583--2597) and the averaged bounds of
`theo:fixed` (TeX 2683--2688).  The empty-sum case `s = ∅` is included:
the left side is then `0` for `ε > 0` and the right side is `2`. -/
theorem hoeffding_sum_abs_ge_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (h_indep : iIndepFun X μ)
    (hm : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hab : ∀ i ∈ s, a i ≤ b i)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, (X i ω - μ[X i])|} ≤
      2 * Real.exp (- ε ^ 2 / (2 * ∑ i ∈ s, ((b i - a i) / 2) ^ 2)) := by
  let c : ι → ℝ≥0 := fun i => ((‖b i - a i‖₊ / (2 : ℝ≥0)) ^ 2)
  have hY_indep : iIndepFun (fun i ω => X i ω - μ[X i]) μ := by
    have hcomp := h_indep.comp (β := fun _ : ι => ℝ) (γ := fun _ : ι => ℝ)
      (g := fun (i : ι) (x : ℝ) => x - μ[X i]) (by
        intro i
        exact measurable_id.sub_const (μ[X i]))
    simpa [Function.comp_def] using hcomp
  have hY_sub : ∀ i ∈ s,
      ProbabilityTheory.HasSubgaussianMGF (fun ω => X i ω - μ[X i]) (c i) μ := by
    intro i hi
    exact ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hm i hi) (hb i hi)
  have hsum_sub : ProbabilityTheory.HasSubgaussianMGF
      (fun ω => ∑ i ∈ s, (X i ω - μ[X i])) (∑ i ∈ s, c i) μ :=
    ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hY_indep hY_sub
  have hc_cast : ((∑ i ∈ s, c i : ℝ≥0) : ℝ) =
      ∑ i ∈ s, ((b i - a i) / 2) ^ 2 := by
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hc : (c i : ℝ) = ((‖b i - a i‖₊ : ℝ) / 2) ^ 2 := by
      simp [c]
    rw [hc]
    exact boundedHoeffdingVar_of_le (hab i hi)
  have hmain := measure_abs_ge_le_of_hasSubgaussianMGF hsum_sub hε
  rw [hc_cast] at hmain
  exact hmain

/-- Hoeffding's inequality in the constant-bound form for `n` independent
random variables all taking values in a fixed interval `[a,b]`.  The case
`n = 0` is included: both sides reduce to `1 ≤ 2` when `ε = 0` and `0 ≤ 2`
otherwise (the denominator is zero and Lean's real division gives `0  ⁻¹ = 0`). -/
theorem hoeffding_range_abs_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {n : ℕ} {a b : ℝ}
    (h_indep : iIndepFun X μ)
    (hm : ∀ i < n, AEMeasurable (X i) μ)
    (hab : a ≤ b)
    (hb : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|} ≤
      2 * Real.exp (- ε ^ 2 / (2 * n * ((b - a) / 2) ^ 2)) := by
  have h := hoeffding_sum_abs_ge_le (s := Finset.range n) (X := X)
    (a := fun _ => a) (b := fun _ => b) h_indep
    (fun i hi => hm i (Finset.mem_range.mp hi)) (fun i _ => hab)
    (fun i hi => hb i (Finset.mem_range.mp hi)) hε
  have hsum : ∑ i ∈ Finset.range n, ((b - a) / 2) ^ 2 =
      (n : ℝ) * ((b - a) / 2) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at h
  convert h using 3
  ring

/-- Finite-coordinate union bound for sub-Gaussian variables: if `X i` is
sub-Gaussian with parameter `c i` for every `i : ι` in a finite type, then
`P(∃ i, |X i| ≥ ε) ≤ ∑ i, 2 exp(-ε²/(2 c_i))`.  This is the generic
good-point estimate used for the entries of the score and Hessian in
`lem:posterior` (TeX 2583--2597). -/
theorem measureReal_exists_abs_ge_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] {X : ι → Ω → ℝ} {c : ι → ℝ≥0}
    (hsub : ∀ i, ProbabilityTheory.HasSubgaussianMGF (X i) (c i) μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ i, ε ≤ |X i ω|} ≤
      ∑ i, 2 * Real.exp (-ε ^ 2 / (2 * (c i : ℝ))) := by
  have hset : {ω | ∃ i, ε ≤ |X i ω|} = ⋃ i, {ω | ε ≤ |X i ω|} := by
    ext ω
    simp
  rw [hset]
  calc μ.real (⋃ i, {ω | ε ≤ |X i ω|})
      ≤ ∑ i, μ.real {ω | ε ≤ |X i ω|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, 2 * Real.exp (-ε ^ 2 / (2 * (c i : ℝ))) := by
        refine Finset.sum_le_sum fun i _hi => ?_
        exact measure_abs_ge_le_of_hasSubgaussianMGF (hsub i) hε

/-! ## 3. Gaussian tails -/

/-- A centred Gaussian law `gaussianReal μ v` has sub-Gaussian MGF with
parameter `v` (in particular `v = 0` is the Dirac mass at `μ`). -/
lemma hasSubgaussianMGF_gaussianReal_sub (μ : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.HasSubgaussianMGF (fun x : ℝ => x - μ) v (gaussianReal μ v) where
  integrable_exp_mul t := by
    have h := (integrable_exp_mul_gaussianReal (μ := μ) (v := v) t).const_mul
      (Real.exp (-(t * μ)))
    refine h.congr ?_
    filter_upwards with x
    rw [← Real.exp_add]
    congr 1
    ring
  mgf_le t := by
    have hmgf : mgf (fun x : ℝ => x - μ) (gaussianReal μ v) t =
        Real.exp (-(t * μ)) * mgf (fun x : ℝ => x) (gaussianReal μ v) t := by
      unfold mgf
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmgf, mgf_fun_id_gaussianReal, ← Real.exp_add]
    have h : -(t * μ) + (μ * t + (v : ℝ) * t ^ 2 / 2) = (v : ℝ) * t ^ 2 / 2 := by ring
    rw [h]

/-- Two-sided Gaussian tail bound for `gaussianReal μ v`:
`P(|X - μ| ≥ ε) ≤ 2 exp(-ε²/(2v))` for `ε ≥ 0`, with the division-by-zero
value at `v = 0` equal to `1` (the bound remains true). -/
lemma gaussianReal_abs_tail_le (μ : ℝ) (v : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussianReal μ v).real {x : ℝ | ε ≤ |x - μ|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (v : ℝ))) :=
  measure_abs_ge_le_of_hasSubgaussianMGF (hasSubgaussianMGF_gaussianReal_sub μ v) hε

/-- Upper tail of the standard normal law: for `ε ≥ 0`,
`P(gaussianReal 0 1 ≥ ε) ≤ exp(-ε²/2)`. -/
lemma gaussianReal_zero_one_Ici_tail_le {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussianReal 0 1).real {x : ℝ | ε ≤ x} ≤ Real.exp (-ε ^ 2 / 2) := by
  have h := (hasSubgaussianMGF_gaussianReal_sub 0 1).measure_ge_le
    (X := fun x : ℝ => x - 0) hε
  simpa using h

/-- Strict upper tail of the standard normal law. -/
lemma gaussianReal_zero_one_Ioi_tail_le {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussianReal 0 1).real {x : ℝ | ε < x} ≤ Real.exp (-ε ^ 2 / 2) := by
  refine (measureReal_mono ?_).trans (gaussianReal_zero_one_Ici_tail_le hε)
  intro x hx
  change ε < x at hx
  exact le_of_lt hx

/-- Lower tail of the standard normal law: for `ε ≥ 0`,
`P(gaussianReal 0 1 ≤ -ε) ≤ exp(-ε²/2)`. -/
lemma gaussianReal_zero_one_Iic_neg_tail_le {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussianReal 0 1).real {x : ℝ | x ≤ -ε} ≤ Real.exp (-ε ^ 2 / 2) := by
  have h := (hasSubgaussianMGF_gaussianReal_sub 0 1).neg.measure_ge_le
    (X := fun x : ℝ => -(x - 0)) hε
  have hset : {x : ℝ | x ≤ -ε} = {x : ℝ | ε ≤ -(x - 0)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  rw [hset]
  simpa using h

/-- Strict lower tail of the standard normal law. -/
lemma gaussianReal_zero_one_Iio_neg_tail_le {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussianReal 0 1).real {x : ℝ | x < -ε} ≤ Real.exp (-ε ^ 2 / 2) := by
  refine (measureReal_mono ?_).trans (gaussianReal_zero_one_Iic_neg_tail_le hε)
  intro x hx
  change x < -ε at hx
  exact le_of_lt hx

/-! ### 3.1 Standard normal distribution function -/

/-- The standard normal distribution function `Φ(x) = P(X ≤ x)` for
`X ~ gaussianReal 0 1`, exposed under the explicit probability measure
`gaussianReal 0 1` (TeX 2304--2311). -/
noncomputable def standardNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (gaussianReal 0 1) x

lemma standardNormalCDF_eq_real_Iic (x : ℝ) :
    standardNormalCDF x = (gaussianReal 0 1).real (Set.Iic x) := by
  unfold standardNormalCDF
  exact ProbabilityTheory.cdf_eq_real (gaussianReal 0 1) x

lemma standardNormalCDF_nonneg (x : ℝ) : 0 ≤ standardNormalCDF x := by
  unfold standardNormalCDF
  exact ProbabilityTheory.cdf_nonneg _ x

lemma standardNormalCDF_le_one (x : ℝ) : standardNormalCDF x ≤ 1 := by
  unfold standardNormalCDF
  exact ProbabilityTheory.cdf_le_one _ x

lemma standardNormalCDF_monotone : Monotone standardNormalCDF := by
  intro x y hxy
  rw [standardNormalCDF_eq_real_Iic, standardNormalCDF_eq_real_Iic]
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hxy)

lemma standardNormalCDF_tendsto_atBot :
    Tendsto standardNormalCDF atBot (𝓝 0) := by
  unfold standardNormalCDF
  exact ProbabilityTheory.tendsto_cdf_atBot (gaussianReal 0 1)

lemma standardNormalCDF_tendsto_atTop :
    Tendsto standardNormalCDF atTop (𝓝 1) := by
  unfold standardNormalCDF
  exact ProbabilityTheory.tendsto_cdf_atTop (gaussianReal 0 1)

lemma one_sub_standardNormalCDF_eq_Ioi (x : ℝ) :
    1 - standardNormalCDF x = (gaussianReal 0 1).real (Set.Ioi x) := by
  rw [standardNormalCDF, ProbabilityTheory.cdf_eq_real]
  have hcompl : Set.Ioi x = (Set.Iic x)ᶜ := by
    ext y
    simp
  rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ]

/-- Standard normal upper tail: for `ε ≥ 0`,
`1 - Φ(ε) ≤ exp(-ε²/2)`. -/
lemma one_sub_standardNormalCDF_le {ε : ℝ} (hε : 0 ≤ ε) :
    1 - standardNormalCDF ε ≤ Real.exp (-ε ^ 2 / 2) := by
  rw [one_sub_standardNormalCDF_eq_Ioi]
  exact gaussianReal_zero_one_Ioi_tail_le hε

/-- Standard normal lower tail: for `ε ≥ 0`,
`Φ(-ε) ≤ exp(-ε²/2)`. -/
lemma standardNormalCDF_neg_le {ε : ℝ} (hε : 0 ≤ ε) :
    standardNormalCDF (-ε) ≤ Real.exp (-ε ^ 2 / 2) := by
  rw [standardNormalCDF_eq_real_Iic]
  exact gaussianReal_zero_one_Iic_neg_tail_le hε

/-- `1 - Φ` tends to zero at `+∞`, the form used for the `λ = ∞` extension
of the right sides of `theo:pathloss` (TeX 2304--2311). -/
lemma tendsto_one_sub_standardNormalCDF_atTop :
    Tendsto (fun x : ℝ => 1 - standardNormalCDF x) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub standardNormalCDF_tendsto_atTop
  simpa using h

/-! ## 4. One-dimensional cubic Taylor remainder -/

/-- Second-order Taylor approximation with the explicit cubic Lagrange
remainder bound: if `f` is `C^3` and `‖f'''‖ ≤ M` on the interval between
`0` and `x`, then
`|f x - f 0 - f'(0) x - f''(0) x²/2| ≤ M |x|³ / 6`.
This is the one-dimensional local quadratic/cube approximation interface
needed in `lem:posterior` (TeX 2599--2627). -/
theorem abs_sub_quadratic_taylor_le
    {f : ℝ → ℝ} {x M : ℝ}
    (hf : ContDiff ℝ 3 f)
    (hM : ∀ y ∈ Set.uIcc 0 x, ‖iteratedDeriv 3 f y‖ ≤ M) :
    |f x - f 0 - iteratedDeriv 1 f 0 * x - (iteratedDeriv 2 f 0 / 2) * x ^ 2| ≤
      M * |x| ^ 3 / 6 := by
  by_cases hx : x = 0
  · subst x
    simp
  · have hxne : (0 : ℝ) ≠ x := Ne.symm hx
    have hs : ContDiffOn ℝ 3 f (Set.uIcc 0 x) := hf.contDiffOn
    obtain ⟨x', hx'mem, hEq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := x) (x₀ := 0) (n := 2)
        hxne hs
    have hu : UniqueDiffOn ℝ (Set.uIcc 0 x) := uniqueDiffOn_uIcc hxne
    have hpoly : taylorWithinEval f 2 (Set.uIcc 0 x) 0 x =
        f 0 + iteratedDeriv 1 f 0 * x + (iteratedDeriv 2 f 0 / 2) * x ^ 2 := by
      rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0]
      have h0 : iteratedDerivWithin 0 f (Set.uIcc 0 x) 0 = iteratedDeriv 0 f 0 :=
        iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (by norm_num))
          Set.left_mem_uIcc
      have h1 : iteratedDerivWithin 1 f (Set.uIcc 0 x) 0 = iteratedDeriv 1 f 0 :=
        iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (by norm_num))
          Set.left_mem_uIcc
      have h2 : iteratedDerivWithin 2 f (Set.uIcc 0 x) 0 = iteratedDeriv 2 f 0 :=
        iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (by norm_num))
          Set.left_mem_uIcc
      simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, h0, h1, h2]
      ring
    rw [hpoly] at hEq
    have hdiff : f x - (f 0 + iteratedDeriv 1 f 0 * x +
        (iteratedDeriv 2 f 0 / 2) * x ^ 2) =
        iteratedDeriv 3 f x' * x ^ 3 / 6 := by
      simpa [Nat.factorial] using hEq
    have hx'mem_icc : x' ∈ Set.uIcc 0 x := Set.uIoo_subset_uIcc_self hx'mem
    calc |f x - f 0 - iteratedDeriv 1 f 0 * x - (iteratedDeriv 2 f 0 / 2) * x ^ 2|
        = |iteratedDeriv 3 f x' * x ^ 3 / 6| := by
          have hre : f x - f 0 - iteratedDeriv 1 f 0 * x -
              (iteratedDeriv 2 f 0 / 2) * x ^ 2 =
              f x - (f 0 + iteratedDeriv 1 f 0 * x +
                (iteratedDeriv 2 f 0 / 2) * x ^ 2) := by ring
          rw [hre, hdiff]
      _ = ‖iteratedDeriv 3 f x'‖ * |x| ^ 3 / 6 := by
          rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6),
            Real.norm_eq_abs]
      _ ≤ M * |x| ^ 3 / 6 := by
          gcongr
          exact hM x' hx'mem_icc

/-! ## 5. Hellinger affinity and the likelihood bound -/

/-- The Hellinger affinity `𝒜(μ,ν) = ∫ √(dμ/dν) dν` of two measures, matching
the paper's `𝒜(F,Q) = ∫ √(FQ)` when `μ,ν` have densities `F,Q` with respect
to a common reference measure and `μ ≪ ν`. -/
noncomputable def hellingerAffinity {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : ℝ :=
  ∫ x, Real.sqrt (μ.rnDeriv ν x).toReal ∂ν

lemma hellingerAffinity_nonneg {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : 0 ≤ hellingerAffinity μ ν := by
  unfold hellingerAffinity
  exact integral_nonneg fun x => Real.sqrt_nonneg _

/-- For finite measures, `√(dμ/dν)` is `ν`-integrable.  This removes any
Bochner-integral junk from `hellingerAffinity` in the probability setting of
`theo:fixed` and `lem:posterior`. -/
lemma integrable_sqrt_rnDeriv_toReal
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun x => Real.sqrt (μ.rnDeriv ν x).toReal) ν := by
  have hbase : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hbound : Integrable (fun x => 1 + (μ.rnDeriv ν x).toReal) ν :=
    (integrable_const (1 : ℝ)).add hbase
  have hmeas1 : Measurable (fun x => (μ.rnDeriv ν x).toReal) :=
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hmeas : AEStronglyMeasurable
      (fun x => Real.sqrt (μ.rnDeriv ν x).toReal) ν :=
    hmeas1.sqrt.aestronglyMeasurable
  refine hbound.mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hx : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
  have hs : Real.sqrt ((μ.rnDeriv ν x).toReal) ≤ 1 + (μ.rnDeriv ν x).toReal := by
    rw [Real.sqrt_le_left (by linarith : 0 ≤ 1 + (μ.rnDeriv ν x).toReal)]
    nlinarith [sq_nonneg ((μ.rnDeriv ν x).toReal)]
  exact hs

/-- If `P = Q.withDensity (exp g)` and `exp (g / 2)` is `Q`-integrable, then
`P{g ≤ c} ≤ exp(c/2) * ∫ exp(g/2) dQ`.  This is the deterministic step
`F_t{Λ_t ≤ x} ≤ e^{x/2} 𝒜(F_t,Q_t)` used in the proof of `theo:fixed`
(TeX 2760--2762), stated without choosing a particular base measure. -/
theorem measureReal_withDensity_exp_le
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℝ} (hg : Measurable g)
    (hint : Integrable (fun x => Real.exp (g x / 2)) ν) (c : ℝ) :
    (ν.withDensity (fun x => ENNReal.ofReal (Real.exp (g x)))).real {x | g x ≤ c}
      ≤ Real.exp (c / 2) * ∫ x, Real.exp (g x / 2) ∂ν := by
  let s : Set α := {x | g x ≤ c}
  have hs : MeasurableSet s := measurableSet_le hg measurable_const
  have hμs : (ν.withDensity (fun x => ENNReal.ofReal (Real.exp (g x)))) s =
      ∫⁻ x in s, ENNReal.ofReal (Real.exp (g x)) ∂ν := by
    rw [withDensity_apply _ hs]
  have hmeas_half : Measurable (fun x => ENNReal.ofReal (Real.exp (g x / 2))) :=
    (Real.measurable_exp.comp (hg.div_const 2)).ennreal_ofReal
  have hmono : ∀ᵐ x ∂(ν.restrict s),
      ENNReal.ofReal (Real.exp (g x)) ≤
        ENNReal.ofReal (Real.exp (c / 2) * Real.exp (g x / 2)) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    apply ENNReal.ofReal_le_ofReal
    change g x ≤ c at hx
    calc Real.exp (g x) = Real.exp (g x / 2) * Real.exp (g x / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (c / 2) * Real.exp (g x / 2) := by
          have hgc : Real.exp (g x / 2) ≤ Real.exp (c / 2) :=
            Real.exp_le_exp.mpr (by linarith)
          simpa [mul_comm] using
            mul_le_mul_of_nonneg_right hgc (Real.exp_nonneg (g x / 2))
  have h1 : ∫⁻ x in s, ENNReal.ofReal (Real.exp (g x)) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (c / 2) * Real.exp (g x / 2)) ∂ν := by
    calc ∫⁻ x in s, ENNReal.ofReal (Real.exp (g x)) ∂ν
        ≤ ∫⁻ x in s, ENNReal.ofReal (Real.exp (c / 2) * Real.exp (g x / 2)) ∂ν :=
            lintegral_mono_ae hmono
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (c / 2) * Real.exp (g x / 2)) ∂ν := by
            simpa using lintegral_mono_set (μ := ν)
              (s := s) (t := Set.univ)
              (f := fun x => ENNReal.ofReal
                (Real.exp (c / 2) * Real.exp (g x / 2))) (Set.subset_univ s)
  have hint_eq : ∫⁻ x, ENNReal.ofReal (Real.exp (g x / 2)) ∂ν =
      ENNReal.ofReal (∫ x, Real.exp (g x / 2) ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => Real.exp_nonneg (g x / 2))).symm
  have h2 : ∫⁻ x, ENNReal.ofReal (Real.exp (c / 2) * Real.exp (g x / 2)) ∂ν =
      ENNReal.ofReal (Real.exp (c / 2)) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (g x / 2)) ∂ν := by
    simp_rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [lintegral_const_mul _ hmeas_half]
  have hint_nonneg : 0 ≤ ∫ x, Real.exp (g x / 2) ∂ν :=
    integral_nonneg fun x => Real.exp_nonneg (g x / 2)
  have hRHS_eq : ∫⁻ x, ENNReal.ofReal (Real.exp (c / 2) * Real.exp (g x / 2)) ∂ν =
      ENNReal.ofReal (Real.exp (c / 2) * ∫ x, Real.exp (g x / 2) ∂ν) := by
    rw [h2, hint_eq, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hbound_enn :
      (ν.withDensity (fun x => ENNReal.ofReal (Real.exp (g x)))) s ≤
        ENNReal.ofReal (Real.exp (c / 2) * ∫ x, Real.exp (g x / 2) ∂ν) := by
    rw [hμs]
    exact h1.trans (le_of_eq hRHS_eq)
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) hint_nonneg))

/-- The likelihood-to-affinity bound in the paper's notation: if
`μ = ν.withDensity (exp g)` and `μ,ν` are probability measures, then for every
`c : ℝ`,
`μ{g ≤ c} ≤ exp(c/2) * 𝒜(μ,ν)`.
This is the `F_t{Λ_t ≤ x} ≤ e^{x/2} 𝒜(F_t,Q_t)` step at TeX 2761, with the
integrability of `√(dμ/dν)` supplied automatically by
`integrable_sqrt_rnDeriv_toReal`. -/
theorem measureReal_logDensity_le_hellingerAffinity
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : α → ℝ} (hg : Measurable g)
    (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (Real.exp (g x)))) (c : ℝ) :
    μ.real {x | g x ≤ c} ≤ Real.exp (c / 2) * hellingerAffinity μ ν := by
  have hmeas_f : Measurable (fun x => ENNReal.ofReal (Real.exp (g x))) :=
    (Real.measurable_exp.comp hg).ennreal_ofReal
  have hrn : μ.rnDeriv ν =ᵐ[ν] fun x => ENNReal.ofReal (Real.exp (g x)) := by
    rw [hμ]
    exact Measure.rnDeriv_withDensity ν hmeas_f
  have hfun_ae : (fun x => Real.exp (g x / 2)) =ᵐ[ν]
      fun x => Real.sqrt (μ.rnDeriv ν x).toReal := by
    filter_upwards [hrn] with x hx
    rw [hx, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Real.exp_half]
  have hint_rn : Integrable (fun x => Real.sqrt (μ.rnDeriv ν x).toReal) ν :=
    integrable_sqrt_rnDeriv_toReal
  have hint : Integrable (fun x => Real.exp (g x / 2)) ν :=
    hint_rn.congr hfun_ae.symm
  have hmain := measureReal_withDensity_exp_le (ν := ν) (g := g) hg hint c
  rw [← hμ] at hmain
  have haff : hellingerAffinity μ ν = ∫ x, Real.exp (g x / 2) ∂ν := by
    unfold hellingerAffinity
    exact integral_congr_ae hfun_ae.symm
  rw [haff]
  exact hmain

end RieszChaos.Concentration

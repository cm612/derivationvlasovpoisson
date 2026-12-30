module

public import RieszChaos.ProofsB.SoftReverse.RvsNormal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Algebra.Order.Group

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open RieszChaos.Concentration

namespace RieszChaos.ProofsB

/-- G6 `rvs_normal_limit`, weak-convergence form.  `Y N ≥ 0` and, for every bounded continuous
`h`, `∫ h(Y N) dG N → ∫ h(exp(−a² − √2 a x)) dN(0,1)(x)` (this is the convergence in law of
`Y N` to `exp(−a² − ξ)` with `ξ = √2 a X ~ N(0, 2a²)`).  Then
`∫ (1 − Y N)₊ dG N → 2Φ(a/√2) − 1`. -/
theorem rvs_normal_limit {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (G : (N : ℕ) → Measure (Ω N)) [∀ N, IsProbabilityMeasure (G N)]
    (Y : (N : ℕ) → Ω N → ℝ) (hY0 : ∀ N ω, 0 ≤ Y N ω)
    (a : ℝ) (ha : 0 ≤ a)
    (hweak : ∀ h : ℝ → ℝ, Continuous h → (∃ C, ∀ y, |h y| ≤ C) →
      Tendsto (fun N => ∫ ω, h (Y N ω) ∂(G N)) atTop
        (𝓝 (∫ x, h (Real.exp (-a ^ 2 - Real.sqrt 2 * a * x)) ∂(gaussianReal 0 1)))) :
    Tendsto (fun N => ∫ ω, max (1 - Y N ω) 0 ∂(G N)) atTop
      (𝓝 (2 * standardNormalCDF (a / Real.sqrt 2) - 1)) := by
  set h : ℝ → ℝ := fun y => max (1 - max y 0) 0 with hh_def
  have hcont : Continuous h := by
    rw [hh_def]
    fun_prop
  have hbdd : ∃ C, ∀ y, |h y| ≤ C := by
    refine ⟨1, fun y => ?_⟩
    rw [hh_def, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_max_right y 0]) zero_le_one
  have key := hweak h hcont hbdd
  rw [← rvs_normal_value a ha]
  have e1 : ∀ N, ∫ ω, h (Y N ω) ∂(G N) = ∫ ω, max (1 - Y N ω) 0 ∂(G N) := by
    intro N
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hh_def]
    rw [max_eq_left (hY0 N ω)]
  have e2 : ∫ x, h (Real.exp (-a ^ 2 - Real.sqrt 2 * a * x)) ∂(gaussianReal 0 1)
      = ∫ x, max (1 - Real.exp (-a ^ 2 - Real.sqrt 2 * a * x)) 0 ∂(gaussianReal 0 1) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hh_def]
    rw [max_eq_left (Real.exp_pos _).le]
  rw [← e2]
  have hfun : (fun N => ∫ ω, max (1 - Y N ω) 0 ∂(G N)) = fun N => ∫ ω, h (Y N ω) ∂(G N) :=
    funext fun N => (e1 N).symm
  rw [hfun]
  exact key

/-- G6 `rvs_normal_limit`, in-probability case: if `Y N ≥ 0` and `Y N → 0` in probability then
`∫ (1 − Y N)₊ dG N → 1`. -/
theorem rvs_normal_limit_zero {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (G : (N : ℕ) → Measure (Ω N)) [∀ N, IsProbabilityMeasure (G N)]
    (Y : (N : ℕ) → Ω N → ℝ) (hY_meas : ∀ N, Measurable (Y N)) (hY0 : ∀ N ω, 0 ≤ Y N ω)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N => (G N).real {ω | ε < Y N ω}) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ ω, max (1 - Y N ω) 0 ∂(G N)) atTop (𝓝 1) := by
  -- pointwise: |(1 - Y)₊ - 1| ≤ ε + 1_{ε < Y}
  have hpt : ∀ N (ε : ℝ), 0 < ε → ∀ ω,
      |max (1 - Y N ω) 0 - 1| ≤ ε + Set.indicator {ω | ε < Y N ω} (fun _ => (1:ℝ)) ω := by
    intro N ε hε ω
    by_cases hY : ε < Y N ω
    · rw [indicator_of_mem (show ω ∈ {ω | ε < Y N ω} from hY)]
      have h0 : 0 ≤ max (1 - Y N ω) 0 := le_max_right _ _
      have h1 : max (1 - Y N ω) 0 ≤ 1 := max_le (by linarith [hY0 N ω]) zero_le_one
      rw [abs_le]
      constructor <;> linarith
    · rw [indicator_of_notMem (show ω ∉ {ω | ε < Y N ω} from hY)]
      have hY' : Y N ω ≤ ε := not_lt.1 hY
      have h0 : 0 ≤ max (1 - Y N ω) 0 := le_max_right _ _
      have hm1 : max (1 - Y N ω) 0 ≤ 1 := max_le (by linarith [hY0 N ω]) zero_le_one
      have hm2 : 1 - Y N ω ≤ max (1 - Y N ω) 0 := le_max_left _ _
      rw [abs_le]
      constructor <;> linarith
  have hbound : ∀ N (ε : ℝ), 0 < ε →
      |∫ ω, max (1 - Y N ω) 0 ∂(G N) - 1| ≤ ε + (G N).real {ω | ε < Y N ω} := by
    intro N ε hε
    have hint_ind : Integrable (Set.indicator {ω | ε < Y N ω} (fun _ => (1:ℝ))) (G N) :=
      (integrable_const (1:ℝ)).indicator (measurableSet_lt measurable_const (hY_meas N))
    have hfi : Integrable (fun ω => max (1 - Y N ω) 0) (G N) :=
      Integrable.of_bound ((measurable_const.sub (hY_meas N)).max measurable_const).aestronglyMeasurable
        1 (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [hY0 N ω]) zero_le_one)
    have hint : ∫ ω, max (1 - Y N ω) 0 ∂(G N) - 1 = ∫ ω, (max (1 - Y N ω) 0 - 1) ∂(G N) := by
      rw [integral_sub hfi (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    rw [hint]
    calc |∫ ω, (max (1 - Y N ω) 0 - 1) ∂(G N)|
        ≤ ∫ ω, |max (1 - Y N ω) 0 - 1| ∂(G N) := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (ε + Set.indicator {ω | ε < Y N ω} (fun _ => (1:ℝ)) ω) ∂(G N) := by
          refine integral_mono (hfi.sub (integrable_const 1)).abs
            ((integrable_const ε).add hint_ind) fun ω => hpt N ε hε ω
      _ = ε + (G N).real {ω | ε < Y N ω} := by
          rw [integral_add (integrable_const ε) hint_ind, integral_const, probReal_univ,
            smul_eq_mul, one_mul, integral_indicator (measurableSet_lt measurable_const (hY_meas N)),
            setIntegral_const, smul_eq_mul, mul_one]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hev := (hprob (δ / 2) (by linarith)).eventually (gt_mem_nhds (show (0:ℝ) < δ / 2 by linarith))
  filter_upwards [hev] with N hN
  rw [Real.dist_eq]
  have := hbound N (δ / 2) (by linarith)
  linarith

end RieszChaos.ProofsB

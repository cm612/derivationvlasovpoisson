module

public import CoulombCutoff.Long.S1Intro.Remark9
public import CoulombCutoff.Long.S2Law.DeductionAux

/-!
# Measurability of the path-space `W₁` in Remark 9

Makes explicit that the expectation `E W₁` in Remark 9 of rev3 is the integral of a measurable
function. The expectation in `remark9_upper` is a lower integral
`∫⁻ Z₀, wasserstein1 (pathEmpirical T Φ Z₀) (vlasovPathLaw T φ fin) ∂(initialLaw fin N)`; the
theorem `aemeasurable_wasserstein1_pathEmpirical` shows that the integrand is `initialLaw`-a.e.
measurable, so the lower integral is the ordinary integral.

TeX L789-797 (Remark 9, the `W₁` upper bound): "For independent initial data with a phase moment
of order `q > 6/5`, the expected `W₁` distance on paths with the uniform metric between the empirical
law and the law of a Vlasov characteristic is of order `N^{-1/6}`. Indeed use Fournier and Guillin
[FG, Theorem 1] at time zero, Lipschitz continuity of the map into path space and `eq:max`, ..."

Proof route. (i) `particlePath T Φ Z₀ i` depends continuously on `Z₀` in `C([0,T], Phase)`:
the flow is jointly continuous (`continuous_particleFlow_of_isCutoffKernel`) and
`ContinuousMap.continuous_of_continuous_uncurry` applies. (ii) For empirical laws,
`W₁(N⁻¹∑δ_{P i}, N⁻¹∑δ_{Q i}) ≤ N⁻¹∑ dist(P i, Q i)` (`wasserstein1_empirical_pairwise_le_general`).
(iii) The triangle inequality `wasserstein1_triangle` gives
`W₁(μ_{P y}, ν) ≤ W₁(μ_{P y}, μ_{P x}) + W₁(μ_{P x}, ν)`, so `y ↦ W₁(μ_{P y}, ν)` is lower
semicontinuous, hence measurable. The argument does not use the target `ν`: any finite or infinite
value of `W₁` is covered.

Differs from the paper: the paper does not discuss measurability; this file supplies it. The
hypotheses are those of the cutoff kernel and the particle flow only (no moment, no Vlasov
solution, no `ω ∈ {1,-1}`, no `T > 0`); the flow is continuous in `Z₀` for every `T` and every
`ε` (`IsCutoffKernel.particleField_lipschitz`). `Measurable` is proved on `Config N` with the
product `σ`-algebra, which is the Borel one (`Phase` is second countable); the lower integral is
read with respect to `initialLaw fin N`.

Main declarations: `wasserstein1_empirical_pairwise_le_general`,
`lowerSemicontinuous_wasserstein1_empirical`, `measurable_wasserstein1_pathEmpirical`,
`aemeasurable_wasserstein1_pathEmpirical`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology Set

/-- The pairwise bound `W₁(N⁻¹∑δ_{P i}, N⁻¹∑δ_{Q i}) ≤ N⁻¹∑ dist(P i, Q i)` on a general metric
space with Borel `σ`-algebra (the proof of `wasserstein1_empirical_pairwise_le`, B.I7.7). -/
theorem wasserstein1_empirical_pairwise_le_general {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {N : ℕ} (P Q : Fin N → X) :
    wasserstein1 (empiricalMeasure P) (empiricalMeasure Q) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, dist (P i) (Q i)) := by
  unfold wasserstein1
  refine iSup_le ?_
  rintro ⟨g, hg1, Cg, hCg⟩
  have hgm : Measurable g := hg1.continuous.measurable
  rw [remark9_integral_empiricalMeasure P hgm, remark9_integral_empiricalMeasure Q hgm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg N))
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := hg1.dist_le_mul (P i) (Q i)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
  exact (le_abs_self _).trans h1

/-- The map `y ↦ W₁(N⁻¹∑δ_{P y i}, ν)` is lower semicontinuous when each `y ↦ P y i` is
continuous (`ν` arbitrary; the proof uses the triangle inequality and the pairwise bound). -/
theorem lowerSemicontinuous_wasserstein1_empirical {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] {N : ℕ} (P : Y → Fin N → X)
    (hP : ∀ i, Continuous fun y => P y i) (ν : Measure X) :
    LowerSemicontinuous (fun y => wasserstein1 (empiricalMeasure (P y)) ν) := by
  intro y t ht
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 ht
  -- the real function `x ↦ N⁻¹ ∑ dist (P y i) (P x i)` tends to `0` at `y`
  have h : ∀ i, Tendsto (fun x => dist (P y i) (P x i)) (𝓝 y) (𝓝 0) := fun i =>
    (tendsto_iff_dist_tendsto_zero.1 ((hP i).tendsto y)).congr (fun x => dist_comm _ _)
  have hG : Tendsto (fun x => (N : ℝ)⁻¹ * ∑ i, dist (P y i) (P x i)) (𝓝 y) (𝓝 0) := by
    have hs := tendsto_finsetSum (Finset.univ : Finset (Fin N)) (fun i _ => h i)
    simpa using hs.const_mul ((N : ℝ)⁻¹)
  filter_upwards [(tendsto_order.1 hG).2 (r : ℝ) (NNReal.coe_pos.2 hr0)] with x hx
  by_contra hle
  replace hle := not_lt.1 hle
  have h1 : wasserstein1 (empiricalMeasure (P y)) ν ≤
      wasserstein1 (empiricalMeasure (P y)) (empiricalMeasure (P x)) +
        wasserstein1 (empiricalMeasure (P x)) ν :=
    wasserstein1_triangle _ _ _
  have h2 := wasserstein1_empirical_pairwise_le_general (P y) (P x)
  have h3 : ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, dist (P y i) (P x i)) ≤ (r : ENNReal) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hx.le
  have h4 : wasserstein1 (empiricalMeasure (P y)) ν ≤ t + r :=
    calc wasserstein1 (empiricalMeasure (P y)) ν
        ≤ wasserstein1 (empiricalMeasure (P y)) (empiricalMeasure (P x)) +
            wasserstein1 (empiricalMeasure (P x)) ν := h1
      _ ≤ ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, dist (P y i) (P x i)) + t := add_le_add h2 hle
      _ ≤ (r : ENNReal) + t := add_le_add h3 le_rfl
      _ = t + r := add_comm _ _
  exact absurd hr (not_lt.2 h4)

/-- The integrand of the expectation in Remark 9 is measurable on the configuration space: the
map `Z₀ ↦ W₁(pathEmpirical T Φ Z₀, ν)` is lower semicontinuous, hence measurable (B.1.15). -/
theorem measurable_wasserstein1_pathEmpirical {ω β C₀ : ℝ} (T : ℝ) {N : ℕ} {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω (cutoffScale β N) C₀ Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (ν : Measure C(Set.Icc (0 : ℝ) T, Phase)) :
    Measurable (fun Z₀ : Config N => wasserstein1 (pathEmpirical T Φ Z₀) ν) := by
  have hcont : Continuous (fun q : ℝ × Config N => Φ q.1 q.2) :=
    continuous_particleFlow_of_isCutoffKernel hK hΦ
  have hP : ∀ i : Fin N, Continuous fun Z₀ : Config N => particlePath T Φ Z₀ i := by
    intro i
    have hu : Continuous (Function.uncurry fun (Z₀ : Config N) (t : Set.Icc (0 : ℝ) T) =>
        particlePath T Φ Z₀ i t) := by
      have e : (Function.uncurry fun (Z₀ : Config N) (t : Set.Icc (0 : ℝ) T) =>
          particlePath T Φ Z₀ i t) = fun p : Config N × Set.Icc (0 : ℝ) T => Φ (p.2 : ℝ) p.1 i := by
        funext p
        exact particlePath_apply hΦ p.1 i p.2
      rw [e]
      exact (continuous_apply i).comp (hcont.comp
        ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst))
    exact ContinuousMap.continuous_of_continuous_uncurry _ hu
  exact (lowerSemicontinuous_wasserstein1_empirical (fun Z₀ i => particlePath T Φ Z₀ i) hP ν).measurable

/-- **Remark 9, measurability** (rev3 L789-797; B.1.15): the integrand
`Z₀ ↦ W₁(pathEmpirical T Φ Z₀, Law(φ_{·,0}(Z)))` of `remark9_upper` is `initialLaw fin N`-a.e.
measurable, so the lower integral in `remark9_upper` is the Lebesgue integral. -/
theorem aemeasurable_wasserstein1_pathEmpirical {ω β C₀ : ℝ} (T : ℝ) {N : ℕ} {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω (cutoffScale β N) C₀ Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (φ : ℝ → ℝ → Phase → Phase) (fin : Phase → ℝ) :
    AEMeasurable (fun Z₀ : Config N => wasserstein1 (pathEmpirical T Φ Z₀) (vlasovPathLaw T φ fin))
      (initialLaw fin N) :=
  (measurable_wasserstein1_pathEmpirical T hK hΦ (vlasovPathLaw T φ fin)).aemeasurable

end CoulombCutoff

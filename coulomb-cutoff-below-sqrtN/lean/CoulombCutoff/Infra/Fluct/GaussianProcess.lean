module

public import CoulombCutoff.Infra.Fluct.HilbertCLT
public import CoulombCutoff.Infra.Fluct.Tightness
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Gaussian processes and convergence in law in `C([0,T], H)` (infrastructure I7)

Realises the passage from finite-dimensional convergence and tightness to convergence in law in
`C([0,T], H^{-r}(ℝ⁶))` of rev3 §7 (L2314-2315: "Kolmogorov's criterion gives tightness and undoing
the shear proves the convergence with the announced covariance", and the limit "the centred
Gaussian process `𝒵`" of Theorem 4, L319-326); node B.I7.4.

Lean form, in Mathlib terms:
* `IsGaussianProcessLaw μ`: the canonical process `t ↦ x(t)` on `(C([0,T], H), μ)` is a Gaussian
  process in the sense of `ProbabilityTheory.IsGaussianProcess` (all finite-dimensional laws are
  Gaussian);
* `restrictTimes I x = (x(t))_{t ∈ I}`, a continuous linear map to `I → H`;
* `convergence_in_law_C`: if the laws of `X_n` in `C([0,T], H)` are tight and, for every finite
  set `I` of times, the finite-dimensional laws converge weakly to `ν_I`, then the laws of `X_n`
  converge weakly (`TendstoInDistribution`) to a probability measure `μ` on `C([0,T], H)` with
  `μ ∘ restrictTimes_I⁻¹ = ν_I` for all `I`; if every `ν_I` is Gaussian then `μ` is a Gaussian
  process law.

Differs from the paper: the paper's covariance identification (`Cov_{f_in}(b_0^{t,φ},
b_0^{t',φ'})`, L324-326) is a statement about the specific limit and is part of B.7.7; here only
the general mechanism (tightness + finite-dimensional convergence) is stated. `H` is a complete
separable normed space with Borel `σ`-algebra, so that Prokhorov's theorem applies.

Bridges to the formulation of Theorem 4 (G47; `FluctLimitStatement` asks for `IsGaussian μ` on
`C([0,T], H^{-r})`, `∫ x dμ = 0`, and convergence as `∫ g(path) → ∫ g dμ` for bounded continuous
`g`):
* `isGaussian_of_isGaussianProcessLaw`: a probability measure on `C([0,T], H)` (`H` separable
  Banach) all of whose finite-dimensional laws are Gaussian is Gaussian (every continuous linear
  functional `L` is the pointwise limit of `L ∘ P_k`, `P_k` piecewise-linear interpolation at
  finitely many times, and limits of real Gaussian variables are Gaussian);
* `integral_eq_zero_of_forall_eval`: a Gaussian measure on `C([0,T], H)` (integrable by Fernique)
  whose one-time means `∫ x(t) dμ` vanish is centred (evaluation is continuous linear);
* `tendstoInDistribution_iff_tendsto_integral`: `TendstoInDistribution X atTop id P μ` is the
  convergence `∫ g(X_n) dP_n → ∫ g dμ` for all bounded continuous `g` (Mathlib's
  `tendstoInDistribution_iff_forall_integral_rclike_tendsto`; proved).

Main declarations: `IsGaussianProcessLaw`, `restrictTimes`, `convergence_in_law_C`,
`isGaussian_of_isGaussianProcessLaw`, `integral_eq_zero_of_forall_eval`,
`tendstoInDistribution_iff_tendsto_integral`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Filter Topology

/-- The restriction `x ↦ (x(t))_{t ∈ I}` of a path to a finite set of times (B.I7.4). -/
def restrictTimes {H : Type*} [NormedAddCommGroup H] {T : ℝ} (I : Finset (Set.Icc (0 : ℝ) T))
    (x : C(Set.Icc (0 : ℝ) T, H)) : I → H :=
  fun t => x t

/-- A Gaussian process law on `C([0,T], H)` (B.I7.4): the canonical process is Gaussian, i.e. all
its finite-dimensional distributions are Gaussian (`IsGaussianProcess`). -/
def IsGaussianProcessLaw {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H]
    {T : ℝ} [MeasurableSpace C(Set.Icc (0 : ℝ) T, H)]
    (μ : Measure C(Set.Icc (0 : ℝ) T, H)) : Prop :=
  IsGaussianProcess (fun (t : Set.Icc (0 : ℝ) T) (x : C(Set.Icc (0 : ℝ) T, H)) => x t) μ

/-- **Convergence in law in `C([0,T], H)` from tightness and finite-dimensional convergence**
(rev3 L2314-2315, Theorem 4 L319-326; B.I7.4); see the module docstring. -/
theorem convergence_in_law_C {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {T : ℝ} (hT : 0 < T)
    [MeasurableSpace C(Set.Icc (0 : ℝ) T, H)] [BorelSpace C(Set.Icc (0 : ℝ) T, H)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → C(Set.Icc (0 : ℝ) T, H)}
    (hmeas : ∀ n, Measurable (X n))
    (htight : IsTightMeasureSet (Set.range fun n => (P n).map (X n)))
    (ν : ∀ I : Finset (Set.Icc (0 : ℝ) T), ProbabilityMeasure (I → H))
    (hfidi : ∀ I : Finset (Set.Icc (0 : ℝ) T),
      TendstoInDistribution (fun n ω => restrictTimes I (X n ω)) atTop
        (id : (I → H) → (I → H)) P (ν I : Measure (I → H))) :
    ∃ μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, H),
      TendstoInDistribution X atTop (id : C(Set.Icc (0 : ℝ) T, H) → C(Set.Icc (0 : ℝ) T, H))
        P (μ : Measure C(Set.Icc (0 : ℝ) T, H)) ∧
      (∀ I : Finset (Set.Icc (0 : ℝ) T),
        (μ : Measure C(Set.Icc (0 : ℝ) T, H)).map (restrictTimes I) = (ν I : Measure (I → H))) ∧
      ((∀ I : Finset (Set.Icc (0 : ℝ) T), IsGaussian (ν I : Measure (I → H))) →
        IsGaussianProcessLaw (μ : Measure C(Set.Icc (0 : ℝ) T, H))) := by
  sorry

/-- **Gaussian finite-dimensional laws give a Gaussian measure on the path space** (B.I7.4, G47):
for `H` a separable Banach space, a probability measure on `C([0,T], H)` whose canonical process
is Gaussian (`IsGaussianProcessLaw`) is Gaussian (`IsGaussian`). -/
theorem isGaussian_of_isGaussianProcessLaw {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {T : ℝ} [MeasurableSpace C(Set.Icc (0 : ℝ) T, H)] [BorelSpace C(Set.Icc (0 : ℝ) T, H)]
    (μ : Measure C(Set.Icc (0 : ℝ) T, H)) [IsProbabilityMeasure μ]
    (h : IsGaussianProcessLaw μ) : IsGaussian μ := by
  sorry

/-- **Centring on the path space** (B.I7.4, G47): a Gaussian measure on `C([0,T], H)` (`H`
separable Banach; integrable by Fernique) whose one-time means vanish has mean `0`. -/
theorem integral_eq_zero_of_forall_eval {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {T : ℝ} [MeasurableSpace C(Set.Icc (0 : ℝ) T, H)] [BorelSpace C(Set.Icc (0 : ℝ) T, H)]
    (μ : Measure C(Set.Icc (0 : ℝ) T, H)) [IsGaussian μ]
    (h : ∀ t : Set.Icc (0 : ℝ) T, ∫ x, x t ∂μ = 0) : ∫ x, x ∂μ = 0 := by
  sorry

/-- **Convergence in distribution against bounded continuous functions** (B.I7.4, G47): the
formulation `∫ g(X_n) dP_n → ∫ g dμ` of `FluctLimitStatement` and `FluctYPathLimit` is
`TendstoInDistribution X atTop id P μ` (Mathlib's
`tendstoInDistribution_iff_forall_integral_rclike_tendsto` with `𝕜 = ℝ`). -/
theorem tendstoInDistribution_iff_tendsto_integral {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → E} (hX : ∀ n, AEMeasurable (X n) (P n))
    (μ : Measure E) [IsProbabilityMeasure μ] :
    TendstoInDistribution X atTop (id : E → E) P μ ↔
      ∀ g : BoundedContinuousFunction E ℝ,
        Tendsto (fun n => ∫ ω, g (X n ω) ∂(P n)) atTop (𝓝 (∫ x, g x ∂μ)) :=
  tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX aemeasurable_id

end CoulombCutoff

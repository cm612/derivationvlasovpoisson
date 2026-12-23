module

public import RieszChaos.Setting.Prelude
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Vlasov profiles and the base and strong hypotheses

This module records the Vlasov data and the hypothesis classes
`eq:vlasov` (TeX 88–92), `eq:base` (TeX 106–114) and `eq:strong`
(TeX 117–120) of `Coulomb-subcritical-rev1.tex`, under the standing
Riesz kernel of `eq:newton` (TeX 74–76).

Conventions recorded here:

* `spatialDensity f t x = ∫ v, f t (x, v)` is the marginal `ρ_t(x)`
  of TeX 90, and `rieszField α f t x = ∫ y, ρ_t(y) K(x - y)` is the
  convolution `E_t = K * ρ_t` of TeX 90 with the actual Riesz kernel
  `rieszKernel α` of `eq:newton`.
* `velocityScore f t z = ∇_v log f_t(z)` is the paper's velocity
  score `ψ_t` of TeX 111.  On a positive profile it is the genuine
  gradient of `log f_t` in the velocity variable; `BaseProfile`
  supplies positivity and smoothness below, and `BaseProfile.log_contDiff`
  and `BaseProfile.differentiableAt_log_velocity` record that the
  logarithm and score are non-junk.
* `IsClassicalVlasovOnInterval` is the interval version of the
  classical Vlasov solution predicate for the Riesz kernel and
  `∂_t f + v·∇_x f + E_t·∇_v f = 0` (TeX 88–90, 106–110).  Unlike
  Part A's `CoulombCutoff.IsClassicalVPSolution`, which uses the
  Coulomb kernel on all of `ℝ`, this predicate uses the general
  `rieszKernel α` and restricts time to `[0, T+1]`; the equation is
  stated with `fderivWithin` on the closed strip, which is the
  one-sided derivative at the endpoints and agrees with `fderiv` at
  interior times.  The integrability fields make the Bochner
  integrals in `ρ_t` and `E_t` genuine rather than junk values.
* `UniformSchwartz` is the uniform Schwartz class on `[0, T+1]` in
  the phase variable `(x, v)` (TeX 109–110): for every derivative
  order `n : ℕ` and every polynomial weight `⟨z⟩^k`, the full
  iterated derivative `iteratedFDeriv ℝ n (f t) z` is bounded
  uniformly in `t` and `z`.  Requiring all `n` and all `k` uses all
  multiindices, not a first-derivative proxy.
* `BaseProfile` is `eq:base` (TeX 106–114) together with the initial
  probability normalisation `∫ f_in = 1` of TeX 85; no other mass
  hypothesis (such as mass conservation at later times) is included.
* `StrongProfile` extends `BaseProfile` by `eq:strong` (TeX 117–120):
  every positive-order phase derivative of `log f_t` is uniformly
  bounded on `[0, T+1]`.
* The standing exponent range `1 < α < 3` of TeX 75 is not bundled
  into `BaseProfile`; it is supplied separately as `IsRieszExponent α`
  when the paper's theorem hypotheses are stated.  Existence of
  profiles is not asserted here.

Main declarations: `profileTimeInterval`, `spatialDensity`,
`rieszField`, `velocityScore`, `IsClassicalVlasovOnInterval`,
`UniformSchwartz`, `UniformBoundedLipschitz`,
`UniformBoundedLipschitzField`, `UniformBoundedLipschitzScore`,
`BaseProfile`, `UniformLogDerivativeBounds`, `StrongProfile`,
`BaseProfile.log_contDiff`, `BaseProfile.differentiableAt_log_velocity`.
-/

@[expose] public section

open MeasureTheory

namespace RieszChaos

/-- The time interval `[0, T+1]` on which `eq:base` and `eq:strong` are
assumed (TeX 106 and 118).  `T` is a positive time horizon in the paper. -/
def profileTimeInterval (T : ℝ) : Set ℝ := Set.Icc 0 (T + 1)

/-- The spatial density `ρ_t(x) = ∫_{ℝ³} f_t(x, v) dv` of `eq:vlasov`
(TeX 88–92, in particular line 90).  The integral is the Bochner
integral over velocity space; on a `BaseProfile` it is genuine by the
integrability fields of `IsClassicalVlasovOnInterval`. -/
noncomputable def spatialDensity (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : ℝ :=
  ∫ v : Pos, f t (x, v)

/-- The Riesz field `E_t = K * ρ_t` of `eq:vlasov` (TeX 88–92, line 90),
using the actual repulsive Riesz kernel `rieszKernel α` of `eq:newton`
(TeX 74–76):
`E_t(x) = ∫_{ℝ³} ρ_t(y) K(x - y) dy`. -/
noncomputable def rieszField (α : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, spatialDensity f t y • rieszKernel α (x - y)

/-- The velocity score `ψ_t(z) = ∇_v log f_t(z)` of `eq:base`
(TeX 106–114, line 111), where `z = (x, v)` and the gradient is with
respect to the velocity variable `v` at fixed position `x`.  Positivity
of `f_t` and smoothness in the velocity variable ensure this is a
genuine gradient; see `BaseProfile.log_contDiff` and
`BaseProfile.differentiableAt_log_velocity`. -/
noncomputable def velocityScore (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  if f t z = 0 then 0 else gradient (fun w : Pos => Real.log (f t (z.1, w))) z.2

/-- At a zero of the density the score is set to zero, as required by
`cor:zero` (TeX 2051–2052). -/
@[simp] lemma velocityScore_of_zero (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase)
    (hz : f t z = 0) : velocityScore f t z = 0 := by
  simp [velocityScore, hz]

/-- At a nonzero density the score is the velocity gradient of `log f`. -/
lemma velocityScore_of_ne_zero (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase)
    (hz : f t z ≠ 0) : velocityScore f t z =
      gradient (fun w : Pos => Real.log (f t (z.1, w))) z.2 := by
  simp [velocityScore, hz]

/-- At a positive density the score is the velocity gradient of `log f`. -/
lemma velocityScore_of_pos (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase)
    (hz : 0 < f t z) : velocityScore f t z =
      gradient (fun w : Pos => Real.log (f t (z.1, w))) z.2 :=
  velocityScore_of_ne_zero f t z (ne_of_gt hz)

/-- Classical solution of the Vlasov equation
`∂_t f + v·∇_x f + E_t·∇_v f = 0` on the interval `[0, T+1]` with the
Riesz field `E_t = K * ρ_t` of TeX 88–92 (see also TeX 106–110).

The equation is stated for the joint function `(t, z) ↦ f_t(z)` using
`fderivWithin` on the closed strip `[0, T+1] × Phase`; at interior
times this is the ordinary derivative, and at `t = 0`, `t = T+1` it is
the one-sided derivative.  The integrability fields are the explicit
well-definedness conditions for the density and field integrals. -/
structure IsClassicalVlasovOnInterval (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  /-- Joint `C¹` regularity in `(t, z)` on `[0, T+1] × Phase`
  (TeX 88–90, 106–110). -/
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2)
    ((profileTimeInterval T) ×ˢ Set.univ)
  /-- `f_t` is integrable in the phase variable for every `t ∈ [0, T+1]`
  (needed for the probability-density interpretation of TeX 85 and 90). -/
  integrable : ∀ t ∈ profileTimeInterval T, Integrable (f t)
  /-- Each velocity slice `v ↦ f_t(x, v)` is integrable, so that
  `spatialDensity f t x` is a genuine integral (TeX 90). -/
  spatialDensity_integrable : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
    Integrable (fun v : Pos => f t (x, v))
  /-- The convolution defining `rieszField α f t x` is integrable for
  every `t ∈ [0, T+1]` and `x : Pos` (TeX 90 and 74–76). -/
  field_integrable : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
    Integrable (fun y : Pos => spatialDensity f t y • rieszKernel α (x - y))
  /-- The Vlasov equation `∂_t f + v·∇_x f + E_t(x)·∇_v f = 0`
  evaluated at `(t, z)`, with tangent vector `(1, (v, E_t(x)))`
  (TeX 88–90, 106–110). -/
  equation : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
    fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
      ((profileTimeInterval T) ×ˢ Set.univ) (t, z)
      (1, (velocity z, rieszField α f t (position z))) = 0

/-- The zero density is a classical Vlasov solution on every interval
(TeX 88–92), proving `IsClassicalVlasovOnInterval` non-vacuous. -/
theorem exists_isClassicalVlasovOnInterval (α T : ℝ) :
    ∃ f : ℝ → Phase → ℝ, IsClassicalVlasovOnInterval α T f := by
  refine ⟨fun _ _ => 0, contDiffOn_const, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp
  · intro t ht x
    simp
  · intro t ht x
    simp [spatialDensity]
  · intro t ht z
    simp

/-- Uniform Schwartz bounds on `[0, T+1]` in the phase variables
`(x, v)` (TeX 106–110).

For every derivative order `n : ℕ` and every polynomial weight exponent
`k : ℕ`, there is a constant `C` such that for all `t ∈ [0, T+1]` and
all `z : Phase`,
`⟨z⟩^k * ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C`.

Here `iteratedFDeriv ℝ n (f t) z` is the full symmetric `n`-linear
phase derivative of `f_t` at `z`, whose norm controls every multiindex
coordinate derivative of order `n`; for `n = 0` its norm is `‖f_t(z)‖`
by `norm_iteratedFDeriv_zero`.  The `contDiff` field ensures the
iterated derivatives are genuine rather than junk values. -/
structure UniformSchwartz (T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  /-- Every time slice `f_t` is smooth in the phase variable
  (part of being Schwartz, TeX 109–110). -/
  contDiff : ∀ t ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (f t)
  /-- Uniform bounds for all phase derivatives with all polynomial
  weights on `[0, T+1]` (TeX 109–110). -/
  bound : ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C

/-- The zero time-dependent density satisfies `UniformSchwartz`
(TeX 109–110), so this predicate is non-vacuous. -/
theorem exists_uniformSchwartz (T : ℝ) : ∃ f : ℝ → Phase → ℝ, UniformSchwartz T f := by
  refine ⟨fun _ _ => 0, ?_, ?_⟩
  · intro t ht
    exact contDiff_const
  · intro n k
    refine ⟨0, le_rfl, ?_⟩
    intro t ht z
    simp

/-- Uniform boundedness and Lipschitz continuity on `[0, T+1]` in the
phase variables, with respect to the paper's Euclidean phase distance
`phaseDist` (TeX 111–112).  A single bound and a single Lipschitz
constant are uniform in `t ∈ [0, T+1]`. -/
structure UniformBoundedLipschitz (T : ℝ) (g : ℝ → Phase → Pos) : Prop where
  /-- Uniform boundedness in the phase variable (TeX 111–112). -/
  bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖g t z‖ ≤ C
  /-- Uniform Lipschitz continuity in the phase variable (TeX 111–112). -/
  lipschitz : ∃ L : ℝ, 0 ≤ L ∧
    ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖g t z - g t z'‖ ≤ L * phaseDist z z'

/-- The zero phase-dependent field satisfies `UniformBoundedLipschitz`
(TeX 111–112), proving non-vacuity of the predicate. -/
theorem exists_uniformBoundedLipschitz (T : ℝ) :
    ∃ g : ℝ → Phase → Pos, UniformBoundedLipschitz T g := by
  refine ⟨fun _ _ => 0, ⟨0, le_rfl, ?_⟩, ⟨0, le_rfl, ?_⟩⟩
  · intro t ht z
    simp
  · intro t ht z z'
    simp

/-- The field `E_t(x)` viewed as a function of the phase variable
`z = (x, v)`, uniformly bounded and Lipschitz in the phase variables
(TeX 111–112). -/
abbrev UniformBoundedLipschitzField (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  UniformBoundedLipschitz T (fun t z => rieszField α f t (position z))

/-- The velocity score `ψ_t(z) = ∇_v log f_t(z)`, uniformly bounded and
Lipschitz in the phase variables (TeX 111–112). -/
abbrev UniformBoundedLipschitzScore (T : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  UniformBoundedLipschitz T (velocityScore f)

/-- The base profile hypotheses `eq:base` on `[0, T+1]` (TeX 106–114),
together with initial mass one (TeX 85: `f_in` is a probability density
on `ℝ⁶`).  This is the only mass hypothesis: mass conservation at later
times is a consequence of the Vlasov equation and is not assumed here.

The fields are exactly: `T > 0`; `f_t > 0` on `[0, T+1]`; classical
solution of `eq:vlasov` with the Riesz field; uniform Schwartz bounds in
`(x, v)`; uniform bounded-Lipschitz bounds for `E_t` and `ψ_t`; and
`∫ f_0 = 1`. -/
structure BaseProfile (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  /-- The time horizon is positive, so `[0, T+1]` is a genuine interval
  and `t = 0` is included (TeX 106). -/
  hT : 0 < T
  /-- Positivity `f_t(z) > 0` for all `t ∈ [0, T+1]` and all phase
  points `z` (TeX 109).  In particular `log f_t` is genuine on the
  interval (TeX 111 and 118). -/
  positive : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 < f t z
  /-- `f` solves `eq:vlasov` classically in `(x, v)` on `[0, T+1]`
  (TeX 88–90, 106–110). -/
  classical : IsClassicalVlasovOnInterval α T f
  /-- `f` is uniformly Schwartz in `(x, v)` on `[0, T+1]`
  (TeX 109–110). -/
  schwartz : UniformSchwartz T f
  /-- `E_t` is uniformly bounded and Lipschitz in the phase variables
  (TeX 111–112). -/
  field_boundedLipschitz : UniformBoundedLipschitzField α T f
  /-- `ψ_t = ∇_v log f_t` is uniformly bounded and Lipschitz in the
  phase variables (TeX 111–112). -/
  score_boundedLipschitz : UniformBoundedLipschitzScore T f
  /-- Initial mass one: `f_in = f_0` is a probability density on `ℝ⁶`
  (TeX 85). -/
  initial_mass_one : (∫ z : Phase, f 0 z ∂(volume : Measure Phase)) = 1

/-- From `eq:base`, `log f_t` is smooth in the phase variables on
`[0, T+1]`: this follows from the uniform Schwartz smoothness and
positivity of `f_t` (TeX 109–111), so its iterated derivatives and the
velocity score are genuine. -/
lemma BaseProfile.log_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f) :
    ∀ t ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => Real.log (f t z)) := by
  intro t ht
  exact (h.schwartz.contDiff t ht).log (fun z => ne_of_gt (h.positive t ht z))

/-- On a `BaseProfile`, the velocity slice `w ↦ log f_t(x, w)` is
differentiable at `v = z.2`, so the velocity score `ψ_t = ∇_v log f_t`
of TeX 111 is a genuine gradient rather than a junk value. -/
lemma BaseProfile.differentiableAt_log_velocity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    DifferentiableAt ℝ (fun w : Pos => Real.log (f t (z.1, w))) z.2 := by
  have hlog : ContDiff ℝ (⊤ : ℕ∞) (fun z' : Phase => Real.log (f t z')) :=
    h.log_contDiff t ht
  have hdiff_phase : DifferentiableAt ℝ (fun z' : Phase => Real.log (f t z')) z :=
    (hlog.contDiffAt (x := z)).differentiableAt (by simp)
  have hlin : DifferentiableAt ℝ (fun w : Pos => (z.1, w)) z.2 := by
    fun_prop
  exact hdiff_phase.comp z.2 hlin

/-- The `eq:strong` derivative bound on `[0, T+1]` (TeX 117–120):
every positive-order phase derivative of `log f_t` is uniformly bounded
on `[0, T+1]`.

The bound is stated through the full iterated derivative
`iteratedFDeriv ℝ n (log f_t) z`, whose operator norm controls every
multiindex `∂_z^ν` with `|ν| = n`.  Used inside `StrongProfile` this is
genuine: `BaseProfile.log_contDiff` shows that `log f_t` is smooth in
the phase variable under `eq:base` (TeX 109–111). -/
structure UniformLogDerivativeBounds (T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  /-- Uniform bounds on all positive-order phase derivatives of
  `log f_t` on `[0, T+1]` (TeX 117–120). -/
  bound : ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (fun z' : Phase => Real.log (f t z')) z‖ ≤ C

/-- The constant-one density has zero logarithm and therefore satisfies
`UniformLogDerivativeBounds` (TeX 117–120). -/
theorem exists_uniformLogDerivativeBounds (T : ℝ) :
    ∃ f : ℝ → Phase → ℝ, UniformLogDerivativeBounds T f := by
  refine ⟨fun _ _ => 1, ?_⟩
  constructor
  intro n hn
  refine ⟨0, le_rfl, ?_⟩
  intro t ht z
  simp

/-- The strong profile hypotheses: `eq:base` together with `eq:strong`
(TeX 115–120).  It extends `BaseProfile` by the uniform bounds on every
positive-order phase derivative of `log f_t` on `[0, T+1]`. -/
structure StrongProfile (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop extends BaseProfile α T f where
  /-- Uniform bounds on all positive-order phase derivatives of
  `log f_t` on `[0, T+1]` (TeX 117–120). -/
  strong_log_derivatives : UniformLogDerivativeBounds T f

/-- Existence of a positive initial probability density satisfying both
`eq:base` and `eq:strong` locally in time for `1 < α ≤ 2` (TeX 117–126),
using the example class `f_in ∝ exp(-⟨z⟩ + u(z))`, with `u ∈ C_b^∞`. -/
theorem exists_strongProfile (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ (T : ℝ) (f : ℝ → Phase → ℝ), 0 < T ∧ StrongProfile α T f := by
  sorry

/-- Existence of a positive initial probability density satisfying
`eq:base` locally in time for `1 < α ≤ 2` (TeX 122–126), derived from the
strong example rather than asserted independently. -/
theorem exists_baseProfile (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ (T : ℝ) (f : ℝ → Phase → ℝ), 0 < T ∧ BaseProfile α T f := by
  rcases exists_strongProfile α hα1 hα2 with ⟨T, f, hT, hf⟩
  exact ⟨T, f, hT, hf.toBaseProfile⟩

end RieszChaos

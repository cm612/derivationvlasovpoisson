import Mathlib

/-!
# Part B: the statements of `Coulomb-subcritical-rev1.tex`

This file imports only Mathlib. It contains the definitions which the statements of Part B need, and those
statements, each ending with a deliberate `sorry`: the proofs are in the library `RieszChaos`
(`riesz-no-cutoff/lean`). The definitions have the names and bodies of the library; the lemmas which they use
are stated with `sorry` as well.

The README lists the statements with their labels in the manuscript.
-/

/-! Namespaces of the library which are opened below. -/
namespace CoulombCutoff
end CoulombCutoff
namespace RieszChaos.ProofsB
end RieszChaos.ProofsB
namespace RieszChaos.Proofs
end RieszChaos.Proofs
namespace RieszChaos.N2
end RieszChaos.N2
namespace RieszChaos.I1
end RieszChaos.I1

-- module RieszChaos.Setting.Prelude
section
section
namespace RieszChaos
/-- Physical space `ℝ³`, the space of particle positions `x` (TeX 73–76, 82). -/
abbrev Pos : Type := EuclideanSpace ℝ (Fin 3)

/-- Phase space `ℝ³ × ℝ³` with points `z = (x, v)` (TeX 73–76, 82). -/
abbrev Phase : Type := Pos × Pos

/-- Configurations of `N` particles in phase space, `Z = (z_i)_{i=1}^N`
(TeX 82–83). -/
abbrev Config (N : ℕ) : Type := Fin N → Phase

/-- The position projection `z = (x, v) ↦ x` of a phase point (TeX 73–74, 82). -/
def position (z : Phase) : Pos := z.1

/-- The velocity projection `z = (x, v) ↦ v` of a phase point (TeX 73–74, 82). -/
def velocity (z : Phase) : Pos := z.2

/-- The position of particle `i` in a configuration `Z` (TeX 73–74, 82–83). -/
def configPosition {N : ℕ} (Z : Config N) (i : Fin N) : Pos := position (Z i)

/-- The velocity of particle `i` in a configuration `Z` (TeX 73–74, 82–83). -/
def configVelocity {N : ℕ} (Z : Config N) (i : Fin N) : Pos := velocity (Z i)

/-- The squared Euclidean norm `|z|² = |x|² + |v|²` on phase space (TeX 83). -/
noncomputable def phaseNormSq (z : Phase) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

/-- The Euclidean norm `|z| = (|x|² + |v|²)^{1/2}` on phase space (TeX 83). -/
noncomputable def phaseNorm (z : Phase) : ℝ := Real.sqrt (phaseNormSq z)

/-- The Euclidean distance `|z - z'|` on phase space induced by `phaseNorm`
(TeX 83; used for particle separations as in TeX 74). -/
noncomputable def phaseDist (z z' : Phase) : ℝ := phaseNorm (z - z')

/-- The Japanese bracket `⟨z⟩ = (1 + |z|²)^{1/2}` (TeX 83; also used at
TeX 123, 2069, 2487). -/
noncomputable def japaneseBracket (z : Phase) : ℝ := Real.sqrt (1 + phaseNormSq z)

/-- The Riesz exponent range `1 < α < 3` of `eq:newton` (TeX 75). -/
def IsRieszExponent (α : ℝ) : Prop := 1 < α ∧ α < 3

/-- The repulsive Riesz kernel `K(x) = |x|^{-(1+α)} x = x / |x|^{1+α}` of
`eq:newton` (TeX 74–76). The definition is total: at `x = 0` it is set to the
explicit junk value `0` (the kernel is only evaluated at nonzero separations
in the paper). -/
noncomputable def rieszKernel (α : ℝ) (x : Pos) : Pos :=
  if x = 0 then 0 else (‖x‖ ^ (-(1 + α))) • x

/-- The standing cutoff class of TeX 389–391: `χ : ℝ → ℝ` is smooth on
`[0, ∞)`, non-increasing on `[0, ∞)`, equal to one on `[0, 1]` and equal to
zero on `[2, ∞)`. -/
structure SmoothCutoff (χ : ℝ → ℝ) : Prop where
  /-- `χ` is smooth on `[0, ∞)` (TeX 389–390). -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) χ (Set.Ici 0)
  /-- `χ` is non-increasing on `[0, ∞)` (TeX 389–390). -/
  antitoneOn : AntitoneOn χ (Set.Ici 0)
  /-- `χ` equals one on `[0, 1]` (TeX 390). -/
  eq_one : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → χ r = 1
  /-- `χ` equals zero on `[2, ∞)` (TeX 390). -/
  eq_zero : ∀ r : ℝ, 2 ≤ r → χ r = 0

/-- The regularised kernel `K^R(x) = K(x) (1 - χ(|x|/R))` of TeX 391–393
for `R > 0`. The definition is total: outside its stated domain (`R ≤ 0`)
it is set to `0`. -/
noncomputable def regularisedKernel (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (x : Pos) : Pos :=
  if 0 < R then (1 - χ (‖x‖ / R)) • rieszKernel α x else 0

/-- The collision set in `Config N`: configurations in which two distinct
particles have the same position (TeX 80–82, "initial collision set"). -/
def collisionSet (N : ℕ) : Set (Config N) :=
  {Z | ∃ i j : Fin N, i ≠ j ∧ position (Z i) = position (Z j)}

/-- A configuration is collision-free when all particle positions are
pairwise distinct (TeX 80–82). -/
def IsCollisionFree {N : ℕ} (Z : Config N) : Prop :=
  ∀ i j : Fin N, i ≠ j → position (Z i) ≠ position (Z j)

end RieszChaos
end
end

-- module RieszChaos.Setting.ProfileDefs
section
section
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

/-- The strong profile hypotheses: `eq:base` together with `eq:strong`
(TeX 115–120).  It extends `BaseProfile` by the uniform bounds on every
positive-order phase derivative of `log f_t` on `[0, T+1]`. -/
structure StrongProfile (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop extends BaseProfile α T f where
  /-- Uniform bounds on all positive-order phase derivatives of
  `log f_t` on `[0, T+1]` (TeX 117–120). -/
  strong_log_derivatives : UniformLogDerivativeBounds T f

end RieszChaos
end
end

-- module RieszChaos.Infra.Schatten
section
section
namespace RieszChaos
open MeasureTheory
open scoped InnerProduct InnerProductSpace
universe u
section OperatorLayer
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- A bounded real operator `A : E →L[ℝ] E` on a real Hilbert space `E` is
Hilbert–Schmidt if there exists a Hilbert basis `b` (indexed by a subtype
`w : Set E`) for which the squared norms `‖A (b i)‖²` are summable.
This is the existential-basis characterisation; basis independence is recorded
as the lemma `hsNormSqAlong_eq_of_basis`. (TeX 184–186, 476–481.) -/
def IsHilbertSchmidt (A : E →L[ℝ] E) : Prop :=
  ∃ w : Set E, ∃ b : HilbertBasis w ℝ E, Summable fun i : w => ‖A (b i)‖ ^ 2

/-- Squared Hilbert–Schmidt norm along a fixed Hilbert basis `b`:
`∑' i, ‖A (b i)‖²`. This total definition uses Mathlib's `tsum` convention
(value `0` if the family is not summable); it is used only with `Summable`
hypotheses. (TeX 184–186, 476–481.) -/
noncomputable def hsNormSqAlong {ι : Type*} (b : HilbertBasis ι ℝ E) (A : E →L[ℝ] E) : ℝ :=
  ∑' i, ‖A (b i)‖ ^ 2

/-- The Hilbert-basis datum (index subtype and basis) selected from a proof of
`IsHilbertSchmidt A` by classical choice. (TeX 184–186, 476–481.) -/
noncomputable def hsBasisData (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    Σ w : Set E, HilbertBasis w ℝ E :=
  let h : ∃ w : Set E, ∃ b : HilbertBasis w ℝ E,
      Summable fun i : w => ‖A (b i)‖ ^ 2 := hA
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩

/-- The Hilbert basis selected from a proof of `IsHilbertSchmidt A` by classical
choice. (TeX 184–186, 476–481.) -/
noncomputable def hsBasis (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    HilbertBasis (hsBasisData A hA).1 ℝ E :=
  (hsBasisData A hA).2

/-- Squared Hilbert–Schmidt norm of a Hilbert–Schmidt operator `A`, computed in
the basis `hsBasis A hA` chosen from the proof of `IsHilbertSchmidt A`.
(TeX 184–186, 476–481.) -/
noncomputable def hsNormSq (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) : ℝ :=
  hsNormSqAlong (hsBasis A hA) A

/-- The Hilbert–Schmidt norm `‖A‖_HS = (∑' i, ‖A (b i)‖²)^{1/2}` of a
Hilbert–Schmidt operator `A`. (TeX 184–186, 476–481.) -/
noncomputable def hsNorm (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) : ℝ :=
  Real.sqrt (hsNormSq A hA)

variable {ι ι' : Type*}
/-- A bounded real operator `A` belongs to the Schatten class `S_4` if and only
if its adjoint composite `A† ∘L A` is Hilbert–Schmidt. Equivalently
`tr((A†A)²) < ∞`, and `‖A‖_{S_4} = ‖A†A‖_HS^{1/2}`. For integral operators on
`L²(μ)` this is the Schatten `S_4` notion of TeX 475–494. (TeX 475–482,
489–493.) -/
def IsSchatten4 [CompleteSpace E] (A : E →L[ℝ] E) : Prop :=
  IsHilbertSchmidt (A† ∘L A)

/-- The Schatten `S_4` norm `‖A‖_{S_4} = ‖A† ∘L A‖_HS^{1/2}` of an `S_4`
operator. (TeX 476–481, 492–493.) -/
noncomputable def schatten4Norm [CompleteSpace E] (A : E →L[ℝ] E) (hA : IsSchatten4 A) : ℝ :=
  Real.sqrt (hsNorm (A† ∘L A) hA)

end OperatorLayer
section KernelLayer
variable {X : Type*} [MeasurableSpace X]
/-- A bounded operator on `L²(μ)` represented by an integral kernel with
measure `μ`: for every `f ∈ L²(μ)`, `(T f)(x) = ∫ y, K(x,y) f(y) dμ(y)` for
`μ`-almost every `x`. In the intended applications, the Hilbert–Schmidt
hypothesis on `K` makes the displayed Bochner integral absolutely convergent
for `μ`-almost every `x`. (TeX 172–180.) -/
def RepresentsIntegralOperator {μ : Measure X} (K : X → X → ℝ)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ f : Lp ℝ 2 μ, ∀ᵐ x ∂μ,
    (T f : X → ℝ) x = ∫ y, K x y * (f : X → ℝ) y ∂μ

end KernelLayer
end RieszChaos
end
end

-- module RieszChaos.Setting.Linearised
section
section
open MeasureTheory
open scoped InnerProduct InnerProductSpace NNReal ENNReal
namespace RieszChaos
/-- The one-particle density measure `f_t dz` on phase space, with density
`f_t` with respect to Lebesgue measure (TeX 85–93 and 176–180). This is the
total `Measure.withDensity` construction, matching the convention of the
measures layer (`oneParticleMeasure (f t)`). -/
noncomputable def vlasovMeasure (f : ℝ → Phase → ℝ) (t : ℝ) : Measure Phase :=
  volume.withDensity (fun z : Phase => ENNReal.ofReal (f t z))

/-- The characteristic vector field `(v, E_t(x))` of the Vlasov equation
`eq:vlasov` (TeX 88–92), using the Riesz field `E_t = K * ρ_t` of
`RieszChaos.Profile`. -/
noncomputable def vlasovField (α : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Phase :=
  (velocity z, rieszField α f t (position z))

/-- `Φ : ℝ → ℝ → Phase → Phase` is a two-time characteristic family
`Φ_{t,s}` of the Riesz Vlasov equation on the interval `[0,T+1]`
(TeX 168–171): `Φ t s z` is the position at time `t` of the
characteristic which is at `z` at time `s`. -/
structure IsVlasovCharacteristicFamily (α T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : Prop where
  /-- `Φ_{s,s} = id` for `s ∈ [0,T+1]` (TeX 168–171). -/
  identity : ∀ s ∈ profileTimeInterval T, ∀ z : Phase, Φ s s z = z
  /-- Two-parameter composition `Φ_{t,s} ∘ Φ_{s,r} = Φ_{t,r}` on
  `[0,T+1]` (TeX 168–171). -/
  composition : ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T,
    ∀ r ∈ profileTimeInterval T, ∀ z : Phase, Φ t s (Φ s r z) = Φ t r z
  /-- Joint `C¹` regularity in time and phase on `[0,T+1] × Phase`, needed
  when differentiating test functions along characteristics (TeX 168–171,
  196–200). -/
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ p.1 0 p.2)
    ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase))
  /-- Joint `C¹` regularity of the backward characteristic `Φ_{0,t}` in
  time and phase, used by the empirical field (TeX 168–171, 181–182,
  196–200). -/
  contDiffOn_backward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ 0 p.1 p.2)
    ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase))
  /-- Forward characteristic ODE `∂_t Φ_{t,s} z = (v, E_t(x))` evaluated at
  `Φ_{t,s} z`, in the within-interval form on `[0,T+1]` (TeX 88–92,
  168–171; compare `IsClassicalVlasovOnInterval.equation` in
  `RieszChaos.Setting.Profile`). -/
  deriv : ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
    HasDerivWithinAt (fun r : ℝ => Φ r s z) (vlasovField α f t (Φ t s z))
      (profileTimeInterval T) t

/-- A two-time characteristic family of the Riesz Vlasov equation on
`[0,T+1]` which additionally pushes the initial density `f_0 dz` forward
to `f_t dz` (Liouville transport of `eq:vlasov`, TeX 88–92, 168–178).
This is the fixed initial Vlasov frame used in `eq:linear`. -/
structure IsVlasovFrame (α T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : Prop where
  /-- `Φ` is a two-time characteristic family of `(v, E_t(x))`
  (TeX 168–171). -/
  characteristics : IsVlasovCharacteristicFamily α T f Φ
  /-- The forward characteristic `Φ_{t,0}` pushes `f_0 dz` to `f_t dz`
  (TeX 88–92, 168–178). -/
  pushes_measure : ∀ t ∈ profileTimeInterval T,
    MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t)
  /-- The backward characteristic `Φ_{0,t}` pushes `f_t dz` back to
  `f_0 dz` (TeX 88–92, 168–178). -/
  pushes_measure_backward : ∀ t ∈ profileTimeInterval T,
    MeasurePreserving (Φ 0 t) (vlasovMeasure f t) (vlasovMeasure f 0)

/-- The backward characteristic `Φ_{0,t}` from time `t` to the initial time
`0`; a test `a` at time `t` stands for `a ∘ Φ_{0,t}` in physical variables
(TeX 169–171). -/
def backwardCharacteristic (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) : Phase → Phase :=
  Φ 0 t

/-- The physical force-kernel factor `K(x - x') - E_t(x)` of `eq:linear`
(TeX 172–175), with the Riesz kernel `K = rieszKernel α` and the Riesz
field `E_t = rieszField α f t` of `RieszChaos.Profile` (TeX 74–76,
88–92). -/
noncomputable def linearisedForceKernel (α : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (z z' : Phase) : Pos :=
  rieszKernel α (position z - position z') - rieszField α f t (position z)

/-- The physical linearised Vlasov kernel
`T_t(z,z') = ψ_t(z) · (K(x - x') - E_t(x))` of `eq:linear` (TeX 172–175),
using the actual velocity score `ψ_t = ∇_v log f_t` and Riesz field `E_t`
of `RieszChaos.Setting.Profile` (TeX 88–92, 106–114). -/
noncomputable def linearisedKernel (α : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (z z' : Phase) : ℝ :=
  ⟪velocityScore f t z, linearisedForceKernel α f t z z'⟫_ℝ

/-- The pulled-back linearised kernel in the fixed initial Vlasov frame
(TeX 168–180): `T_t(Φ_{t,0} z, Φ_{t,0} z')` with respect to the fixed
measure `f_0 dz`. A test `a` at time `t` stands for `a ∘ Φ_{0,t}` in
physical variables (TeX 169–171). -/
noncomputable def pulledBackKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  linearisedKernel α f t (Φ t 0 z) (Φ t 0 z')

/-- The transposed (adjoint) kernel `K^*(z,z') = K(z',z)` (TeX 176–188,
376–382). For an integral operator with kernel `K` with respect to `μ`,
the `L²(μ)`-adjoint is represented by this transposed kernel. -/
def transposedKernel (K : Phase → Phase → ℝ) : Phase → Phase → ℝ :=
  fun z z' => K z' z

/-- The symmetric kernel `b_s = T_s + T_s^*` at the kernel level
(TeX 376–382): `b_s(z,z') = T_s(z,z') + T_s(z',z)`. -/
noncomputable def symmetrisedKernel (K : Phase → Phase → ℝ) : Phase → Phase → ℝ :=
  fun z z' => K z z' + transposedKernel K z z'

/-- For a kernel family `K_s`, the kernel `b_s(z,z') = K_s(z,z') + K_s(z',z)`
of TeX 376–382. -/
noncomputable def bKernel (K : ℝ → Phase → Phase → ℝ) (s : ℝ) : Phase → Phase → ℝ :=
  symmetrisedKernel (K s)

/-- Separate centring of a two-point kernel `P` with respect to a
one-particle measure `μ` (TeX 176–180, 380–382): both one-variable
integrals vanish. For `μ = f_t dz` this is the separate centring under
the product law `G_t = f_t^{⊗ N}`. -/
def IsSeparatelyCentredKernel (μ : Measure Phase) (P : Phase → Phase → ℝ) : Prop :=
  (∀ z : Phase, ∫ z' : Phase, P z z' ∂μ = 0) ∧
    (∀ z' : Phase, ∫ z : Phase, P z z' ∂μ = 0)

/-- The regularised Riesz field `E_t^R = K^R * ρ_t` of TeX 389–393,
where `K^R = regularisedKernel α χ R` is the cutoff kernel and `ρ_t` is
the spatial density of `f_t` from `RieszChaos.Profile`. This is the
centring field corresponding to the regularised kernel; `f_t` is kept
fixed. -/
noncomputable def regularisedRieszField (α : ℝ) (χ : ℝ → ℝ) (R : ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, spatialDensity f t y • regularisedKernel α χ R (x - y)

/-- The regularised force-kernel factor `K^R(x - x') - E_t^R(x)` of
TeX 389–393. -/
noncomputable def regularisedForceKernel (α : ℝ) (χ : ℝ → ℝ) (R : ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (z z' : Phase) : Pos :=
  regularisedKernel α χ R (position z - position z') -
    regularisedRieszField α χ R f t (position z)

/-- The regularised linearised kernel
`T_t^R(z,z') = ψ_t(z) · (K^R(x - x') - E_t^R(x))` of TeX 389–393:
both the Riesz kernel and its centring field are replaced, while `f_t`
and the characteristics are kept fixed. -/
noncomputable def regularisedLinearisedKernel (α : ℝ) (χ : ℝ → ℝ) (R : ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (z z' : Phase) : ℝ :=
  ⟪velocityScore f t z, regularisedForceKernel α χ R f t z z'⟫_ℝ

/-- The pulled-back regularised kernel in the fixed initial Vlasov frame,
using the same characteristic `Φ_{t,0}` as the unregularised problem
(TeX 389–393: `f_s` and its characteristics are kept fixed). -/
noncomputable def regularisedPulledBackKernel (α : ℝ) (χ : ℝ → ℝ) (R : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  regularisedLinearisedKernel α χ R f t (Φ t 0 z) (Φ t 0 z')

section OperatorAlgebra
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- The time-`t` propagator `U_t := U_{t,0}` from the initial time
(TeX 172–175). -/
noncomputable def U_t (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  U t 0

/-- `A_t := U_t^* U_t - I` of TeX 188–192. -/
noncomputable def A_t (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  (U_t U t)† ∘L (U_t U t) - 1

/-- `Σ_t := U_t U_t^*` of TeX 143 and 189–192. -/
noncomputable def Sigma_t (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  (U_t U t) ∘L (U_t U t)†

/-- `P^R_{s,t} := I - (U^R_{t,s})^* U^R_{t,s}` of TeX 501–505. -/
noncomputable def P_R (UR : ℝ → ℝ → E →L[ℝ] E) (s t : ℝ) : E →L[ℝ] E :=
  1 - (UR t s)† ∘L (UR t s)

/-- `A_t^R := -P^R_{0,t}` of TeX 501–505. -/
noncomputable def A_t_R (UR : ℝ → ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  - P_R UR 0 t

/-- The adjoint-symmetrised generator `b_s := T_s + T_s^*` of
TeX 376–382. Applied to the regularised family it gives
`b_s^R = T_s^R + (T_s^R)^*` of TeX 501–505. -/
noncomputable def b_s (T : ℝ → E →L[ℝ] E) (s : ℝ) : E →L[ℝ] E :=
  T s + (T s)†

/-- `J_t := ∫_0^t b_s ds` of TeX 376–379, as a genuine Bochner interval
integral in the Banach space `E →L[ℝ] E`; its integrability is recorded
in `intervalIntegrable_b_s` below. -/
noncomputable def J_t (T : ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  ∫ s in (0 : ℝ)..t, b_s T s

end OperatorAlgebra
/-- Interface for a bounded two-parameter propagator `U_{t,s}` on real
`L²(μ)` over a time set `S`, solving the forward integral equation of
the linearised Vlasov equation `eq:linear` (TeX 172–180, 484–494), with
generator `T_t` represented by the integral kernels `K_t`
(TeX 176–180). The paper uses `S = profileTimeInterval T` (TeX 168–171,
496–505); the global version is `S = Set.univ`.

The forward equation `∂_t U = -T_t U` is stated in its equivalent
integral form `U_{t,s} = I - ∫_s^t T_r U_{r,s} dr`; the field
`integrable` records that this is a genuine Bochner interval integral.
Two-parameter composition and the identity at equal times imply that
`U_{s,t}` is a bounded inverse of `U_{t,s}` (see
`IsLinearisedPropagator.inverse`). -/
structure IsLinearisedPropagator {μ : Measure Phase} (S : Set ℝ)
    (K : ℝ → Phase → Phase → ℝ)
    (T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) : Prop where
  /-- `U_{s,s} = I` for `s ∈ S` (TeX 172–175). -/
  identity : ∀ s ∈ S, U s s = 1
  /-- Two-parameter composition `U_{t,s} ∘ U_{s,r} = U_{t,r}` for
  `t,s,r ∈ S` (TeX 158–166, 172–175). -/
  composition : ∀ t ∈ S, ∀ s ∈ S, ∀ r ∈ S, U t s ∘L U s r = U t r
  /-- Forward integral equation `U_{t,s} = I - ∫_s^t T_r U_{r,s} dr` for
  `s,t ∈ S` (TeX 172–175, 490–494). -/
  integral_eq : ∀ s ∈ S, ∀ t ∈ S, ∀ f : Lp ℝ 2 μ,
    U t s f = f - ∫ r in s..t, T r (U r s f)
  /-- Genuine Bochner integrability of the integrand in the forward
  integral equation for `s,t ∈ S` (TeX 376–379, 490–494). -/
  integrable : ∀ s ∈ S, ∀ t ∈ S, ∀ f : Lp ℝ 2 μ,
    IntervalIntegrable (fun r : ℝ => T r (U r s f)) volume s t
  /-- `T_t` is represented by the kernel `K_t` for `μ` and `t ∈ S`
  (TeX 176–180). -/
  represents : ∀ t ∈ S, RepresentsIntegralOperator (K t) (T t)

/-- A real kernel with measurability and the two Schur row/column bounds.
The bounds use lintegrals, so a nonintegrable kernel cannot pass through the
real-integral junk convention. -/
structure IsSchurKernel (μ : Measure Phase) (K : Phase → Phase → ℝ) : Prop where
  measurable : Measurable (Function.uncurry K)
  row : ∃ C : ℝ≥0, ∀ᵐ z ∂μ, ∫⁻ z' : Phase, ‖K z z'‖ₑ ∂μ ≤ C
  column : ∃ C : ℝ≥0, ∀ᵐ z' ∂μ, ∫⁻ z : Phase, ‖K z z'‖ₑ ∂μ ≤ C

/-- The Vlasov frame and linearised propagator under `eq:base`, without the
spectral-resolution field needed only for the Gaussian scalar terms.  This
lighter package remains valid at `α = 2`, where the covariance defect need
not be Hilbert–Schmidt. -/
structure LinearisedPropagatorData (α T : ℝ) (f : ℝ → Phase → ℝ) where
  [finiteMeasure : IsFiniteMeasure (vlasovMeasure f 0)]
  Φ : ℝ → ℝ → Phase → Phase
  Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  Ufam : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  frame : IsVlasovFrame α T f Φ
  T_continuous : ContinuousOn Tfam (profileTimeInterval T)
  propagator : IsLinearisedPropagator (profileTimeInterval T)
    (pulledBackKernel α f Φ) Tfam Ufam
  /-- The pulled-back kernel is separately centred with respect to the fixed
  initial Vlasov measure `f_0 dz` (TeX 168–180, 380–382). -/
  kernel_centred : ∀ t ∈ profileTimeInterval T,
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t)
  /-- The pulled-back kernel satisfies the finite Schur row/column bounds on
  `[0,T+1]` (TeX 176–181). -/
  kernel_schur : ∀ t ∈ profileTimeInterval T,
    IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t)

/-- A bounded operator on `Lp ℝ 2 μ` kills constants if it sends every
constant function to zero (TeX 134–138, 176–180, 380–382). -/
def KillsConstants {μ : Measure Phase} [IsFiniteMeasure μ]
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ c : ℝ, A (Lp.const 2 μ c) = 0

/-- A bounded operator on `Lp ℝ 2 μ` fixes constants if it acts as the
identity on the constant functions; this is the constant extension which
does not alter the centred subspace `L²₀` (TeX 134–138, 169–171). -/
def FixesConstants {μ : Measure Phase} [IsFiniteMeasure μ]
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ c : ℝ, A (Lp.const 2 μ c) = Lp.const 2 μ c

/-- If a kernel is separately centred, then any bounded integral operator
representing it kills constants (TeX 134–138, 176–180, 380–382). -/
theorem RepresentsIntegralOperator.killsConstants {μ : Measure Phase}
    [IsFiniteMeasure μ] {K : Phase → Phase → ℝ} (hK : IsSeparatelyCentredKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    KillsConstants T := sorry

end RieszChaos
end
end

-- module RieszChaos.Setting.ParticleFlow
section
section
open MeasureTheory
namespace RieszChaos
/-- The acceleration of particle `i`,
`𝔞_i = (1/N) ∑_{j ≠ i} K(x_i - x_j)`, where `K = rieszKernel α` is the
repulsive Riesz kernel of TeX 74–76 (`Coulomb-subcritical-rev1.tex`,
TeX 73–76). The sum is over `Finset.univ.erase i`; at `N = 0` there is no
index `i`, and at `N = 1` the sum is empty. -/
noncomputable def rieszAcceleration {N : ℕ} (α : ℝ) (Z : Config N) (i : Fin N) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
    rieszKernel α (configPosition Z i - configPosition Z j)

/-- The vector field of the Riesz particle system on `Config N`:
`Z = (z_i) ↦ (ẋ_i, v̇_i) = (v_i, 𝔞_i)` (`Coulomb-subcritical-rev1.tex`,
TeX 73–76). -/
noncomputable def rieszParticleField {N : ℕ} (α : ℝ) (Z : Config N) : Config N :=
  fun i => (configVelocity Z i, rieszAcceleration α Z i)

/-- Total function `S : ℝ → Config N → Config N` is a flow of the Riesz
particle system `eq:newton` off the initial collision set
(`Coulomb-subcritical-rev1.tex`, TeX 73–82).

The paper asserts that the flow `S_t` is globally defined and preserves
volume off the initial collision set (TeX 80–82). Accordingly every
dynamical and measure-theoretic assertion below is made for collision-free
initial configurations; the value of `S` on `collisionSet N` is an arbitrary
totalisation, chosen so that it does not interfere with the assertions on the
complement. In particular, the volume preservation is stated for Lebesgue
measure restricted to `(collisionSet N)ᶜ`, exactly as in the paper, and no
claim is made at colliding initial data, where the total convention
`K(0) = 0` is not the physical force.

The ODE field is evaluated at `S t Z`, matching the forward flow convention:
`d/dt S_t Z = F(S_t Z)` (TeX 74). The group law is stated in the same
convention: `S (s + t) Z = S s (S t Z)` for collision-free `Z` (TeX 81–82). -/
structure IsRieszParticleFlow {N : ℕ} (α : ℝ) (S : ℝ → Config N → Config N) : Prop where
  /-- `S_0 = id` (`Coulomb-subcritical-rev1.tex`, TeX 81–82). -/
  zero : ∀ Z : Config N, S 0 Z = Z
  /-- Each time-`t` map is Borel measurable, for pushforward of the initial
  law (`Coulomb-subcritical-rev1.tex`, TeX 81–82, 93–95). -/
  measurable : ∀ t : ℝ, Measurable (S t)
  /-- The Newtonian ODE `ẋ_i = v_i`, `v̇_i = 𝔞_i` off collisions
  (`Coulomb-subcritical-rev1.tex`, TeX 73–76, 80–82): at every time `t` and
  for every collision-free initial configuration `Z`,
  `s ↦ S s Z` has derivative `rieszParticleField α (S t Z)`. -/
  deriv : ∀ (t : ℝ) (Z : Config N), IsCollisionFree Z →
    HasDerivAt (fun s : ℝ => S s Z) (rieszParticleField α (S t Z)) t
  /-- The flow preserves collision-freeness for all times
  (`Coulomb-subcritical-rev1.tex`, TeX 78–82). -/
  preserves_collisionFree : ∀ (t : ℝ) (Z : Config N), IsCollisionFree Z →
    IsCollisionFree (S t Z)
  /-- The flow group law off the initial collision set
  (`Coulomb-subcritical-rev1.tex`, TeX 81–82):
  `S_{s+t} Z = S_s (S_t Z)` for collision-free `Z`. -/
  flow_add : ∀ (s t : ℝ) (Z : Config N), IsCollisionFree Z →
    S (s + t) Z = S s (S t Z)
  /-- Off-collision volume preservation: for every `t`, `S_t` pushes Lebesgue
  measure restricted to the complement of the initial collision set to
  itself (`Coulomb-subcritical-rev1.tex`, TeX 81–82). -/
  volume_preserving : ∀ t : ℝ,
    MeasurePreserving (S t) ((volume : Measure (Config N)).restrict (collisionSet N)ᶜ)
      ((volume : Measure (Config N)).restrict (collisionSet N)ᶜ)

end RieszChaos
end
end

-- module RieszChaos.Setting.Measures
section
section
open MeasureTheory
open scoped BigOperators
namespace RieszChaos
/-- The one-particle density measure `f dz` on phase space, with density
`f` with respect to Lebesgue measure (TeX 85–93; `f_in dz` of TeX 85–86
is `oneParticleMeasure f_in`).  It is the total `Measure.withDensity`
construction, so negative or non-measurable `f` produces junk values; the
lemmas below expose the needed measurability and nonnegativity. -/
noncomputable def oneParticleMeasure (f : Phase → ℝ) : Measure Phase :=
  volume.withDensity (fun z => ENNReal.ofReal (f z))

/-- The `N`-fold product measure `μ^{⊗N}` on `Config N = Fin N → Phase`
(TeX 93: `G_t := f_t^{⊗N}`). -/
noncomputable def productMeasure (μ : Measure Phase) (N : ℕ) : Measure (Config N) :=
  Measure.pi (fun _ : Fin N => μ)

/-- The initial product law `G_0 = f_in^{⊗N}` of `N` independent
particles (TeX 93, with `f_0 = f_in` at TeX 91). -/
noncomputable def initialProductLaw (fin : Phase → ℝ) (N : ℕ) : Measure (Config N) :=
  productMeasure (oneParticleMeasure fin) N

/-- The time-`t` product law `G_t = f_t^{⊗N}` (TeX 93). -/
noncomputable def productLaw (f : ℝ → Phase → ℝ) (t : ℝ) (N : ℕ) : Measure (Config N) :=
  productMeasure (oneParticleMeasure (f t)) N

/-- Pushforward of a configuration law along an arbitrary total map
(TeX 94: `F_t = (S_t)_# G_0`).  No measurability or flow property is
imposed here; `Measure.map` is total and takes a junk value when the map
is not almost everywhere measurable. -/
noncomputable def pushforwardLaw {N : ℕ} (S : Config N → Config N)
    (μ : Measure (Config N)) : Measure (Config N) :=
  μ.map S

/-- The particle law `F_t = (S_t)_# G_0` at time `t` for an arbitrary
total `S : ℝ → Config N → Config N` (TeX 94).  No flow property is used
in the definition; the lemmas below require measurability where
`Measure.map` needs it. -/
noncomputable def particleLaw {N : ℕ} (S : ℝ → Config N → Config N)
    (fin : Phase → ℝ) (t : ℝ) : Measure (Config N) :=
  pushforwardLaw (S t) (initialProductLaw fin N)

/-- The marginal on the first `k` particles of a configuration law
(TeX 94), using `Fin.castLE h` for `h : k ≤ N`. -/
noncomputable def firstKMarginal {N : ℕ} (μ : Measure (Config N))
    (k : ℕ) (h : k ≤ N) : Measure (Config k) :=
  μ.map (fun Z i => Z (Fin.castLE h i))

/-- The first-`k` marginal `F_t^{(k)}` of the particle law (TeX 94). -/
noncomputable def marginalLaw {N : ℕ} (S : ℝ → Config N → Config N)
    (fin : Phase → ℝ) (t : ℝ) (k : ℕ) (h : k ≤ N) : Measure (Config k) :=
  firstKMarginal (particleLaw S fin t) k h

/-- The exact path log-likelihood
`Λ_{N,t} = ∑_i (log f_in(z_i(0)) − log f_t(z_i(t)))` evaluated along
the trajectory `Z(t) = S_t Z(0)` (TeX 97–100). -/
noncomputable def pathLogRatio {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (fin : Phase → ℝ) (t : ℝ) (Z0 : Config N) : ℝ :=
  ∑ i : Fin N, (Real.log (fin (Z0 i)) - Real.log (f t ((S t Z0) i)))

end RieszChaos
end
end

-- module RieszChaos.Setting.Empirical
section
section
open MeasureTheory
namespace RieszChaos
/-- The normalised empirical field `N^{-1/2} ∑_i a(Z i)` of TeX 181–182.
The definition is total: for `N = 0` both the coefficient and the empty sum
vanish. -/
noncomputable def empiricalField {N : ℕ} (a : Phase → ℝ) (Z : Config N) : ℝ :=
  (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N, a (Z i)

/-- Pullback of a phase-space test `a` along the Vlasov characteristic
`Φ_{0,t}` (TeX 168–171): `a ↦ a ∘ Φ_{0,t}`. Here `Φ t` represents the
backward characteristic `Φ_{0,t}` from time `t` to time `0`. -/
def vlasovPullback (Φ : ℝ → Phase → Phase) (t : ℝ) (a : Phase → ℝ) : Phase → ℝ :=
  fun z => a (Φ t z)

/-- The time-`t` empirical field in pulled-back variables,
`X_{N,t}(a) = N^{-1/2} ∑_i a(Φ_{0,t} z_i)` (TeX 168–171, 181–182).
The configuration `Z` represents the time-`t` particle positions `z_i(t)`. -/
noncomputable def pulledBackEmpiricalField {N : ℕ} (Φ : ℝ → Phase → Phase)
    (t : ℝ) (a : Phase → ℝ) (Z : Config N) : ℝ :=
  empiricalField (vlasovPullback Φ t a) Z

/-- A kernel `P` is separately centred with respect to a one-particle measure
`μ` when both of its one-variable integrals vanish:
`∫ P(z,z') dμ(z') = 0` for every `z` and `∫ P(z,z') dμ(z) = 0` for every
`z'` (TeX 380–382; see also TeX 550–557 and 882–886). For `μ = f_s dz`
this is the separate centring under the product law `G_s = f_s^{⊗N}`. -/
def IsSeparatelyCentred (μ : Measure Phase) (P : Phase → Phase → ℝ) : Prop :=
  (∀ z : Phase, ∫ z' : Phase, P z z' ∂μ = 0) ∧
    (∀ z' : Phase, ∫ z : Phase, P z z' ∂μ = 0)

/-- The pair statistic `\B_N(P) = N^{-1} ∑_{i<j} P(z_i,z_j)`
(TeX 376–378). The sum is over ordered index pairs `i < j` in `Fin N`;
for `N = 0` the total definition gives `0`. -/
noncomputable def pairKernelAverage {N : ℕ} (P : Phase → Phase → ℝ)
    (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then P (Z i) (Z j) else 0

section PairSecondMomentHelpersN
variable {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
variable {P : Phase → Phase → ℝ}
end PairSecondMomentHelpersN
section PairSecondMomentHelpersM
variable {m : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
variable {P : Phase → Phase → ℝ}
end PairSecondMomentHelpersM
end RieszChaos
end
end

-- module RieszChaos.Infra.TraceLog
section
section
namespace RieszChaos
open Filter MeasureTheory
open scoped Topology
open scoped InnerProduct InnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- A real bounded operator `A` on a real Hilbert space admits a spectral resolution
if there are a Hilbert basis `b` of `E` and real eigenvalues `λ i` with
`A (b i) = λ i • b i`, `∑ i, (λ i)^2 < ∞`, and `1 + λ i > 0` for every `i`.
This is the eigenbasis datum underlying the spectral series for `m(A)` in
TeX 184–194. It does not assume that `A` is trace-class; only `(λ i)^2` is
summable. -/
structure HasSpectralResolution (A : E →L[ℝ] E) where
  /-- Index type of the Hilbert basis, in the same universe as the space.
  (TeX 184–194.) -/
  ι : Type u
  /-- Hilbert basis of the space. (TeX 184–194.) -/
  b : HilbertBasis ι ℝ E
  /-- Real eigenvalues of `A`. (TeX 184–194.) -/
  lam : ι → ℝ
  /-- Eigenvector relation `A (b i) = lam i • b i`. (TeX 184–194.) -/
  eigen : ∀ i, A (b i) = lam i • b i
  /-- Square-summability of the eigenvalues (Hilbert–Schmidt condition).
  (TeX 184–194.) -/
  summable_sq : Summable fun i => (lam i) ^ 2
  /-- Positivity of `I + A` on the eigenbasis. (TeX 189–192.) -/
  one_add_pos : ∀ i, 0 < 1 + lam i

namespace HasSpectralResolution
variable {A : E →L[ℝ] E}
end HasSpectralResolution
/-- The spectral scalar `m(A) = (1/2) ∑ i, (λ i - log (1 + λ i))` evaluated on
a spectral resolution `res` of `A`. (TeX 189–192.) -/
noncomputable def spectralLogMass {A : E →L[ℝ] E} (res : HasSpectralResolution A) : ℝ :=
  (1 / 2) * ∑' i, (res.lam i - Real.log (1 + res.lam i))

section SpectralResolutionAux
variable {ι : Type*}
end SpectralResolutionAux
section Helpers
namespace HasSpectralResolution
variable {A : E →L[ℝ] E}
end HasSpectralResolution
namespace HasSpectralResolution
variable {A : E →L[ℝ] E}
end HasSpectralResolution
end Helpers
/-- The chosen scalar `m(A)` of TeX 189–192, defined from the spectral series
`(1/2) ∑ i, (λ i - log (1 + λ i))` by choosing a spectral resolution when one
exists. By `exists_hasSpectralResolution` this applies to every self-adjoint
Hilbert–Schmidt `A` with `I + A` strictly positive, and by
`spectralLogMass_eq_of_resolution` the value is independent of the resolution.
Outside the existence locus it takes the total-convention value `0` (as with
`tsum`), and every theorem below is stated under an explicit resolution or
existence hypothesis. (TeX 189–192.) -/
noncomputable def m (A : E →L[ℝ] E) : ℝ := by
  classical
  exact if h : Nonempty (HasSpectralResolution A) then
    spectralLogMass (Classical.choice h)
  else 0

end RieszChaos
end
end

-- module RieszChaos.Infra.Asymptotics
section
section
open Filter Asymptotics
namespace RieszChaos
/-- The length `N^{-p}` whose exponent is `p` (TeX 951–953: entries are
exponents `p` of lengths `N^{-p}`; `h = N^{-x}` and `R_* = N^{-z_*}`). -/
noncomputable def lengthScale (p : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (-p)

/-- The Coulomb exponent `ω = 19/400` of `theo:overlap` (TeX 227; also
TeX 953–955). -/
noncomputable def coulombOmega : ℝ := 19 / 400

/-- The maximal subcritical power `α = 1927/1000` of `theo:main`
(TeX 141, 2053). -/
noncomputable def maxSubcriticalAlpha : ℝ := 1927 / 1000

/-- The short-proof threshold `9 - √51` (TeX 142, 896, 915). -/
noncomputable def shortProofThreshold : ℝ := 9 - Real.sqrt 51

/-- A row of `eq:scales` (TeX 956–962).  Each field is the exact rational
exponent `p` of the length `N^{-p}` in the corresponding column. -/
structure ScalesRow where
  /-- Exponent `d` (TeX 948, 958). -/
  d : ℚ
  /-- Exponent `x` of `h = N^{-x}` (TeX 952–953, 958). -/
  h : ℚ
  /-- Exponent `z_*` of `R_* = N^{-z_*}` (TeX 952–953, 958). -/
  Rstar : ℚ
  /-- Exponent of the length `b` (TeX 958). -/
  b : ℚ
  /-- Exponent of the length `b'` (TeX 958). -/
  bPrime : ℚ
  /-- Exponent of the length `m` (TeX 958). -/
  m : ℚ
  /-- Exponent of the length `a` (TeX 958). -/
  a : ℚ
  /-- Exponent of the length `w` (TeX 958). -/
  w : ℚ

/-- First row of `eq:scales`, `d = 73/1000` (TeX 959). -/
def scalesRowSubcritical : ScalesRow where
  d := 73 / 1000
  h := 812 / 10000
  Rstar := 5612 / 10000
  b := 5270 / 10000
  bPrime := 5919 / 10000
  m := 2164 / 10000
  a := 94 / 100
  w := 112 / 1000

/-- Second (Coulomb) row of `eq:scales`, `d = 0` (TeX 960). -/
def scalesRowCoulomb : ScalesRow where
  d := 0
  h := 950 / 10000
  Rstar := 5457 / 10000
  b := 5206 / 10000
  bPrime := 5734 / 10000
  m := 2303 / 10000
  a := 961 / 1000
  w := 112 / 1000

end RieszChaos
end
end

-- module RieszChaos.Estimates.MicroDefs
section
section
open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal
namespace RieszChaos
/-- A real-valued, time-dependent observable on `N`-particle configurations. -/
abbrev ConfigObservable (N : ℕ) := ℝ → Config N → ℝ

/-- A profile-and-symbol-dependent correction family for the third part of
`lem:micro`. -/
abbrev SymbolCorrectionFamily (N : ℕ) :=
  (ℝ → Phase → ℝ) → (ℝ → Phase → Pos) → ConfigObservable N

/-- The space-time transport derivative `D_N` along the particle flow, at
time `s` and configuration `Z`: the within-interval derivative of
`t ↦ P(t, S_{t-s}Z)` at `t = s` (TeX 368–376, 396–405). -/
noncomputable def particleTransportDerivative {N : ℕ} (T : ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N) (s : ℝ)
    (Z : Config N) : ℝ :=
  derivWithin (fun t : ℝ => P t (S (t - s) Z)) (profileTimeInterval T) s

/-- Differentiability needed for the particle transport derivative, required
only at collision-free configurations (TeX 77–82, 396–405). -/
def TransportDifferentiable {N : ℕ} (T : ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N) : Prop :=
  ∀ s ∈ profileTimeInterval T, ∀ Z : Config N, IsCollisionFree Z →
    DifferentiableWithinAt ℝ (fun t : ℝ => P t (S (t - s) Z))
      (profileTimeInterval T) s

/-- A bounded measurable correction with the regularity required by `D_N`. -/
structure BoundedTransportCorrection {N : ℕ} (T : ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N) : Prop where
  measurable : Measurable (Function.uncurry P)
  bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s ∈ profileTimeInterval T, ∀ Z : Config N, |P s Z| ≤ C
  transport : TransportDifferentiable T S P

/-- A `C¹` permutation-symmetric subcritical correction.  Symmetry is
invariance under every permutation of the particle labels. -/
structure SmoothSymmetricCorrection {N : ℕ} (T : ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N) : Prop
    extends BoundedTransportCorrection T S P where
  smooth : ContDiffOn ℝ 1 (Function.uncurry P)
    (profileTimeInterval T ×ˢ (Set.univ : Set (Config N)))
  symmetric : ∀ (s : ℝ) (σ : Equiv.Perm (Fin N)) (Z : Config N),
    P s (Z ∘ σ) = P s Z

/-- Pointwise supremum norm of a configuration observable at a fixed time. -/
noncomputable def configSupNorm {N : ℕ} (P : Config N → ℝ) : ℝ :=
  sSup (Set.range fun Z : Config N => |P Z|)

/-- The `L¹(G_s)` norm of a configuration observable, written as the
expectation of its absolute value under `G_s = f_s^{⊗N}` (TeX 368–376). -/
noncomputable def configL1Norm {N : ℕ} (f : ℝ → Phase → ℝ) (s : ℝ)
    (P : Config N → ℝ) : ℝ :=
  ∫ Z : Config N, |P Z| ∂productLaw f s N

/-- Integrability of a correction and of its transport residual for a
time-dependent pair kernel `Q`. -/
def MicroIntegrable {N : ℕ} (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N)
    (Q : ℝ → Phase → Phase → ℝ) (s : ℝ) : Prop :=
  Integrable (P s) (productLaw f s N) ∧
    Integrable (fun Z : Config N => particleTransportDerivative T S P s Z +
      pairKernelAverage (Q s) Z) (productLaw f s N)

/-- The quantity inside `sup_{0 ≤ s ≤ T}` in the subcritical `eq:micro`:
`‖P‖_∞ + ‖D_NP + B_N(b_s-b_s^R)‖_1`. -/
noncomputable def microSubcriticalError {N : ℕ} (α T : ℝ)
    (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N) (R s : ℝ) : ℝ :=
  configSupNorm (P s) + configL1Norm f s (fun Z =>
    particleTransportDerivative T S P s Z +
      pairKernelAverage (fun z z' =>
        bKernel (linearisedKernel α f) s z z' -
          bKernel (regularisedLinearisedKernel α χ R f) s z z') Z)

/-- Uniform time supremum of the subcritical correction error, in `ℝ≥0∞`
so an unbounded supremum is `∞`, never a junk real value. -/
noncomputable def microSubcriticalSupremum (α T : ℝ)
    (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (P : (N : ℕ) → ℝ → ConfigObservable N) (N : ℕ) (R : ℝ) : ℝ≥0∞ :=
  sSup (Set.range fun s : Set.Icc (0 : ℝ) T =>
    ENNReal.ofReal (microSubcriticalError α T f χ (S N) (P N R) R s.1))

/-- The quantity inside `sup_{0 ≤ s ≤ T}` in `eq:microC`, for any chosen
separately centred symmetric pair-kernel family `Q`. -/
noncomputable def microCoulombError {N : ℕ} (T : ℝ)
    (f : ℝ → Phase → ℝ) (S : ℝ → Config N → Config N)
    (P : ConfigObservable N) (Q : ℝ → Phase → Phase → ℝ) (s : ℝ) : ℝ :=
  (N : ℝ) ^ coulombOmega * configL1Norm f s (P s) +
    (N : ℝ) ^ (-coulombOmega) * configL1Norm f s (fun Z =>
      particleTransportDerivative T S P s Z + pairKernelAverage (Q s) Z)

/-- Uniform time supremum of the Coulomb correction error, in `ℝ≥0∞`
so an unbounded supremum is `∞`, never a junk real value. -/
noncomputable def microCoulombSupremum (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (P : (N : ℕ) → ConfigObservable N)
    (Q : ℝ → Phase → Phase → ℝ) (N : ℕ) : ℝ≥0∞ :=
  sSup (Set.range fun s : Set.Icc (0 : ℝ) T =>
    ENNReal.ofReal (microCoulombError T f (S N) (P N) Q s.1))

/-- Extended-nonnegative-real version of `LessSim`: an eventual explicit
constant bound, with no finite-real or bounded-supremum convention hidden in
the left-hand side. -/
def LessSimENNReal (A : ℕ → ℝ≥0∞) (B : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    A N ≤ ENNReal.ofReal (C * B N)

/-- Uniform polynomial bounds on all positive-order phase derivatives of
`log f_s`, the relaxation of `eq:strong` allowed for the general-symbol
assertion of `lem:micro` (TeX 408–413, 1997–2016). -/
structure UniformPolynomialLogDerivativeBounds (T : ℝ)
    (f : ℝ → Phase → ℝ) : Prop where
  bound : ∀ n : ℕ, 0 < n → ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (fun z' : Phase => Real.log (f s z')) z‖ ≤
        C * japaneseBracket z ^ k

/-- A smooth phase-space symbol with uniform polynomial bounds on the symbol
and all its phase derivatives (TeX 406–413, 1997–2016). -/
structure UniformPolynomialSymbolBounds (T : ℝ)
    (a : ℝ → Phase → Pos) : Prop where
  smooth : ∀ s ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (a s)
  /-- The symbol is jointly continuous in time and phase, so its short-time
  averaged primitive has genuine time derivatives. -/
  continuous : ContinuousOn (Function.uncurry a)
    (profileTimeInterval T ×ˢ (Set.univ : Set Phase))
  /-- Every positive-order phase derivative is likewise jointly continuous
  on `[0,T+1] × Phase`. -/
  continuous_iteratedFDeriv : ∀ n : ℕ, 0 < n → ContinuousOn
    (fun p : ℝ × Phase => iteratedFDeriv ℝ n (a p.1) p.2)
    (profileTimeInterval T ×ˢ (Set.univ : Set Phase))
  bound : ∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (a s) z‖ ≤ C * japaneseBracket z ^ k

/-- The uncentred general-symbol kernel
`(a_s(z)-a_s(z')) · K(x-x')` (TeX 405–410). -/
noncomputable def symbolKernel (α : ℝ) (a : ℝ → Phase → Pos) (s : ℝ)
    (z z' : Phase) : ℝ :=
  ⟪a s z - a s z', rieszKernel α (position z - position z')⟫_ℝ

/-- Canonical separate centring of a two-point kernel with respect to `μ`:
subtract its two one-variable means and add back its double mean. -/
noncomputable def separatelyCentredKernel (μ : Measure Phase)
    (Q : Phase → Phase → ℝ) (z z' : Phase) : ℝ :=
  Q z z' - (∫ w : Phase, Q z w ∂μ) - (∫ w : Phase, Q w z' ∂μ) +
    ∫ w : Phase, (∫ w' : Phase, Q w w' ∂μ) ∂μ

end RieszChaos
end
end

-- module RieszChaos.Estimates.BackwardDefs
section
section
open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal
namespace RieszChaos
/-- Data for the backward lemma: the true and regularised propagators, a
kernel representative of `P_R`, and spectral resolutions of `A_t_R`. -/
structure RegularisedBackwardData (α T : ℝ) (f : ℝ → Phase → ℝ)
    (χ : ℝ → ℝ) (R : ℝ) where
  base : LinearisedPropagatorData α T f
  TR : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  UR : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  regularisedPropagator : IsLinearisedPropagator (profileTimeInterval T)
    (regularisedPulledBackKernel α χ R f base.Φ) TR UR
  Pkernel : ℝ → ℝ → Phase → Phase → ℝ
  /-- Joint continuity in both time variables and both phase variables. -/
  joint_continuous : ContinuousOn
    (fun p : (ℝ × ℝ) × (Phase × Phase) => Pkernel p.1.1 p.1.2 p.2.1 p.2.2)
    ((profileTimeInterval T ×ˢ profileTimeInterval T) ×ˢ
      (Set.univ : Set (Phase × Phase)))
  /-- Joint `C¹` regularity in the two phase variables. -/
  phase_contDiff : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    ContDiff ℝ 1 (fun p : Phase × Phase => Pkernel s t p.1 p.2)
  /-- A uniform bound on the kernel representative. -/
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
    ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase, |Pkernel s t z z'| ≤ C
  /-- A uniform bound on the first phase derivative. -/
  bounded_phase_deriv : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
    ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖fderiv ℝ (fun p : Phase × Phase => Pkernel s t p.1 p.2) (z, z')‖ ≤ C
  /-- Differentiability in the initial time variable, not merely an `fderiv`
  junk value at nondifferentiable points. -/
  differentiable_s : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    ∀ z z' : Phase, DifferentiableWithinAt ℝ (fun r : ℝ => Pkernel r t z z')
      (profileTimeInterval T) s
  /-- Pointwise symmetry in the phase variables. -/
  symmetric : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    ∀ z z' : Phase, Pkernel s t z z' = Pkernel s t z' z
  /-- Separate centring in the fixed initial Vlasov measure. -/
  centred : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (Pkernel s t)
  represents_Pkernel : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    RepresentsIntegralOperator (Pkernel s t) (P_R UR s t)
  spectral : ∀ t ∈ profileTimeInterval T, HasSpectralResolution (A_t_R UR t)

/-- The backward operator derivative of `P_R` in its initial-time variable. -/
noncomputable def backwardOperatorDerivative {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    (s t : ℝ) : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
  fderivWithin ℝ (fun r : ℝ => P_R D.UR r t) (profileTimeInterval T) s 1

/-- Composition of two real integral kernels with respect to `μ`. -/
noncomputable def kernelComposition (μ : Measure Phase)
    (P Q : Phase → Phase → ℝ) (z z' : Phase) : ℝ :=
  ∫ w : Phase, P z w * Q w z' ∂μ

/-- The Hilbert–Schmidt pairing of two real kernels, as an iterated integral
of their pointwise product (TeX 514–518). -/
noncomputable def kernelPairing (μ : Measure Phase)
    (P Q : Phase → Phase → ℝ) : ℝ :=
  ∫ z : Phase, (∫ z' : Phase, P z z' * Q z z' ∂μ) ∂μ

/-- The physical representative of the fixed-frame backward kernel, using
the backward Vlasov characteristic `Φ_{0,s}`. -/
noncomputable def backwardPhysicalKernel {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    (s t : ℝ) (z z' : Phase) : ℝ :=
  D.Pkernel s t (D.base.Φ 0 s z) (D.base.Φ 0 s z')

/-- The physical quadratic kernel
`P(T^R-T)+(T^R-T)^*P` in `eq:backward`. -/
noncomputable def backwardQuadraticKernel {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    (s t : ℝ) : Phase → Phase → ℝ :=
  let μ := vlasovMeasure f s
  let P := backwardPhysicalKernel D s t
  let Q := fun z z' => regularisedLinearisedKernel α χ R f s z z' -
    linearisedKernel α f s z z'
  fun z z' => kernelComposition μ P Q z z' +
    kernelComposition μ (transposedKernel Q) P z z'

/-- Integrability of the kernel pairing, needed for the trace-log identity. -/
def BackwardPairingIntegrable {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    (s t : ℝ) : Prop :=
  Integrable (fun p : Phase × Phase => D.Pkernel s t p.1 p.2 *
    regularisedPulledBackKernel α χ R f D.base.Φ s p.1 p.2)
    ((vlasovMeasure f 0).prod (vlasovMeasure f 0))

/-- Integrability of the fixed-frame pairing with the true generator. -/
def BackwardTruePairingIntegrable {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    (s t : ℝ) : Prop :=
  Integrable (fun p : Phase × Phase => D.Pkernel s t p.1 p.2 *
    pulledBackKernel α f D.base.Φ s p.1 p.2)
    ((vlasovMeasure f 0).prod (vlasovMeasure f 0))

/-- Integrability of both compositions in the physical quadratic kernel. -/
def BackwardQuadraticIntegrable {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    (s t : ℝ) : Prop :=
  let μ := vlasovMeasure f s
  let P := backwardPhysicalKernel D s t
  let Q := fun z z' => regularisedLinearisedKernel α χ R f s z z' -
    linearisedKernel α f s z z'
  (∀ z z' : Phase, Integrable (fun w : Phase => P z w * Q w z') μ) ∧
    (∀ z z' : Phase, Integrable (fun w : Phase =>
      transposedKernel Q z w * P w z') μ)

end RieszChaos
end
end

-- module RieszChaos.Setting.PathLossProfile
section
section
open MeasureTheory
namespace RieszChaos
/-- The finite-order Coulomb loss profile assumptions of TeX 2274–2276.
The interval is `profileTimeInterval T = [0,T+1]`, as for `eq:base`; the
headline small-time thresholds are chosen in `[0,T]`. -/
structure PathLossProfile (T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  /-- Positive time horizon. -/
  hT : 0 < T
  /-- Positivity of every time slice. -/
  positive : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 < f t z
  /-- Classical Vlasov solution and its integrability fields. -/
  classical : IsClassicalVlasovOnInterval 2 T f
  /-- Each time slice is `C²` in the phase variable. -/
  contDiff_two : ∀ t ∈ profileTimeInterval T, ContDiff ℝ 2 (f t)
  /-- Uniform rapid decay through phase-derivative order two. -/
  rapid_decay_two : ∀ n : ℕ, n ≤ 2 → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C
  /-- Bounded Lipschitz field. -/
  field_boundedLipschitz : UniformBoundedLipschitzField 2 T f
  /-- Bounded Lipschitz velocity score. -/
  score_boundedLipschitz : UniformBoundedLipschitzScore T f
  /-- Initial probability mass one. -/
  initial_mass_one : (∫ z : Phase, f 0 z ∂(volume : Measure Phase)) = 1

end RieszChaos
end
end

-- module RieszChaos.Estimates.Backward
section
section
open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal
namespace RieszChaos
/-- The exact residual `E_{s,t}` of `eq:backward`: Newton transport of
`B_N(P)`, plus `B_N(b_s^R)` and `⟨P,T_s⟩`, minus the quadratic pair term.
The fixed-frame pairing equals the physical pairing by the Vlasov frame. -/
noncomputable def backwardError {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    {N : ℕ} (S : ℝ → Config N → Config N) (s t : ℝ) (Z : Config N) : ℝ :=
  particleTransportDerivative T S
      (fun r Z => pairKernelAverage (backwardPhysicalKernel D r t) Z) s Z +
    pairKernelAverage (bKernel (regularisedLinearisedKernel α χ R f) s) Z +
    kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
      (pulledBackKernel α f D.base.Φ s) -
    pairKernelAverage (backwardQuadraticKernel D s t) Z

/-- The proposition `eq:backward`, with `backwardError` as its exact
residual (TeX 510–518). -/
def BackwardParticleIdentity {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    {N : ℕ} (S : ℝ → Config N → Config N) (s t : ℝ) (Z : Config N) : Prop :=
  particleTransportDerivative T S
      (fun r Z => pairKernelAverage (backwardPhysicalKernel D r t) Z) s Z =
    -pairKernelAverage (bKernel (regularisedLinearisedKernel α χ R f) s) Z -
      kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
        (pulledBackKernel α f D.base.Φ s) +
      pairKernelAverage (backwardQuadraticKernel D s t) Z +
      backwardError D S s t Z

/-- The inner terminal supremum `sup_{s ≤ t ≤ T} |E_{s,t}|` at a fixed
configuration, valued in `ℝ≥0∞`. -/
noncomputable def backwardErrorInnerSup {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    {N : ℕ} (S : ℝ → Config N → Config N) (s : ℝ) (Z : Config N) : ℝ≥0∞ :=
  sSup (Set.range fun t : Set.Icc s T =>
    ENNReal.ofReal |backwardError D S s t.1 Z|)

/-- The first norm under `G_s` of the terminal supremum, as a lintegral. -/
noncomputable def backwardErrorL1 {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    {N : ℕ} (S : ℝ → Config N → Config N) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ Z : Config N, backwardErrorInnerSup D S s Z ∂productLaw f s N

/-- The outer uniform-in-`s` first norm of the backward remainder. -/
noncomputable def backwardErrorSupremum {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    {N : ℕ} (S : ℝ → Config N → Config N) : ℝ≥0∞ :=
  sSup (Set.range fun s : Set.Icc (0 : ℝ) T => backwardErrorL1 D S s.1)

/-- Lemma 7 (`lem:backward`) of `Coulomb-subcritical-rev1.tex`,
TeX 507–521: the backward operator equation, the kernel-integrability and
trace-log identity, the exact particle transport identity, and convergence
of the uniform terminal-supremum error. -/
theorem lemma_backward {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : RegularisedBackwardData α T f χ R) :
    (∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      backwardOperatorDerivative D s t =
        -b_s D.TR s + (D.TR s)† ∘L P_R D.UR s t + P_R D.UR s t ∘L D.TR s) ∧
    (∀ t ∈ profileTimeInterval T, P_R D.UR t t = 0) ∧
    ((∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      BackwardPairingIntegrable D s t ∧ BackwardTruePairingIntegrable D s t ∧
        BackwardQuadraticIntegrable D s t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        IntervalIntegrable (fun s : ℝ => kernelPairing (vlasovMeasure f 0)
          (D.Pkernel s t) (regularisedPulledBackKernel α χ R f D.base.Φ s))
          volume 0 t ∧
        (∫ s in (0 : ℝ)..t, kernelPairing (vlasovMeasure f 0)
          (D.Pkernel s t) (regularisedPulledBackKernel α χ R f D.base.Φ s)) =
          RieszChaos.m (A_t_R D.UR t))) ∧
    (∀ N s t Z, BackwardParticleIdentity D (S N) s t Z) ∧
    Tendsto (fun N : ℕ => backwardErrorSupremum D (S N)) atTop (𝓝 0) := sorry

end RieszChaos
end
end

-- module RieszChaos.Estimates.LimitsRemark
section
section
namespace RieszChaos
/-- The subcritical restrictions of `rem:limits`: from
`x < 2dz_*`, `1 < 4x+dz_*+(1+d)Y_*`, `(4-d)Y_* < 2+5x` and
`z_* < Y_*`, obtain the two displayed inequalities, `d > 2/31`, and hence
`α < 60/31` when `d ≤ 2-α`. -/
theorem remark_limits_subcritical {x d z Y α : ℝ}
    (hd : 0 < d) (_hx : 0 < x) (hzY : z < Y)
    (hxz : x < 2 * d * z)
    (htrans : 1 < 4 * x + d * z + (1 + d) * Y)
    (hclose : (4 - d) * Y < 2 + 5 * x)
    (hdα : d ≤ 2 - α) :
    1 < (1 + 10 * d) * Y ∧ (4 - 11 * d) * Y < 2 ∧
      2 / 31 < d ∧ α < 60 / 31 := sorry

/-- The Coulomb restrictions of `rem:limits`: the transcost and repeated-pair
conditions imply `y < 11x/2`, `3 < 5y+9x/2 < 32x`, and therefore
`ω = x/2 > 3/64`. -/
theorem remark_limits_coulomb {x y q₀ Y ω : ℝ}
    (_hx : 0 < x)
    (hY : 1 - 9 * x / 2 < Y)
    (hyY : y + Y < 1 + x)
    (hm : 1 - 2 * q₀ - y < x / 2)
    (hpair : 1 - 2 * x - 2 * y + q₀ < 0)
    (hω : ω = x / 2) :
    y < 11 * x / 2 ∧ 3 < 5 * y + 9 * x / 2 ∧
      5 * y + 9 * x / 2 < 32 * x ∧ 3 / 64 < ω := sorry

end RieszChaos
end
end

-- module RieszChaos.Estimates.MidScaleBasic
section
section
open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace
namespace RieszChaos
/-- A sequence which is a power of `N` up to bounded factors, eventually. -/
def IsPowerScale (A : ℕ → ℝ) : Prop :=
  ∃ (p C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ N : ℕ in atTop,
    C₁ * lengthScale p N ≤ A N ∧ A N ≤ C₂ * lengthScale p N

/-- The raw sequences in the translation lemma. -/
structure MidScales where
  d : ℝ
  r : ℕ → ℝ
  h : ℕ → ℝ
  c : ℕ → ℝ
  B : ℕ → ℝ
  L : ℕ → ℝ
  e : ℕ → ℝ
  nu : ℕ → ℝ
  H : ℕ → ℝ

/-- `D = h²r^d`. -/
noncomputable def midD (sc : MidScales) (N : ℕ) : ℝ :=
  sc.h N ^ 2 * sc.r N ^ sc.d

/-- `G = h^{3/2}r^{-1+d}`. -/
noncomputable def midG (sc : MidScales) (N : ℕ) : ℝ :=
  sc.h N ^ ((3 : ℝ) / 2) * sc.r N ^ (-1 + sc.d)

/-- `M₁ = (h/r)D`. -/
noncomputable def midM1 (sc : MidScales) (N : ℕ) : ℝ :=
  (sc.h N / sc.r N) * midD sc N

/-- `M₂ = (h/r)G`. -/
noncomputable def midM2 (sc : MidScales) (N : ℕ) : ℝ :=
  (sc.h N / sc.r N) * midG sc N

/-- `C₁ = LB^{1+d}`. -/
noncomputable def midC1 (sc : MidScales) (N : ℕ) : ℝ :=
  sc.L N * sc.B N ^ (1 + sc.d)

/-- `C₂ = √L B^d`. -/
noncomputable def midC2 (sc : MidScales) (N : ℕ) : ℝ :=
  Real.sqrt (sc.L N) * sc.B N ^ sc.d

/-- `X = C₂²h/(Nr)`. -/
noncomputable def midX (sc : MidScales) (N : ℕ) : ℝ :=
  midC2 sc N ^ 2 * sc.h N / ((N : ℝ) * sc.r N)

/-- `κ = e^{-1/2+d}`. -/
noncomputable def midKappa (sc : MidScales) (N : ℕ) : ℝ :=
  sc.e N ^ (-(1 : ℝ) / 2 + sc.d)

/-- The quantity `U` defined at TeX 1145–1152. -/
noncomputable def midU (sc : MidScales) (N : ℕ) : ℝ :=
  midG sc N * midC2 sc N / (Real.sqrt (N : ℝ) * sc.L N) +
    Real.sqrt (sc.h N) * sc.r N ^ sc.d * sc.L N * sc.B N ^ sc.d +
    (midM2 sc N / (N : ℝ) + midM1 sc N / Real.sqrt (N : ℝ)) *
      sc.B N ^ (2 * sc.d)

/-- The two entries of `eq:mid1` (TeX 1042–1044). -/
noncomputable def mid1First (sc : MidScales) (N : ℕ) : ℝ :=
  (N : ℝ) * midD sc N *
    (sc.c N ^ (1 + sc.d) + sc.B N ^ (1 + sc.d) * sc.nu N ^ 3)

noncomputable def mid1Second (sc : MidScales) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 : ℝ) / 2) * midG sc N * sc.B N ^ (-(1 : ℝ) / 2 + sc.d)

/-- The first entry of `eq:mid2` (TeX 1195–1201). -/
noncomputable def mid2First (sc : MidScales) (N : ℕ) : ℝ :=
  midU sc N + (sc.L N / sc.h N) * midG sc N * sc.B N ^ (1 + sc.d) +
    (N : ℝ) * sc.e N ^ (1 + sc.d) * midM1 sc N *
      (midC2 sc N / Real.sqrt (N : ℝ) + midX sc N)

/-- The second entry of `eq:mid2` (TeX 1195–1201). -/
noncomputable def mid2Second (sc : MidScales) (N : ℕ) : ℝ :=
  (midKappa sc N / (N : ℝ)) *
    (midC2 sc N * midM2 sc N + Real.sqrt (N : ℝ) *
      (sc.L N ^ 2 * sc.B N ^ sc.d * midG sc N + midX sc N * midM2 sc N +
        midC2 sc N * midD sc N) +
      (N : ℝ) * (midX sc N * midM1 sc N + midC1 sc N * midD sc N) +
      (N : ℝ) ^ ((3 : ℝ) / 2) * midX sc N * midD sc N)

/-- The entry of `eq:mid3` (TeX 1221–1225). -/
noncomputable def mid3 (sc : MidScales) (N : ℕ) : ℝ :=
  midC1 sc N * sc.h N * sc.r N ^ (-1 + sc.d) +
    (N : ℝ) ^ (-(3 : ℝ) / 2) * midM2 sc N * midC2 sc N *
      sc.B N ^ (-2 + sc.d) +
    (N : ℝ) ^ ((2 - sc.d) / 3) * midD sc N * sc.L N ^ 2 * sc.B N ^ sc.d +
    midD sc N * (sc.nu N)⁻¹ * sc.B N ^ (2 * sc.d)

/-- The first entry of `eq:mid0` (TeX 1005–1010). -/
noncomputable def mid0First (sc : MidScales) (N : ℕ) : ℝ :=
  (sc.c N ^ (-1 + sc.d) + sc.L N ^ 3 * sc.c N ^ (-2 + sc.d)) /
    ((N : ℝ) * sc.nu N)

/-- The second entry of `eq:mid0` (TeX 1005–1010). -/
noncomputable def mid0Second (sc : MidScales) (N : ℕ) : ℝ :=
  sc.L N * min (sc.r N ^ (-(1 : ℝ) / 2 + sc.d))
    ((N : ℝ) ^ (-(1 : ℝ) / 2) * midG sc N * sc.c N ^ (-(1 : ℝ) / 2 + sc.d))

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
end RieszChaos
end
end

-- module RieszChaos.Estimates.MidScaleRelationsB
section
section
open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace
namespace RieszChaos
def UniformLittlePowerWith (K : Set ℝ) (c : ℝ) (A B : ℝ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
    A z N ≤ C * (N : ℝ) ^ (-c) * B z N

structure UniformMidScaleRelations (K : Set ℝ) (sc : ℝ → MidScales) where
  delta : ℝ
  delta_pos : 0 < delta
  h_little : UniformLittlePowerWith K delta
    (fun z N => (sc z).h N) (fun _ _ => 1)
  c_little_B : UniformLittlePowerWith K delta
    (fun z N => (sc z).c N) (fun z N => (sc z).B N)
  B_little_L : UniformLittlePowerWith K delta
    (fun z N => (sc z).B N) (fun z N => (sc z).L N)
  L_little_h : UniformLittlePowerWith K delta
    (fun z N => (sc z).L N) (fun z N => (sc z).h N)
  B_little_nu : UniformLittlePowerWith K delta
    (fun z N => (sc z).B N) (fun z N => (sc z).nu N)
  nu_little_one : UniformLittlePowerWith K delta
    (fun z N => (sc z).nu N) (fun _ _ => 1)
  e_little_one : UniformLittlePowerWith K delta
    (fun z N => (sc z).e N) (fun _ _ => 1)
  inverse_moment_little : UniformLittlePowerWith K delta
    (fun z N => (N : ℝ)⁻¹ * (sc z).r N ^ (-1 + (sc z).d)) (fun _ _ => 1)
  mid0_first : UniformLittlePowerWith K delta
    (fun z N => mid0First (sc z) N) (fun _ _ => 1)
  mid0_second : UniformLittlePowerWith K delta
    (fun z N => mid0Second (sc z) N) (fun _ _ => 1)
  mid1_first : UniformLittlePowerWith K delta
    (fun z N => mid1First (sc z) N) (fun z N => (sc z).H N)
  mid1_second : UniformLittlePowerWith K delta
    (fun z N => mid1Second (sc z) N) (fun z N => (sc z).H N)
  mid2_first : UniformLittlePowerWith K delta
    (fun z N => mid2First (sc z) N) (fun z N => (sc z).H N)
  mid2_second : UniformLittlePowerWith K delta
    (fun z N => mid2Second (sc z) N) (fun z N => (sc z).H N)
  mid3_little : UniformLittlePowerWith K delta
    (fun z N => mid3 (sc z) N) (fun z N => (sc z).H N)

end RieszChaos
end
end

-- module RieszChaos.Estimates.MidScaleShell
section
section
open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace
namespace RieszChaos
/-- A compact shell-exponent family with all fixed-scale hypotheses and the
stronger uniform-threshold `≪` relations. -/
structure ShellMidScaleData (K : Set ℝ) (sc : ℝ → MidScales)
    extends UniformMidScaleRelations K sc where
  compact : IsCompact K
  d_nonneg : ∀ z ∈ K, 0 ≤ (sc z).d
  d_lt_half : ∀ z ∈ K, (sc z).d < 1 / 2
  r_power : ∀ z ∈ K, IsPowerScale (sc z).r
  h_power : ∀ z ∈ K, IsPowerScale (sc z).h
  c_power : ∀ z ∈ K, IsPowerScale (sc z).c
  B_power : ∀ z ∈ K, IsPowerScale (sc z).B
  L_power : ∀ z ∈ K, IsPowerScale (sc z).L
  e_power : ∀ z ∈ K, IsPowerScale (sc z).e
  nu_power : ∀ z ∈ K, IsPowerScale (sc z).nu
  positive_lengths : ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
    0 < (sc z).r N ∧ 0 < (sc z).h N ∧ 0 < (sc z).c N ∧
      0 < (sc z).B N ∧ 0 < (sc z).L N ∧ 0 < (sc z).e N ∧ 0 < (sc z).nu N
  r_le_h : ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, (sc z).r N ≤ (sc z).h N
  H_ge_one : ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, 1 ≤ (sc z).H N
  /-- A uniform polynomial lower bound for every length, used when summing
  dyadic shells independently of `z`. -/
  uniform_power_lower : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
    (N : ℝ) ^ (-C) ≤ (sc z).r N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).h N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).c N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).B N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).L N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).e N ∧
    (N : ℝ) ^ (-C) ≤ (sc z).nu N

end RieszChaos
end
end

-- module RieszChaos.Estimates.MidDefs
section
section
open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace
namespace RieszChaos
/-- The shell force `K_r = K(χ(|·|/r)-χ(2|·|/r))`, totalized by zero for
`r ≤ 0` (TeX 831–837). -/
noncomputable def shellRieszKernel (α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (x : Pos) : Pos :=
  if 0 < r then (χ (‖x‖ / r) - χ (2 * ‖x‖ / r)) • rieszKernel α x else 0

/-- The centring field obtained by convolving the shell force with the
spatial density (TeX 831–843). -/
noncomputable def shellRieszField (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (s : ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, spatialDensity f s y • shellRieszKernel α χ r (x - y)

/-- The physical shell linearised kernel `T_{s,r}`. -/
noncomputable def shellLinearisedKernel (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (s : ℝ) (z z' : Phase) : ℝ :=
  ⟪velocityScore f s z, shellRieszKernel α χ r (position z - position z') -
    shellRieszField α χ r f s (position z)⟫_ℝ

/-- The separately centred symmetric shell kernel `b_{s,r}`. -/
noncomputable def shellSymmetrisedKernel (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) : ℝ → Phase → Phase → ℝ :=
  bKernel (shellLinearisedKernel α χ r f)

/-- `StarBound` uniformly in time and in a compact shell parameter, with one
constant and one eventual threshold independent of that parameter. -/
def UniformShellTimeStarBound (K : Set ℝ) (T : ℝ)
    (A : ℝ → ℕ → ℝ → ℝ) (B : ℝ → ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ z ∈ K, ∀ s ∈ Set.Icc (0 : ℝ) T, ‖A z N s‖ ≤
      C * (N : ℝ) ^ η * ‖B z N‖

/-- The first norm of the transport residual for a shell source `Q`. -/
noncomputable def midResidualL1 {N : ℕ} (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N)
    (Q : ℝ → Phase → Phase → ℝ) (s : ℝ) : ℝ :=
  configL1Norm f s (fun Z => particleTransportDerivative T S P s Z +
    pairKernelAverage (Q s) Z)

end RieszChaos
end
end

-- module RieszChaos.Loss.PathLossFieldDefs
section
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace RieszChaos
/-- The two reference laws `Q_s` of TeX 2277–2282: the product law `G_s`, or
the product mixture `((1 - N⁻¹) f_s + N⁻¹ W)^{⊗N}`. -/
inductive PathLossReference where
  /-- `Q_s := G_s = f_s^{⊗ N}` (TeX 2277–2278). -/
  | gaussian
  /-- `Q_s := ((1 - N⁻¹) f_s + N⁻¹ W)^{⊗ N}` (TeX 2279–2281). -/
  | mixture
  deriving DecidableEq

/-- The spatial marginal `∫ W(x,v) dv` of a phase density `W`
(TeX 2282: bounded spatial marginal of `W`). -/
noncomputable def spatialMarginal (W : Phase → ℝ) (x : Pos) : ℝ :=
  ∫ v : Pos, W (x, v) ∂(volume : Measure Pos)

/-- `W` is a continuous probability density on phase space whose spatial
marginal `x ↦ ∫ W(x,v) dv` is bounded by `M` (TeX 2282–2283).

The Bochner integrability of each velocity slice is part of the assertion that
the spatial marginal is a genuine bounded function; `probability` says that
`W dz` is a probability measure (equivalently `∫ W = 1` when `W ≥ 0`). -/
structure IsReferenceMixtureDensity (W : Phase → ℝ) (M : ℝ) : Prop where
  /-- `W` is continuous (TeX 2282). -/
  continuous : Continuous W
  /-- `W` is a probability density (TeX 2282). -/
  nonneg : ∀ z : Phase, 0 ≤ W z
  /-- `W dz` is a probability measure (TeX 2282). -/
  probability : IsProbabilityMeasure (oneParticleMeasure W)
  /-- Every velocity slice is integrable, so the spatial marginal is genuine. -/
  slice_integrable : ∀ x : Pos,
    Integrable (fun v : Pos => W (x, v)) (volume : Measure Pos)
  /-- The spatial marginal is bounded by `M` (TeX 2282–2283). -/
  spatialMarginal_le : ∀ x : Pos, spatialMarginal W x ≤ M

/-- The one-particle density of the reference law `Q_s` (TeX 2277–2281):
`f_s` in the Gaussian case and `(1 - N⁻¹) f_s + N⁻¹ W` in the mixture case.
The definition is total; for `N = 0` Lean's `0⁻¹ = 0` gives `f_s`, and for
`N = 1` it gives `W`. -/
noncomputable def referenceOneParticleDensity (f : ℝ → Phase → ℝ)
    (W : Phase → ℝ) (N : ℕ) (ref : PathLossReference) (s : ℝ) (z : Phase) : ℝ :=
  match ref with
  | .gaussian => f s z
  | .mixture => (1 - (N : ℝ)⁻¹) * f s z + (N : ℝ)⁻¹ * W z

/-- The one-particle reference measure at time `s` (TeX 2277–2281). -/
noncomputable def referenceOneParticleMeasure (f : ℝ → Phase → ℝ)
    (W : Phase → ℝ) (N : ℕ) (ref : PathLossReference) (s : ℝ) : Measure Phase :=
  oneParticleMeasure (referenceOneParticleDensity f W N ref s)

/-- The `N`-fold product reference law `Q_s` (TeX 2277–2282). -/
noncomputable def referenceLaw (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (N : ℕ) (ref : PathLossReference) (s : ℝ) : Measure (Config N) :=
  productMeasure (referenceOneParticleMeasure f W N ref s) N

end RieszChaos
end
end

-- module RieszChaos.Infra.CentredL2
section
section
open MeasureTheory
open scoped InnerProductSpace
namespace RieszChaos
universe u
variable {α : Type u} [MeasurableSpace α]
/-- The continuous linear integration functional `f ↦ ∫ x, f x ∂μ` on the
real `L²(μ)` space for a finite measure `μ`.  It is realised as the inner
product with the constant class `1 ∈ L²(μ)`, which exists because `μ` is
finite; no extra continuous-linear-functional existence hypothesis is
needed.  (TeX 132–138, especially the zero-average space of TeX 133–135.) -/
noncomputable def integralCLM₂ (μ : Measure α) [IsFiniteMeasure μ] :
    Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (Lp.const 2 μ (1 : ℝ))

/-- The continuous linear functional `integralCLM₂ μ` agrees with the
Bochner integral of the representative of `f`.  (TeX 132–138, especially the
zero-average condition of TeX 134–135.) -/
@[simp]
theorem integralCLM₂_apply (μ : Measure α) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    integralCLM₂ μ f = ∫ x, f x ∂μ := sorry

/-- The submodule `L²₀(μ) ⊂ L²(μ)` of `L²(μ)` classes with zero Bochner
integral, i.e. the paper's real Hilbert space `HH := L²₀(f_in)` whose
subscript zero means zero average.  (TeX 132–138, in particular
TeX 133–135.) -/
noncomputable def centredL2 (μ : Measure α) [IsFiniteMeasure μ] :
    Submodule ℝ (Lp ℝ 2 μ) :=
  LinearMap.ker (integralCLM₂ μ).toLinearMap

/-- A class `f ∈ L²(μ)` belongs to `centredL2 μ` if and only if its Bochner
integral vanishes.  (TeX 133–135.) -/
@[simp]
theorem mem_centredL2_iff (μ : Measure α) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    f ∈ centredL2 μ ↔ ∫ x, f x ∂μ = 0 := sorry

/-- The submodule `L²₀(μ)` is closed in `L²(μ)`, as the kernel of the
continuous integration functional.  (TeX 133–135.) -/
instance isClosed_centredL2 (μ : Measure α) [IsFiniteMeasure μ] :
    IsClosed (centredL2 μ : Set (Lp ℝ 2 μ)) := by
  rw [centredL2]
  exact ContinuousLinearMap.isClosed_ker (integralCLM₂ μ)

/-- The subtype `L²₀(μ)` carries the restricted normed additive-group
structure from `L²(μ)`.  (TeX 133–135.) -/
noncomputable instance normedAddCommGroup_centredL2 (μ : Measure α) [IsFiniteMeasure μ] :
    NormedAddCommGroup (centredL2 μ) :=
  Submodule.normedAddCommGroup (centredL2 μ)

/-- The subtype `L²₀(μ)` carries the restricted real inner-product structure
from `L²(μ)`.  (TeX 133–135.) -/
noncomputable instance innerProductSpace_centredL2 (μ : Measure α) [IsFiniteMeasure μ] :
    InnerProductSpace ℝ (centredL2 μ) :=
  Submodule.innerProductSpace (centredL2 μ)

/-- The subtype `L²₀(μ)` is a complete metric space, since it is a closed
submodule of the complete space `L²(μ)`.  (TeX 133–135.) -/
noncomputable instance completeSpace_centredL2 (μ : Measure α) [IsFiniteMeasure μ] :
    CompleteSpace (centredL2 μ) :=
  (isClosed_centredL2 μ).completeSpace_coe

namespace CentredL2
end CentredL2
end RieszChaos
end
end

-- module RieszChaos.Infra.Gaussian
section
section
open MeasureTheory ProbabilityTheory
open scoped InnerProduct InnerProductSpace
noncomputable section
namespace RieszChaos
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- A bounded self-adjoint covariance operator on a real Hilbert space: a bounded
linear map that is self-adjoint and has nonnegative quadratic form. (TeX 132–137.) -/
structure IsCovarianceOperator (C : H →L[ℝ] H) : Prop where
  /-- The covariance operator is self-adjoint. (TeX 132–137.) -/
  isSelfAdjoint : IsSelfAdjoint C
  /-- The covariance operator has nonnegative quadratic form. (TeX 132–137.) -/
  nonneg : ∀ x : H, 0 ≤ ⟪C x, x⟫_ℝ

/-- The identity operator is a bounded self-adjoint positive covariance operator.
(TeX 132–137.) -/
lemma isCovarianceOperator_id : IsCovarianceOperator (ContinuousLinearMap.id ℝ H) := sorry

/-- The covariance matrix of the coordinates `b i` for a finite set `I ⊆ ℕ`,
with entries `⟪C (b i), b j⟫_ℝ`. (TeX 132–137.) -/
def covMatrix (b : ℕ → H) (C : H →L[ℝ] H) (I : Finset ℕ) : Matrix I I ℝ :=
  fun i j => ⟪C (b (i : ℕ)), b (j : ℕ)⟫_ℝ

/-- For an orthonormal coordinate family `b : ℕ → H`, a bounded self-adjoint
positive covariance operator `C` (witnessed by `IsCovarianceOperator C`), and a
measure `ν` on the countable product of real lines, `GaussianCoordinateLaw b C ν`
says that `ν` is a probability measure whose every finite-dimensional coordinate
marginal (`J : Finset ℕ`, with `J = ∅` the `n = 0` empty-family case) is exactly
the multivariate Gaussian with mean zero and covariance matrix
`(i, j) ↦ ⟪C (b i), b j⟫_ℝ`. (TeX 132–137.) -/
def GaussianCoordinateLaw (b : ℕ → H) (C : H →L[ℝ] H) (ν : Measure (ℕ → ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧
  IsCovarianceOperator C ∧
  ∀ J : Finset ℕ,
    ν.map (fun x : ℕ → ℝ => fun i : J => x (i : ℕ)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ J) (covMatrix b C J)).map
        (EuclideanSpace.equiv J ℝ)

/-- Existence of the Gaussian coordinate law on the countable product of real
lines: for any real Hilbert space `H`, orthonormal coordinate family `b : ℕ → H`,
and bounded self-adjoint positive covariance operator `C`, there is a probability
measure `ν` on `ℕ → ℝ` satisfying `GaussianCoordinateLaw b C ν`. The proof uses
Mathlib's Kolmogorov extension theorem for the finite-dimensional Gaussian laws.
The orthonormality hypothesis `Orthonormal ℝ b` records the paper's coordinate
setting; the Kolmogorov extension proof itself only needs the positivity of
`C`. (TeX 132–137.) -/
theorem exists_gaussianCoordinateLaw (b : ℕ → H) (_hb : Orthonormal ℝ b)
    (C : H →L[ℝ] H) (hC : IsCovarianceOperator C) :
    ∃ ν : Measure (ℕ → ℝ), GaussianCoordinateLaw b C ν := sorry

end RieszChaos
end
end
end

-- module RieszChaos.Infra.Isonormal
section
section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
namespace RieszChaos
universe u
section General
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- An isonormal Gaussian process on a real Hilbert space `H`
(`Coulomb-subcritical-rev1.tex`, lines 184–188; Gaussian coordinate law of
lines 132–138).  It consists of measurable coordinates `W a`, `a : H`, on a
probability space `(Ω, μ)` whose every finite-dimensional joint law is the
centred multivariate Gaussian with covariance matrix entries
`⟪a i, a j⟫_ℝ`.  The law is stated with `Measure.map` and
`ProbabilityTheory.multivariateGaussian 0`, so the zero mean and the covariance
entries are explicit. -/
structure IsonormalProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : H → Ω → ℝ) : Prop where
  /-- Every coordinate `W a` is measurable (TeX 184–188). -/
  measurable_coord : ∀ a : H, Measurable (W a)
  /-- For every finite family `a : Fin n → H`, the joint law of
  `ω ↦ (W (a i) ω)_i` is the centred multivariate Gaussian with covariance
  matrix `fun i j => ⟪a i, a j⟫_ℝ` (TeX 132–138, 184–188). -/
  joint_law : ∀ {n : ℕ} (a : Fin n → H),
    Measure.map (fun ω => WithLp.toLp 2 (fun i : Fin n => W (a i) ω)) μ =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Matrix.of fun i j : Fin n => ⟪a i, a j⟫_ℝ)

section CoordinatePullback
end CoordinatePullback
section Existence
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [DecidableEq H]
end Existence
end General
section Euclidean
variable (m : ℕ)
end Euclidean
end RieszChaos
end
end

-- module RieszChaos.Infra.SecondChaos
section
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace NNReal ENNReal
namespace RieszChaos
universe u v
section Basic
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Ω : Type v}
/-- The finite spectral partial sum
`∑ i ∈ F, λ i * (W (b i)² - 1)` of the second Gaussian chaos `I₂(A)` along a
spectral resolution `res`, for a finite set `F : Finset res.ι`.
(TeX 184–188.) -/
noncomputable def partialSecondChaos {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (W : H → Ω → ℝ) (F : Finset res.ι) : Ω → ℝ :=
  fun ω => ∑ i ∈ F, res.lam i * ((W (res.b i) ω) ^ 2 - 1)

variable [MeasurableSpace Ω]
/-- `I` is an `L²(μ)` limit of the finite spectral partial sums of the second
Gaussian chaos `I₂(A)` along the resolution `res`: `I ∈ L²(μ)` and
`eLpNorm (I - partialSecondChaos res W F) 2 μ → 0` along `Finset res.ι`
ordered by inclusion. This is strong `L²(μ)` convergence in the `eLpNorm`
seminorm, not convergence in distribution. (TeX 184–188.) -/
def IsSecondChaosLimit {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (W : H → Ω → ℝ) (μ : Measure Ω) (I : Ω → ℝ) : Prop :=
  MemLp I 2 μ ∧
    Tendsto (fun F : Finset res.ι =>
      eLpNorm (I - partialSecondChaos res W F) 2 μ) atTop (𝓝 0)

section ResolutionAux
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : H →L[ℝ] H}
end ResolutionAux
section CoordinateLinearity
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Ω : Type v} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {W : H → Ω → ℝ}
end CoordinateLinearity
section FiniteOrthonormalBasisChange
end FiniteOrthonormalBasisChange
section ResolutionBlocks
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : H →L[ℝ] H}
end ResolutionBlocks
section ThresholdsAndBlocks
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : H →L[ℝ] H}
end ThresholdsAndBlocks
section ThresholdConvergence
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : H →L[ℝ] H}
variable {Ω : Type v} [MeasurableSpace Ω]
variable {μ : Measure Ω} {W : H → Ω → ℝ}
end ThresholdConvergence
section ExistenceAux
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
end ExistenceAux
/-- The chosen value `I₂(A)` of the second Gaussian chaos along a spectral
resolution `res`: if an `L²(μ)` limit `I` of the finite partial sums exists,
`secondChaos res W μ` is such a limit, chosen classically; otherwise it is the
total fallback `0 : Ω → ℝ`. Under an isonormal field `W`, the existence
theorem `exists_secondChaosLimit` ensures that the fallback is not reached and
that `secondChaos res W μ` satisfies `IsSecondChaosLimit res W μ`.
(TeX 184–188.) -/
noncomputable def secondChaos {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (W : H → Ω → ℝ) (μ : Measure Ω) : Ω → ℝ := by
  classical
  exact if h : ∃ I : Ω → ℝ, IsSecondChaosLimit res W μ I then Classical.choose h else 0

end Basic
end RieszChaos
end
end

-- module RieszChaos.Main.ProcessData
section
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal
set_option linter.style.haveILetI false
namespace RieszChaos
/-- The closed time interval `[0,T]` on which the process theorem is stated
(`Coulomb-subcritical-rev1.tex`, TeX 196–209). -/
abbrev processTimeInterval (T : ℝ) : Set ℝ := Set.Icc 0 T

/-- For `T > 0`, `[0,T] ⊆ [0,T+1] = profileTimeInterval T`, so every time
appearing in `theorem_process` lies in the profile interval of `eq:base`
(TeX 106–114, 196–209). -/
lemma mem_profileTimeInterval_of_mem_processTimeInterval {T t : ℝ}
    (ht : t ∈ processTimeInterval T) : t ∈ profileTimeInterval T := sorry

/-- Under `BaseProfile`, the initial product law `G_0 = f_0^{⊗N}` is a
probability measure on `Config N` (TeX 85, 93, 106–114). -/
lemma isProbabilityMeasure_initialProductLaw_of_base {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (f 0) N) := sorry

universe u
/-- A packaged isonormal Gaussian process on a real Hilbert space `H`
(TeX 132–138 and 184–188): a probability space `(Ω, μ)` and a map
`W : H → Ω → ℝ` satisfying `IsonormalProcess μ W`.  Existence is already
proved in `RieszChaos.Infra.Isonormal` (`exists_isonormalProcess`); this
structure is only a packaging device so that the chosen isonormal process can
appear explicitly in the destination of `theorem_process` without becoming a
headline hypothesis. -/
structure IsonormalData (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- The underlying probability space `Ω` (TeX 132–138, 184–188). -/
  Ω : Type u
  /-- Measurable structure on `Ω`. -/
  [mΩ : MeasurableSpace Ω]
  /-- The probability law of the isonormal process (TeX 132–138, 184–188). -/
  μ : Measure Ω
  /-- `μ` is a probability measure. -/
  [prob : IsProbabilityMeasure μ]
  /-- The isonormal field `W : H → Ω → ℝ` (TeX 184–188). -/
  W : H → Ω → ℝ
  /-- The defining isonormal-process property. -/
  isonormal : IsonormalProcess μ W

/-- The time derivative `∂_t φ_t(z)` along the closed interval `[0,T]`,
defined as the within-interval directional derivative in the time variable at
fixed phase point `z` (TeX 198–200: tests are continuous with continuous time
derivative). -/
noncomputable def timeDerivOn (T : ℝ) (a : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  fderivWithin ℝ (fun s : ℝ => a s z) (processTimeInterval T) t (1 : ℝ)

/-- A time-dependent test function for `theorem_process` (TeX 198–200).

The physical representative `toFun t : Phase → ℝ` and its `L²(f_0 dz)` class
`toLp t ∈ L²(f_0 dz)` are both recorded, together with:

* explicit a.e. equality `toLp t =ᵐ toFun t`;
* zero average `∫ φ_t d(f_0 dz) = 0`, encoded via `integralCLM₂`;
* joint `C¹` regularity of `(t,z) ↦ φ_t(z)` on `[0,T] × Phase`;
* uniform `C_b¹` bounds on `φ_t` and on its time derivative `∂_t φ_t`
  (i.e. uniform bounds on the values and spatial gradients of both). -/
structure ProcessTest (f : ℝ → Phase → ℝ) (T : ℝ) where
  /-- Under `eq:base`, `f_0 dz` is finite; this instance lets the zero-average
  condition use `integralCLM₂` (TeX 85, 106–114, 134–135). -/
  [finiteMeasure : IsFiniteMeasure (vlasovMeasure f 0)]
  /-- The physical representative `(t,z) ↦ φ_t(z)` (TeX 198–200). -/
  toFun : ℝ → Phase → ℝ
  /-- The `L²(f_0 dz)` class of `φ_t` at each time (TeX 169–171, 198–200). -/
  toLp : ℝ → Lp ℝ 2 (vlasovMeasure f 0)
  /-- Explicit a.e. equality of the `L²` class from `centredL2` with the
  physical representative (TeX 169–171, 198–200). -/
  ae_eq_toLp : ∀ t ∈ processTimeInterval T, toLp t =ᵐ[vlasovMeasure f 0] toFun t
  /-- Zero average of each test representative via the integration functional
  `integralCLM₂` of `RieszChaos.Infra.CentredL2` (TeX 134–135, 198–200). -/
  zero_average : ∀ t ∈ processTimeInterval T,
    integralCLM₂ (vlasovMeasure f 0) (toLp t) = 0
  /-- Joint `C¹` regularity in time and phase on `[0,T] × Phase`
  (TeX 198–200). -/
  contDiff : ContDiffOn ℝ 1 (fun p : ℝ × Phase => toFun p.1 p.2)
    (processTimeInterval T ×ˢ (Set.univ : Set Phase))
  /-- Uniform bound on the values of `φ_t` (TeX 198–200: `C_b¹` bound). -/
  bound_value : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ processTimeInterval T, ∀ z : Phase,
    |toFun t z| ≤ C
  /-- Uniform bound on the spatial gradient of `φ_t` (TeX 198–200: `C_b¹`
  bound). -/
  bound_spatial_deriv : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ processTimeInterval T, ∀ z : Phase,
    ‖fderiv ℝ (toFun t) z‖ ≤ C
  /-- The time derivative is itself `C¹` in the phase variables, so the
  `fderiv` bound below is not a junk-value condition (TeX 198–200). -/
  contDiff_time_deriv : ∀ t ∈ processTimeInterval T,
    ContDiff ℝ 1 (timeDerivOn T toFun t)
  /-- Uniform bound on the time derivative `∂_t φ_t` (TeX 198–200, 660–662:
  the tests and their time derivatives have uniformly bounded `C_b¹` norms). -/
  bound_time_deriv : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ processTimeInterval T, ∀ z : Phase,
    |timeDerivOn T toFun t z| ≤ C
  /-- Uniform bound on the spatial gradient of the time derivative `∂_t φ_t`
  (TeX 198–200, 660–662). -/
  bound_time_deriv_spatial : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ processTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun z' : Phase => timeDerivOn T toFun t z') z‖ ≤ C

/-- Packaged data for the linearised Vlasov equation in its characteristics
frame (TeX 168–180, 184–194): the two-time characteristic family `Φ_{t,s}`,
the physical/pulled-back generator family `T_t`, and the bounded propagator
`U_{t,s}` with `U_t = U_{t,0}`, together with its action on constants and
averages. No spectral or Hilbert–Schmidt assertion is bundled here.

The propagator is stated on the full real space `Lp ℝ 2 (f_0 dz)`.  The fields
`fixesConstants` and `adjoint_fixesConstants` record that `U_t` and `U_t^*`
act as the identity on constants, which is the paper's constant extension from
`L²₀` (TeX 134–138, 169–171). Spectral resolutions of `A_t = U_t^*U_t-I`
are separate inputs to the Gaussian scalar terms, since that operator need
not be Hilbert–Schmidt at the Coulomb endpoint. -/
structure LinearisedData (α T : ℝ) (f : ℝ → Phase → ℝ) where
  /-- Under `eq:base`, `f_0 dz` is finite (indeed a probability measure), so
  the constant class lies in `L²(f_0 dz)` (TeX 85, 106–114, 134–135). -/
  [finiteMeasure : IsFiniteMeasure (vlasovMeasure f 0)]
  /-- Two-time characteristics `Φ_{t,s}` of `eq:vlasov` (TeX 88–92,
  168–171). -/
  Φ : ℝ → ℝ → Phase → Phase
  /-- The pulled-back linearised generator `T_t` as a bounded operator family
  on `L²(f_0 dz)` (TeX 172–180). -/
  Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  /-- The bounded two-parameter propagator `U_{t,s}` on `L²(f_0 dz)`
  (TeX 172–180). -/
  Ufam : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  /-- `Φ` is a Vlasov frame: characteristics with both pushforward and
  backward pushforward of `f_0 dz` (TeX 88–92, 168–178). -/
  frame : IsVlasovFrame α T f Φ
  /-- `U_{t,s}` is the linearised propagator with generator `T_t`
  represented by the pulled-back linearised kernels `T_t(Φ_{t,0}·, Φ_{t,0}·)`
  on `[0,T+1]` (TeX 172–180). -/
  T_continuous : ContinuousOn Tfam (profileTimeInterval T)
  propagator : IsLinearisedPropagator (profileTimeInterval T)
    (pulledBackKernel α f Φ) Tfam Ufam
  /-- `U_t = U_{t,0}` fixes constants (constant extension of the `L²₀`
  action, TeX 134–138, 169–171). -/
  fixesConstants : ∀ t ∈ profileTimeInterval T, FixesConstants (Ufam t 0)
  /-- `U_t^* = (U_{t,0})^*` fixes constants (TeX 134–138, 169–171). -/
  adjoint_fixesConstants : ∀ t ∈ profileTimeInterval T,
    FixesConstants ((Ufam t 0)†)
  /-- `U_t` preserves the average, so the centred `L²₀` frame is invariant
  (TeX 168–180). -/
  preserves_average : ∀ t ∈ profileTimeInterval T, ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
    integralCLM₂ (vlasovMeasure f 0) (Ufam t 0 x) = integralCLM₂ (vlasovMeasure f 0) x
  /-- `U_t^*` preserves the average, needed for covariance and its restriction
  to `L²₀` (TeX 168–194). -/
  adjoint_preserves_average : ∀ t ∈ profileTimeInterval T, ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
    integralCLM₂ (vlasovMeasure f 0) (((Ufam t 0)†) x) = integralCLM₂ (vlasovMeasure f 0) x

/-- A bounded operator on `L²(μ)` preserves the average if it preserves the
integral of every class.  This is the field-free predicate corresponding to the
`preserves_average` field of `LinearisedData`. -/
def PreservesAverage {μ : Measure Phase} [IsFiniteMeasure μ]
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ x : Lp ℝ 2 μ, integralCLM₂ μ (A x) = integralCLM₂ μ x

/-- If `A` preserves averages, then `A†` fixes constants. -/
lemma fixesConstants_adjoint_of_preservesAverage {μ : Measure Phase} [IsFiniteMeasure μ]
    {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hA : PreservesAverage A) :
    FixesConstants (A†) := sorry

/-- `FixesConstants A` implies `PreservesAverage A†`. -/
lemma adjoint_preservesAverage_of_fixesConstants {μ : Measure Phase} [IsFiniteMeasure μ]
    {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hA : FixesConstants A) :
    PreservesAverage (A†) := sorry

/-- If a kernel represented by a bounded operator on `L²(μ)` is separately
centred and has an integrable column bound (in particular, is a Schur kernel),
then the represented operator kills the average: its range is orthogonal to
the constants. -/
lemma integralCLM₂_eq_zero_of_represents_of_schur {μ : Measure Phase}
    [IsFiniteMeasure μ] {K : Phase → Phase → ℝ} (hK : IsSchurKernel μ K)
    (hcent : IsSeparatelyCentredKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T)
    (f : Lp ℝ 2 μ) :
    integralCLM₂ μ (T f) = 0 := sorry

/-- If the generator kills constants and is norm-continuous on `[0,b]`, then
the propagator `U_{t,0}` fixes constants for every `t ∈ [0,b]`.  The proof
compares `U_{r,0} c` with the constant solution `c` of the forward integral
equation and applies Gronwall's inequality. -/
lemma fixesConstants_of_killsConstants {μ : Measure Phase} [IsFiniteMeasure μ]
    {b : ℝ} {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator (Set.Icc 0 b) K T U)
    (hTcont : ContinuousOn T (Set.Icc 0 b))
    (hTkills : ∀ r ∈ Set.Icc 0 b, KillsConstants (T r))
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    FixesConstants (U t 0) := sorry

/-- If the generator kills the average on `[0,b]`, then the propagator
`U_{t,0}` preserves the average for every `t ∈ [0,b]`. -/
lemma preservesAverage_of_killsAverage {μ : Measure Phase} [IsFiniteMeasure μ]
    {b : ℝ} {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator (Set.Icc 0 b) K T U)
    (hTint : ∀ r ∈ Set.Icc 0 b, ∀ g : Lp ℝ 2 μ,
      integralCLM₂ μ (T r g) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    PreservesAverage (U t 0) := sorry

/-- The constructor `LinearisedPropagatorData → LinearisedData`: it derives the
four constant-action fields from the propagator integral equation, kernel
centring and the finite Schur bounds carried by `D`. -/
noncomputable def LinearisedData.ofPropagatorData
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData α T f) :
    LinearisedData α T f where
  finiteMeasure := D.finiteMeasure
  Φ := D.Φ
  Tfam := D.Tfam
  Ufam := D.Ufam
  frame := D.frame
  T_continuous := D.T_continuous
  propagator := D.propagator
  fixesConstants := by
    intro t ht
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    have hcentred := D.kernel_centred
    exact fixesConstants_of_killsConstants (b := T + 1) D.propagator D.T_continuous
      (fun r hr => RepresentsIntegralOperator.killsConstants (hcentred r hr)
        (D.propagator.represents r hr)) ht
  adjoint_fixesConstants := by
    intro t ht
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    have hcentred := D.kernel_centred
    have hschur := D.kernel_schur
    have hTint : ∀ r ∈ profileTimeInterval T, ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
        integralCLM₂ (vlasovMeasure f 0) (D.Tfam r g) = 0 := by
      intro r hr g
      exact integralCLM₂_eq_zero_of_represents_of_schur (hschur r hr) (hcentred r hr)
        (D.propagator.represents r hr) g
    exact fixesConstants_adjoint_of_preservesAverage
      (preservesAverage_of_killsAverage (b := T + 1) D.propagator hTint ht)
  preserves_average := by
    intro t ht
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    have hcentred := D.kernel_centred
    have hschur := D.kernel_schur
    have hTint : ∀ r ∈ profileTimeInterval T, ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
        integralCLM₂ (vlasovMeasure f 0) (D.Tfam r g) = 0 := by
      intro r hr g
      exact integralCLM₂_eq_zero_of_represents_of_schur (hschur r hr) (hcentred r hr)
        (D.propagator.represents r hr) g
    exact preservesAverage_of_killsAverage (b := T + 1) D.propagator hTint ht
  adjoint_preserves_average := by
    intro t ht
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    have hcentred := D.kernel_centred
    exact adjoint_preservesAverage_of_fixesConstants
      (fixesConstants_of_killsConstants (b := T + 1) D.propagator D.T_continuous
        (fun r hr => RepresentsIntegralOperator.killsConstants (hcentred r hr)
          (D.propagator.represents r hr)) ht)

/-- The time-`t` empirical field value along a flow family,
`X_{N,t}(a)(Z) = N^{-1/2} ∑_i a(Φ_{0,t}(S_t Z)_i)`, written through the
existing `pulledBackEmpiricalField` interface of `RieszChaos.Setting.Empirical`
with `Φ_{0,t} = backwardCharacteristic Φ t` (TeX 168–171, 181–182). -/
noncomputable def processFieldAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (S : ℝ → Config N → Config N)
    (t : ℝ) (a : Phase → ℝ) (Z : Config N) : ℝ :=
  pulledBackEmpiricalField (backwardCharacteristic D.Φ) t a (S t Z)

/-- The `Λ_{N,t}` path log-likelihood
`∑_i (log f_in(z_i(0)) − log f_t(z_i(t)))` of `eq:log` (TeX 97–100),
evaluated by the existing `pathLogRatio` interface of
`RieszChaos.Setting.Measures`. -/
noncomputable def processLambdaAt {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  pathLogRatio S f (f 0) t Z

/-- The adjoint-propagated test class `U_t^* φ_t = (U_{t,0})^*(φ_t)` in
`L²(f_0 dz)` (TeX 169–171, 184–194, 207–208). -/
noncomputable def adjointTestClass {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) (φ : ProcessTest f T) (t : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) :=
  ((U_t D.Ufam t)†) (φ.toLp t)

end RieszChaos
end
end

-- module RieszChaos.Infra.TV
section
section
open MeasureTheory
namespace RieszChaos
variable {α : Type*} {mα : MeasurableSpace α}
/-- The paper's total variation distance `‖μ - ν‖_TV := sup_A |μ(A) - ν(A)|`
(`Coulomb-subcritical-rev1.tex`, line 132).  Since Mathlib's
`MeasureTheory.tvDist` is the total variation norm of the signed measure
`μ - ν` (twice the paper's distance on probability measures), we set
`tvDistPaper μ ν = MeasureTheory.tvDist μ ν / 2`.  For non-finite measures
this inherits Mathlib's junk value `0`; the characterisation results below
assume probability (in particular finite) measures. -/
noncomputable def tvDistPaper (μ ν : Measure α) : ℝ := MeasureTheory.tvDist μ ν / 2

end RieszChaos
end
end

-- module RieszChaos.Main.CentredSigma
section
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal
set_option linter.style.haveILetI false
namespace RieszChaos
universe u
variable {X : Type u} [MeasurableSpace X]
/-- Restrict a bounded operator to the closed zero-average subspace, using a
proof that it preserves the average (TeX 132–138, 168–180). -/
noncomputable def centredRestriction {μ : Measure X} [IsFiniteMeasure μ]
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hA : ∀ x, integralCLM₂ μ (A x) = integralCLM₂ μ x) :
    centredL2 μ →L[ℝ] centredL2 μ :=
  A.restrict (p := centredL2 μ) (q := centredL2 μ) (fun x hx => by
    rw [mem_centredL2_iff] at hx ⊢
    rw [← integralCLM₂_apply, hA x, integralCLM₂_apply, hx])

/-- `Sigma_t = U_t U_t^*` preserves the average, by the two propagator
average-preservation fields (TeX 168–194). -/
lemma average_sigma {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    integralCLM₂ (vlasovMeasure f 0) (Sigma_t D.Ufam t x) = integralCLM₂ (vlasovMeasure f 0) x := sorry

/-- `Sigma_t` restricted to the zero-average Hilbert space `L²₀(f_0)`
(TeX 140–146, 168–194). -/
noncomputable def centredSigmaOperator {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0) := by
  letI := D.finiteMeasure
  exact centredRestriction (Sigma_t D.Ufam t) (average_sigma D ht)

/-- The covariance `I + (k/N)(Sigma_t - I)` on the centred Hilbert space
(TeX 146–151).  The hypothesis `hk : k ≤ N` gives `0 ≤ k/N ≤ 1`. -/
noncomputable def centredCovariance {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (k : ℕ) (_hk : k ≤ N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0) := by
  letI := D.finiteMeasure
  exact (1 : centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0)) +
    ((k : ℝ) / (N : ℝ)) • (centredSigmaOperator D t ht - 1)

/-- A countable orthonormal basis of the actual zero-average Hilbert space
`L²₀(μ)` (TeX 132–138).  The closure condition makes this a Hilbert basis,
not merely an orthonormal list. -/
structure CountableCentredBasis {X : Type u} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] where
  /-- Basis vectors in `L²₀(μ)` (TeX 132–138). -/
  b : ℕ → centredL2 μ
  /-- The basis is orthonormal (TeX 132–138). -/
  orthonormal : Orthonormal ℝ b
  /-- The span of the basis vectors is dense (TeX 132–138). -/
  dense : ⊤ ≤ Submodule.topologicalClosure (Submodule.span ℝ (Set.range b))

/-- Positivity of `I + (k/N)(Sigma_t - I)` for `k ≤ N` (TeX 146–151 and
184–194).  Its quadratic form is the convex combination
`(1-k/N) ‖x‖² + (k/N) ‖U_t^*x‖²`; this also covers `N = 0`. -/
theorem isCovarianceOperator_scaledSigma {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    IsCovarianceOperator (centredCovariance D k hk t ht) := sorry

end RieszChaos
end
end

-- module RieszChaos.Estimates.SignDefsPart1
section
section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators
namespace RieszChaos
/-- `h = N^{-x}` from a row of `eq:scales`. -/
noncomputable def signH (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.h N

/-- `R_* = N^{-z_*}`. -/
noncomputable def signRstar (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.Rstar N

/-- The coarse prediction radius `b`. -/
noncomputable def signB (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.b N

/-- The fine prediction radius `b'`. -/
noncomputable def signBPrime (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.bPrime N

/-- The switch length `m`. -/
noncomputable def signm (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.m N

/-- The inner force cutoff `a`. -/
noncomputable def signA (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.a N

/-- The velocity cutoff `w`. -/
noncomputable def signW (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.w N

/-- The switch weight `M = mb²`. -/
noncomputable def signM (row : ScalesRow) (N : ℕ) : ℝ :=
  signm row N * signB row N ^ 2

/-- The two rows printed in `eq:scales` are the allowed prediction scales. -/
def IsSignScaleRow (row : ScalesRow) : Prop :=
  row = scalesRowSubcritical ∨ row = scalesRowCoulomb

/-- The force `q(Y) = K(Y)(χ(|Y|/R_*)-χ(|Y|/a))` of Section 4. -/
noncomputable def predictionForce (α : ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Y : Pos) : Pos :=
  (χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)) • rieszKernel α Y

/-- `p = 1/(1-d)`. -/
noncomputable def predictionP (row : ScalesRow) : ℝ := 1 / (1 - (row.d : ℝ))

/-- `θ_l = (l/h)^{1/(1+p)}`. -/
noncomputable def predictionTheta (row : ScalesRow) (N : ℕ) (lval : ℝ) : ℝ :=
  (lval / signH row N) ^ (1 / (1 + predictionP row))

/-- `ρ_l(W) = ((θ_l²+|W|²)/(1+|W|²))^{1/2}`. -/
noncomputable def predictionRho (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (W : Pos) : ℝ :=
  Real.sqrt ((predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2))

/-- `B_l(W) = l ρ_l(W)^{-p}`. -/
noncomputable def predictionRadius (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (W : Pos) : ℝ :=
  lval * predictionRho row N lval W ^ (-predictionP row)

/-- The quadratic whose minimum defines the switch ellipsoid. -/
noncomputable def switchQuadratic (row : ScalesRow) (N : ℕ)
    (Y W : Pos) (τ : ℝ) : ℝ :=
  ‖Y + τ • W‖ ^ 2 / predictionRadius row N (signB row N) W ^ 2 +
    τ ^ 2 / signm row N ^ 2

/-- The minimiser `-Y·W/(|W|²+B²/m²)` given at TeX 1505–1506. -/
noncomputable def switchMinimizer (row : ScalesRow) (N : ℕ) (Y W : Pos) : ℝ :=
  -⟪Y, W⟫_ℝ /
    (‖W‖ ^ 2 + predictionRadius row N (signB row N) W ^ 2 / signm row N ^ 2)

/-- The ellipsoid minimum, evaluated at the explicit minimiser. -/
noncomputable def switchMinimum (row : ScalesRow) (N : ℕ) (Y W : Pos) : ℝ :=
  switchQuadratic row N Y W (switchMinimizer row N Y W)

/-- The support indicator `S_ik` (one when the ellipsoid minimum is at most
`8`, zero otherwise). -/
noncomputable def switchS (row : ScalesRow) (N : ℕ) (zi zk : Phase) : ℝ :=
  if switchMinimum row N (position zi - position zk) (velocity zi - velocity zk) ≤ 8
  then 1 else 0

noncomputable def smoothExtend (χ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then χ 0 else χ r

noncomputable def crossPos (u v : Pos) : Pos :=
  WithLp.toLp 2 ((WithLp.equiv 2 (Fin 3 → ℝ)) u ⨯₃ (WithLp.equiv 2 (Fin 3 → ℝ)) v)

noncomputable def sureBasis (i : Fin 3) : Pos := EuclideanSpace.single i (1 : ℝ)

noncomputable def curlSecond (G : Pos × Pos → Pos) (p : Pos × Pos) : Pos :=
  let DG := fderiv ℝ G p
  let e : Fin 3 → Pos × Pos := fun i => ((0 : Pos), sureBasis i)
  WithLp.toLp 2 ![
    DG (e 1) 2 - DG (e 2) 1,
    DG (e 2) 0 - DG (e 0) 2,
    DG (e 0) 1 - DG (e 1) 0
  ]

noncomputable def predictionQField (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (p : Pos × Pos) : Pos :=
  (1 - smoothExtend χ (‖p.1‖ / predictionRadius row N lval p.2)) •
    crossPos (rieszKernel α p.1) p.2

noncomputable def predictionQ (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Y W : Pos) : Pos :=
  if h : 0 < lval ∧ 1 ≤ N then
    (1 / 2 : ℝ) • curlSecond (predictionQField α χ row N lval) (Y, W)
  else 0

noncomputable def integralUpdate (rhs : ℝ → Pos) (z0 : Phase) (u : ℝ) : Phase :=
  (position z0 + ∫ r in (0 : ℝ)..u, (velocity z0 + ∫ q in (0 : ℝ)..r, rhs q),
   velocity z0 + ∫ r in (0 : ℝ)..u, rhs r)

end RieszChaos
end
end

-- module RieszChaos.Estimates.SignDefsPart2
section
section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators
namespace RieszChaos
open scoped BigOperators
noncomputable def independentPath (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (u : ℝ) (z : Phase) : Phase :=
  Φ (s + u) s z

def predictionIndexSet {N : ℕ} (i j : Fin N) : Finset (Fin N) :=
  (Finset.univ.erase i).erase j

structure IndependentVlasovFlow (α T : ℝ) (f : ℝ → Phase → ℝ) where
  Φ : ℝ → ℝ → Phase → Phase
  characteristic : IsVlasovCharacteristicFamily α T f Φ
  measurable : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2)

noncomputable def backgroundPath (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) :
    ℕ → Fin N → ℝ → Config N → Phase
  | 0, k, u, Z => independentPath Φ s u (Z k)
  | t + 1, k, u, Z =>
      if _hk : k = i ∨ k = j then independentPath Φ s u (Z k)
      else
        integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
            predictionQ α χ row N (if t + 1 = n then signBPrime row N else signB row N)
              (position (backgroundPath α χ row Φ n s N i j t k r Z -
                backgroundPath α χ row Φ n s N i j t p' r Z))
              (velocity (backgroundPath α χ row Φ n s N i j t k r Z -
                backgroundPath α χ row Φ n s N i j t p' r Z)))
          (Z k) u

noncomputable def testedPath (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N) :
    ℕ → ℝ → Config N → Phase
  | 0, u, Z => independentPath Φ s u (Z start)
  | t + 1, u, Z =>
      integralUpdate
        (fun r => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
          predictionQ α χ row N (signB row N)
            (position (testedPath α χ row Φ n s N i j start t r Z -
              backgroundPath α χ row Φ n s N i j n k r Z))
            (velocity (testedPath α χ row Φ n s N i j start t r Z -
              backgroundPath α χ row Φ n s N i j n k r Z)))
        (Z start) u

noncomputable def predictedPath (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j k : Fin N) (u : ℝ)
    (Z : Config N) : Phase :=
  if hij : i ≠ j then
    if hki : k = i then
      testedPath α χ row Φ n s N i j i n u Z
    else if hkj : k = j then
      testedPath α χ row Φ n s N i j j n u Z
    else
      backgroundPath α χ row Φ n s N i j n k u Z
  else
    independentPath Φ s u (Z k)

/-- The predicted multiplier
`L_{ij}(u) = (ψ_{s+u}(Z_i^*)-ψ_{s+u}(Z_j^*)) · q(X_i^*-X_j^*)
(1-χ(|V_i^*-V_j^*|/w))`, evaluated on the explicit recursive prediction
`predictedPath` with `n` updates. -/
noncomputable def predictionL {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f) (n : ℕ)
    (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  let Zi := predictedPath α χ row flow.Φ n s N i j i u Z
  let Zj := predictedPath α χ row flow.Φ n s N i j j u Z
  ⟪velocityScore f (s + u) Zi - velocityScore f (s + u) Zj,
    predictionForce α χ row N (position Zi - position Zj)⟫_ℝ *
    (1 - χ (‖velocity Zi - velocity Zj‖ / signW row N))

/-- A pair block, or a triple block with a multiplier depending on the
indicated initial marks `z_i,z_k`. -/
inductive SignBlock (N : ℕ) where
  | pair (i j : Fin N) (hij : i ≠ j) : SignBlock N
  | triple (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (Θ : Phase → Phase → ℝ) : SignBlock N

namespace SignBlock
/-- The labels occurring in a block. -/
def indices {N : ℕ} : SignBlock N → Finset (Fin N)
  | pair i j _ => {i, j}
  | triple i j k _ _ _ _ => {i, j, k}

/-- Whether a block is a triple. -/
def isTriple {N : ℕ} : SignBlock N → Bool
  | pair _ _ _ => false
  | triple _ _ _ _ _ _ _ => true

/-- The multiplier of a block (`1` for a pair). -/
def multiplier {N : ℕ} : SignBlock N → Phase → Phase → ℝ
  | pair _ _ _ => fun _ _ => 1
  | triple _ _ _ _ _ _ Θ => Θ

/-- Measurability of the block multiplier. -/
def valid {N : ℕ} : SignBlock N → Prop
  | pair _ _ _ => True
  | triple _ _ _ _ _ _ Θ => Measurable (Function.uncurry Θ)

/-- The value `Θ_e L_{i_ej_e}(u_e)` of a block, with the explicit
pair-dependent predicted paths. -/
noncomputable def value {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f) (n : ℕ)
    {N : ℕ} (b : SignBlock N) (s u : ℝ) (Z : Config N) : ℝ :=
  match b with
  | pair i j _ => predictionL row χ flow n s i j u Z
  | triple i j k _ _ _ Θ => Θ (Z i) (Z k) * predictionL row χ flow n s i j u Z

end SignBlock
/-- Pairwise disjointness of the blocks' label sets. -/
def SignBlocksDisjoint {N r : ℕ} (blocks : Fin r → SignBlock N) : Prop :=
  Pairwise fun e₁ e₂ => Disjoint (SignBlock.indices (blocks e₁))
    (SignBlock.indices (blocks e₂))

/-- The number of triple blocks. -/
def signTripleCount {N r : ℕ} (blocks : Fin r → SignBlock N) : ℕ :=
  ∑ e : Fin r, if (blocks e).isTriple then 1 else 0

/-- The product whose expectation is estimated in `eq:sign`. -/
noncomputable def signProduct {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f) (n : ℕ)
    {N r : ℕ} (blocks : Fin r → SignBlock N) (s : ℝ)
    (u : Fin r → ℝ) (Z : Config N) : ℝ :=
  ∏ e : Fin r, SignBlock.value row χ flow n (blocks e) s (u e) Z

end RieszChaos
end
end

-- module RieszChaos.Soft.Setup
section
section
open MeasureTheory
namespace RieszChaos
/-- The time interval `[0,T]` used in Theorem 19 (TeX 3020–3039). -/
abbrev softTimeInterval (T : ℝ) : Set ℝ := Set.Icc 0 T

/-- The scale `d_N := N^{-σ}` of TeX 2992, total in `N` and `σ`.  At `N = 0`
and `σ > 0` Lean's real power convention gives `d_0 = 0`; at `N = 1` it gives
`d_1 = 1`. -/
noncomputable def softCutoffScale (σ : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-σ)

/-- The logarithmic parameter `ℓ_N := log(1/d_N)` of TeX 2993. -/
noncomputable def softLogScale (σ : ℝ) (N : ℕ) : ℝ :=
  Real.log (1 / softCutoffScale σ N)

/-- The convolution field `E_t(x) = ∫ ρ_t(y) K(x - y) dy` associated with a
force kernel `K : Pos → Pos`.  For `K = rieszKernel α` this is `rieszField α`
of `RieszChaos.Setting.Profile`; for `K = regularisedKernel α χ d` it is the
regularised field `E_t^d` used in Section 8. -/
noncomputable def kernelRieszField (K : Pos → Pos) (f : ℝ → Phase → ℝ)
    (t : ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, spatialDensity f t y • K (x - y)

/-- Classical Vlasov solution on `[0,T]` for the force kernel `K`, in the
same `fderivWithin` convention as `IsClassicalVlasovOnInterval` of
`RieszChaos.Setting.Profile` (TeX 88–92, 2986–2991). -/
structure IsClassicalVlasovWithKernelOnInterval (K : Pos → Pos) (T : ℝ)
    (f : ℝ → Phase → ℝ) : Prop where
  /-- Joint `C¹` regularity in `(t, z)` on `[0,T] × Phase`. -/
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2)
    ((softTimeInterval T) ×ˢ (Set.univ : Set Phase))
  /-- Phase integrability of `f_t` on `[0,T]`. -/
  integrable : ∀ t ∈ softTimeInterval T, Integrable (f t)
  /-- Integrability of each velocity slice. -/
  spatialDensity_integrable : ∀ t ∈ softTimeInterval T, ∀ x : Pos,
    Integrable (fun v : Pos => f t (x, v))
  /-- Integrability of the convolution defining the field. -/
  field_integrable : ∀ t ∈ softTimeInterval T, ∀ x : Pos,
    Integrable (fun y : Pos => spatialDensity f t y • K (x - y))
  /-- The Vlasov equation `∂_t f + v·∇_x f + E_t·∇_v f = 0` on `[0,T]`. -/
  equation : ∀ t ∈ softTimeInterval T, ∀ z : Phase,
    fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
      ((softTimeInterval T) ×ˢ (Set.univ : Set Phase)) (t, z)
      (1, (velocity z, kernelRieszField K f t (position z))) = 0

/-- Smoothness in the phase variable, joint `C¹` regularity in time and phase,
and uniform rapid decay through phase derivative order two (TeX 2896–2991).
`iteratedFDeriv ℝ j (g t) z` controls all multiindex derivatives of order
`j`; `j = 0` is the value itself. -/
structure SoftRegularity (T : ℝ) (g : ℝ → Phase → ℝ) : Prop where
  joint_contDiff : ContDiffOn ℝ 1 (fun p : ℝ × Phase => g p.1 p.2)
    ((softTimeInterval T) ×ˢ (Set.univ : Set Phase))
  slice_contDiff : ∀ t ∈ softTimeInterval T,
    ContDiff ℝ (⊤ : ℕ∞) (g t)
  rapid_decay : ∀ j : ℕ, j ≤ 2 → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ softTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (g t) z‖ ≤ C

/-- Uniform-in-`N` version of `SoftRegularity` for the regularised profile
family `fd N`.  The constants are independent of `N`, matching the
"uniform rapid decay" assumption of TeX 2988–2989 so that `T` in
`theo:soft` is independent of `N`. -/
structure SoftUniformRegularity (T : ℝ) (g : ℕ → ℝ → Phase → ℝ) : Prop where
  joint_contDiff : ∀ N, ContDiffOn ℝ 1 (fun p : ℝ × Phase => g N p.1 p.2)
    ((softTimeInterval T) ×ˢ (Set.univ : Set Phase))
  slice_contDiff : ∀ N, ∀ t ∈ softTimeInterval T,
    ContDiff ℝ (⊤ : ℕ∞) (g N t)
  rapid_decay : ∀ j : ℕ, j ≤ 2 → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ N, ∀ t ∈ softTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (g N t) z‖ ≤ C

/-- Uniform boundedness and Lipschitz continuity in the phase variable on
`[0,T]` (TeX 111–112 and 2988–2991), with respect to `phaseDist`. -/
structure SoftBoundedLipschitz (T : ℝ) (g : ℝ → Phase → Pos) : Prop where
  bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ softTimeInterval T, ∀ z : Phase, ‖g t z‖ ≤ C
  lipschitz : ∃ L : ℝ, 0 ≤ L ∧
    ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      ‖g t z - g t z'‖ ≤ L * phaseDist z z'

/-- Uniform-in-`N` version of `SoftBoundedLipschitz`. -/
structure SoftUniformBoundedLipschitz (T : ℝ) (g : ℕ → ℝ → Phase → Pos) : Prop where
  bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ N, ∀ t ∈ softTimeInterval T, ∀ z : Phase, ‖g N t z‖ ≤ C
  lipschitz : ∃ L : ℝ, 0 ≤ L ∧
    ∀ N, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      ‖g N t z - g N t z'‖ ≤ L * phaseDist z z'

/-- Explicit numerical profile bounds of Theorem 19 (TeX 2986–2991), shared
by the limiting Coulomb profile `f` and the regularised family `f^{d_N}`.

* `decay j k` is the constant in the rapid-decay estimate of phase
  derivative order `j` against `⟨z⟩^k` (used for `j ≤ 2`);
* `field_bound`, `field_lipschitz` bound the Coulomb / regularised field
  and its phase Lipschitz constant on `[0,T0]`;
* `score_bound`, `score_lipschitz` bound the velocity score
  `ψ = ∇_v log f` and its phase Lipschitz constant on `[0,T0]`.

These are the only numerical constants on which the time `T` of
`theorem_soft` may depend, besides `σ`, `T0`, `χ` and the profile laws. -/
structure SoftBounds where
  decay : ℕ → ℕ → ℝ
  decay_nonneg : ∀ j k : ℕ, 0 ≤ decay j k
  field_bound : ℝ
  field_bound_nonneg : 0 ≤ field_bound
  field_lipschitz : ℝ
  field_lipschitz_nonneg : 0 ≤ field_lipschitz
  score_bound : ℝ
  score_bound_nonneg : 0 ≤ score_bound
  score_lipschitz : ℝ
  score_lipschitz_nonneg : 0 ≤ score_lipschitz

/-- The limiting Coulomb profile `f_s` of TeX 2986–2991: positive initial
datum, initial probability density, classical Vlasov solution for
`K = K^2` on `[0,T0]`, smooth with uniform rapid decay through phase
order two, and with uniformly bounded Lipschitz Coulomb field and velocity
score.

The field `positive` is the initial-time positivity of the common datum
of TeX 2995–2996 (`f_0(z) > 0` for all `z`); positivity at later times
`t ∈ [0,T0]` is derived as `SoftProfileCoulomb.positive_at` in
`RieszChaos.ProofsB.SoftPositivity` by transport along the characteristics. -/
structure SoftProfileCoulomb (T0 : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  positive : ∀ z : Phase, 0 < f 0 z
  initial_mass_one : (∫ z : Phase, f 0 z ∂(volume : Measure Phase)) = 1
  classical : IsClassicalVlasovWithKernelOnInterval (rieszKernel 2) T0 f
  regularity : SoftRegularity T0 f
  field_boundedLipschitz : SoftBoundedLipschitz T0
    (fun t z => kernelRieszField (rieszKernel 2) f t (position z))
  score_boundedLipschitz : SoftBoundedLipschitz T0 (velocityScore f)

/-- The limiting Coulomb profile together with the explicit constants of
`SoftBounds`.  The inherited fields are the same profile laws as in
`SoftProfileCoulomb`; the additional fields state that the decay constants
and the field/score bounds and Lipschitz constants are bounded by `B`. -/
structure SoftProfileCoulombBounded (T0 : ℝ) (B : SoftBounds)
    (f : ℝ → Phase → ℝ) : Prop extends SoftProfileCoulomb T0 f where
  decay_bound : ∀ j : ℕ, j ≤ 2 → ∀ k : ℕ, ∀ t ∈ softTimeInterval T0,
    ∀ z : Phase,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (f t) z‖ ≤ B.decay j k
  field_bound : ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
    ‖kernelRieszField (rieszKernel 2) f t (position z)‖ ≤ B.field_bound
  field_lipschitz : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
    ‖kernelRieszField (rieszKernel 2) f t (position z) -
      kernelRieszField (rieszKernel 2) f t (position z')‖ ≤
        B.field_lipschitz * phaseDist z z'
  score_bound : ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
    ‖velocityScore f t z‖ ≤ B.score_bound
  score_lipschitz : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
    ‖velocityScore f t z - velocityScore f t z'‖ ≤
      B.score_lipschitz * phaseDist z z'

/-- The regularised field `E_t^{d_N}(x)` for the family of profiles `fd`. -/
noncomputable def softRegularisedFieldFamily (σ : ℝ) (χ : ℝ → ℝ)
    (fd : ℕ → ℝ → Phase → ℝ) (N : ℕ) (t : ℝ) (z : Phase) : Pos :=
  regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) t (position z)

/-- The regularised family `f_s^{d_N}` of TeX 2986–2991, uniformly in `N`.

The field `positive` is the initial-time positivity of the common datum
of TeX 2995–2996 (`fd N 0 z > 0` for all `z` and `N`); positivity at later
times `t ∈ [0,T0]` is derived as `SoftRegularisedFamily.positive_at` in
`RieszChaos.ProofsB.SoftPositivity` by transport along the characteristics. -/
structure SoftRegularisedFamily (σ : ℝ) (T0 : ℝ) (χ : ℝ → ℝ)
    (fd : ℕ → ℝ → Phase → ℝ) : Prop where
  positive : ∀ N, ∀ z : Phase, 0 < fd N 0 z
  classical : ∀ N, IsClassicalVlasovWithKernelOnInterval
    (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N)
  regularity : SoftUniformRegularity T0 fd
  field_boundedLipschitz : SoftUniformBoundedLipschitz T0
    (softRegularisedFieldFamily σ χ fd)
  score_boundedLipschitz : SoftUniformBoundedLipschitz T0
    (fun N => velocityScore (fd N))

/-- The regularised family together with the shared constants of
`SoftBounds`, uniform in the regularisation parameter `N`. -/
structure SoftRegularisedFamilyBounded (σ T0 : ℝ) (χ : ℝ → ℝ)
    (B : SoftBounds) (fd : ℕ → ℝ → Phase → ℝ) : Prop
    extends SoftRegularisedFamily σ T0 χ fd where
  decay_bound : ∀ j : ℕ, j ≤ 2 → ∀ k : ℕ, ∀ N : ℕ,
    ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (fd N t) z‖ ≤ B.decay j k
  field_bound : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
    ‖softRegularisedFieldFamily σ χ fd N t z‖ ≤ B.field_bound
  field_lipschitz : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
    ‖softRegularisedFieldFamily σ χ fd N t z -
      softRegularisedFieldFamily σ χ fd N t z'‖ ≤
        B.field_lipschitz * phaseDist z z'
  score_bound : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
    ‖velocityScore (fd N) t z‖ ≤ B.score_bound
  score_lipschitz : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
    ‖velocityScore (fd N) t z - velocityScore (fd N) t z'‖ ≤
      B.score_lipschitz * phaseDist z z'

/-- Full hypothesis package of `theo:soft` from TeX 2986–3018: a smooth
cutoff `χ`, `0 < σ < 1/3`, a common positivity interval `[0,T0]`, explicit
profile bounds `B`, a limiting Coulomb profile and a regularised family
with the same initial datum and constants bounded by `B`. -/
structure SoftSetup (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds)
    (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ) : Prop where
  hσ0 : 0 < σ
  hσ : σ < 1 / 3
  hT0 : 0 < T0
  cutoff : SmoothCutoff χ
  limiting : SoftProfileCoulombBounded T0 B f
  regularised : SoftRegularisedFamilyBounded σ T0 χ B fd
  same_initial : ∀ N, fd N 0 = f 0

/-- The acceleration of particle `i` under the regularised kernel
`K^d = regularisedKernel 2 χ d`, namely
`N^{-1} ∑_{j ≠ i} K^d(x_i - x_j)`. -/
noncomputable def regularisedAcceleration {N : ℕ} (χ : ℝ → ℝ) (d : ℝ)
    (Z : Config N) (i : Fin N) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
    regularisedKernel 2 χ d (configPosition Z i - configPosition Z j)

/-- The regularised particle vector field `(v_i, 𝔞_i^d)`. -/
noncomputable def regularisedParticleField {N : ℕ} (χ : ℝ → ℝ) (d : ℝ)
    (Z : Config N) : Config N :=
  fun i => (configVelocity Z i, regularisedAcceleration χ d Z i)

/-- A global smooth flow of the regularised particle system.  Unlike
`IsRieszParticleFlow`, the force `K^d` is smooth and bounded for `d > 0`
(and is the zero kernel at `d = 0`), so the flow is defined for every
configuration and preserves Lebesgue measure globally; collision-freeness is
not claimed pointwise. -/
structure IsRegularisedParticleFlow {N : ℕ} (χ : ℝ → ℝ) (d : ℝ)
    (S : ℝ → Config N → Config N) : Prop where
  zero : ∀ Z : Config N, S 0 Z = Z
  measurable : ∀ t : ℝ, Measurable (S t)
  deriv : ∀ (t : ℝ) (Z : Config N),
    HasDerivAt (fun s : ℝ => S s Z) (regularisedParticleField χ d (S t Z)) t
  flow_add : ∀ (s t : ℝ) (Z : Config N), S (s + t) Z = S s (S t Z)
  volume_preserving : ∀ t : ℝ,
    MeasurePreserving (S t) (volume : Measure (Config N)) (volume : Measure (Config N))

/-- Under `SoftSetup`, the initial product law `f_0^{⊗N}` is a probability
measure for every `N` (including `N = 0`). -/
lemma softInitialProductLaw_isProbability {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (f 0) N) := sorry

end RieszChaos
end
end

-- module RieszChaos.Soft.Coefficient
section
section
open MeasureTheory
open scoped InnerProduct InnerProductSpace RealInnerProductSpace NNReal ENNReal
namespace RieszChaos
/-- The orthogonal projection onto `w^⊥` in `ℝ³`, written without a case
split as `I - (‖w‖²)⁻¹ • (w ⊗ w)`.  At `w = 0` the second term is `0` by
Lean's inverse convention, so the result is the identity, which is the
orthogonal projection onto `0^⊥ = ℝ³`. -/
noncomputable def softPerpProjection (w : Pos) : Pos →L[ℝ] Pos :=
  (ContinuousLinearMap.id ℝ Pos) -
    ((‖w‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ w w)

/-- The Landau-entropy-dissipation integrand of TeX 3002–3007 at fixed
spatial point `x` and velocities `v, w`:
`f_s(x,v) f_s(x,w) |Π_{(v-w)^⊥}(ψ_s(x,v) - ψ_s(x,w))|² / |v-w|`.
It is total in all arguments; at `v = w` the quotient is Lean's `0`. -/
noncomputable def landauIntegrand (f : ℝ → Phase → ℝ) (s : ℝ)
    (x v w : Pos) : ℝ :=
  f s (x, v) * f s (x, w) *
    ‖softPerpProjection (v - w)
      (velocityScore f s (x, v) - velocityScore f s (x, w))‖ ^ 2 /
    ‖v - w‖

/-- The coefficient `I_s` of TeX 3002–3007:
`∫_{ℝ³} ∫_{ℝ³} ∫_{ℝ³} f_s(x,v) f_s(x,w)
 |Π_{(v-w)^⊥}(ψ_s(x,v) - ψ_s(x,w))|² / |v-w| dx dv dw`. -/
noncomputable def landauCoefficient (f : ℝ → Phase → ℝ) (s : ℝ) : ℝ :=
  ∫ x : Pos, ∫ v : Pos, ∫ w : Pos, landauIntegrand f s x v w

/-- `β(t) := π ∫_0^t I_s ds` of TeX 3008.  This is the oriented interval
integral; for `t < 0` it is a total extension not used by the theorem. -/
noncomputable def softBeta (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  Real.pi * ∫ s in (0)..t, landauCoefficient f s

/-- `κ := π I_0` of TeX 3009. -/
noncomputable def softKappa (f : ℝ → Phase → ℝ) : ℝ :=
  Real.pi * landauCoefficient f 0

end RieszChaos
end
end

-- module RieszChaos.Soft.Trajectory
section
section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace RieszChaos
/-- The centred and rescaled likelihood at time `t` (TeX 3023–3024):
`(Λ_{N,t} - ℓ_N β(t)) / √ℓ_N`.  Total in all arguments, including
`N = 0, 1` where `ℓ_N = 0`. -/
noncomputable def softScaledLikelihoodAt (σ : ℝ) (β : ℝ → ℝ) {N : ℕ}
    (S : ℝ → Config N → Config N) (fd : ℝ → Phase → ℝ)
    (fin : Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  (pathLogRatio S fd fin t Z - softLogScale σ N * β t) /
    Real.sqrt (softLogScale σ N)

/-- The initial-layer likelihood at time `u` (TeX 3025–3026):
`Λ_{N,u/ℓ_N}` evaluated at the initial configuration. -/
noncomputable def softInitialLayerLikelihoodAt (σ : ℝ) {N : ℕ}
    (S : ℝ → Config N → Config N) (fd : ℝ → Phase → ℝ)
    (fin : Phase → ℝ) (u : ℝ) (Z : Config N) : ℝ :=
  pathLogRatio S fd fin (u / softLogScale σ N) Z

/-- Continuity of `u ↦ Λ_{N,u/ℓ_N}` on `[0,M]` once `ℓ_N > 0` and
`M/ℓ_N ≤ T0`. -/
theorem continuousOn_softInitialLayerLikelihoodAt_regularised {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {M : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ (softCutoffScale σ N) S)
    (Z : Config N) (hℓpos : 0 < softLogScale σ N)
    (hMle : M / softLogScale σ N ≤ T0) :
    ContinuousOn (fun u : ℝ =>
      softInitialLayerLikelihoodAt σ S (fd N) (f 0) u Z) (softTimeInterval M) := sorry

/-- The first path-valued random variable of Theorem 19:
`Z ↦ (t ↦ (Λ_{N,t}(Z) - ℓ_N β(t))/√ℓ_N) ∈ C([0,T],ℝ)`, with the zero
continuous map as total fallback when the explicit formula is not
continuous.  On `SoftSetup` and `T ≤ T0` it agrees with the explicit
continuous map for every collision-free `Z` (indeed for every `Z`). -/
noncomputable def softFirstPath (σ : ℝ) (β : ℝ → ℝ) {T : ℝ} {N : ℕ}
    (S : ℝ → Config N → Config N) (fd : ℝ → Phase → ℝ)
    (fin : Phase → ℝ) (Z : Config N) : C(softTimeInterval T, ℝ) := by
  classical
  exact if h : Continuous (fun t : softTimeInterval T =>
      softScaledLikelihoodAt σ β S fd fin t.1 Z) then
    ⟨fun t => softScaledLikelihoodAt σ β S fd fin t.1 Z, h⟩
  else 0

/-- The second path-valued random variable of Theorem 19 specialized to a
`SoftSetup` and a regularised flow family.  It splits on the `N`-dependent
condition `0 < ℓ_N` and `M/ℓ_N ≤ T0` (not on `Z`): when the condition holds
it is the explicit continuous map by the proved continuity lemma, and
otherwise it is the zero continuous map.  Eventually in `N` the condition
holds for every fixed `M`, so only finitely many `N` use the fallback. -/
noncomputable def softSecondPathWithin {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {M : ℝ} {N : ℕ}
    (S : ℝ → Config N → Config N)
    (hS : IsRegularisedParticleFlow χ (softCutoffScale σ N) S)
    (Z : Config N) : C(softTimeInterval M, ℝ) := by
  classical
  exact if hgood : 0 < softLogScale σ N ∧ M / softLogScale σ N ≤ T0 then
    ⟨fun u : softTimeInterval M =>
        softInitialLayerLikelihoodAt σ S (fd N) (f 0) u.1 Z,
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_softInitialLayerLikelihoodAt_regularised h hS Z hgood.1 hgood.2)⟩
  else 0

/-- The joint pair of paths of Theorem 19 using the `N`-split second path:
an element of `C([0,T],ℝ) × C([0,M],ℝ)`. -/
noncomputable def softJointPathWithin {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {T M : ℝ} {N : ℕ}
    (S : ℝ → Config N → Config N)
    (hS : IsRegularisedParticleFlow χ (softCutoffScale σ N) S)
    (Z : Config N) :
    C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ) :=
  (softFirstPath σ (softBeta f) S (fd N) (f 0) Z,
    softSecondPathWithin h S hS Z)

end RieszChaos
end
end

-- module RieszChaos.Soft.GaussianDefs
section
section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace RieszChaos
/-- Finite-dimensional independence of two processes `B, B̃ : ℝ≥0 → Ω → ℝ`:
for every pair of finite time sets `I, J`, the restricted finite-dimensional
random vectors are independent under `μ`.  This is the standard
finite-dimensional meaning of independence of two Brownian motions and
avoids choosing a product-measurable structure on all of `ℝ≥0 → ℝ`. -/
def softIndependentBrownian {Ω : Type} {mΩ : MeasurableSpace Ω}
    (B Btilde : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ I J : Finset ℝ≥0,
    @IndepFun Ω (↥I → ℝ) (↥J → ℝ) mΩ inferInstance inferInstance
      (fun ω => I.restrict (fun t => B t ω))
      (fun ω => J.restrict (fun t => Btilde t ω)) μ

/-- A probability-space model for the joint Gaussian limit of Theorem 19
(TeX 3023–3027): independent standard Brownian motions `B`, `B̃` and
continuous paths realizing `B(2β(t))` and `κ u + B̃(2κ u)` almost surely. -/
structure SoftGaussianLimit (β : ℝ → ℝ) (κ T M : ℝ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  μ : Measure Ω
  prob : @IsProbabilityMeasure Ω mΩ μ
  B : ℝ≥0 → Ω → ℝ
  Btilde : ℝ≥0 → Ω → ℝ
  brownian_B : @IsBrownianReal Ω mΩ B μ
  brownian_Btilde : @IsBrownianReal Ω mΩ Btilde μ
  independent : @softIndependentBrownian Ω mΩ B Btilde μ
  pathFirst : Ω → C(softTimeInterval T, ℝ)
  pathSecond : Ω → C(softTimeInterval M, ℝ)
  measurable_pair :
    @Measurable Ω (C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ))
      mΩ inferInstance (fun ω => (pathFirst ω, pathSecond ω))
  ae_pathFirst : ∀ᵐ ω ∂μ, ∀ t : softTimeInterval T,
    pathFirst ω t = B (Real.toNNReal (2 * β t.1)) ω
  ae_pathSecond : ∀ᵐ ω ∂μ, ∀ u : softTimeInterval M,
    pathSecond ω u = κ * u.1 + Btilde (Real.toNNReal (2 * κ * u.1)) ω

/-- The pair of continuous paths attached to a Gaussian limit model. -/
noncomputable def softGaussianPair {β : ℝ → ℝ} {κ T M : ℝ}
    (L : SoftGaussianLimit β κ T M) (ω : L.Ω) :
    C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ) :=
  (L.pathFirst ω, L.pathSecond ω)

end RieszChaos
end
end

-- module RieszChaos.Main.FieldPath
section
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace RieszChaos
/-- A collision-safe empirical field path.  On the collision set it defaults
to the zero continuous map; on collision-free configurations it is the path
proved continuous by `continuous_processFieldComponent`. -/
noncomputable def processFieldPath {α T : ℝ} {f : ℝ → Phase → ℝ}
    (_hT : 0 < T) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N) (_hS : IsRieszParticleFlow α S)
    {m : ℕ} (φ : Fin m → ProcessTest f T) (Z : Config N) :
    C(processTimeInterval T, Fin m → ℝ) := by
  classical
  exact if hZ : IsCollisionFree Z then
    if h : Continuous (fun t : processTimeInterval T => fun k : Fin m =>
        processFieldAt D S t.1 ((φ k).toFun t.1) Z) then
      ⟨fun t : processTimeInterval T => fun k : Fin m =>
        processFieldAt D S t.1 ((φ k).toFun t.1) Z, h⟩
    else 0
  else 0

end RieszChaos
end
end

-- module RieszChaos.Information.PosteriorDefs
section
set_option autoImplicit false
set_option relaxedAutoImplicit false
section
open MeasureTheory Filter
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder Topology
namespace RieszChaos
/-- The parameter space `ℝ^ℓ`, with its Euclidean metric. -/
abbrev ParameterSpace (ell : ℕ) : Type := EuclideanSpace ℝ (Fin ell)

/-- The doubled parameter box `η ∈ [-2a,2a]^ℓ` on which the spectral and
derivative assumptions of `lem:posterior` are imposed (TeX 2530–2536). -/
def doubledParameterBox (a : ℝ) (ell : ℕ) : Set (ParameterSpace ell) :=
  {η | ∀ i : Fin ell, |η i| ≤ 2 * a}

def JointMeasurableOnDoubledBox {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ) : Prop :=
  Measurable (fun p : (doubledParameterBox a ell) × Phase =>
    g (p.1 : ParameterSpace ell) p.2)

/-- Uniform probability measure on one interval `[-a,a]`.  For `a > 0`
this is Lebesgue measure on `[-a,a]` divided by `2a` (TeX 2537, “uniform
`η` on the box”).  The cases `a = 0` and `a < 0` are total conventions
outside the paper's hypothesis `a ≥ N^{-1/100} > 0`. -/
noncomputable def uniformIntervalMeasure (a : ℝ) : Measure ℝ :=
  if 0 < a then
    (ENNReal.ofReal (2 * a))⁻¹ • volume.restrict (Set.Icc (-a) a)
  else if a = 0 then Measure.dirac 0
  else 0

/-- Uniform probability measure on the box `[-a,a]^ℓ`, viewed on the
Euclidean parameter space.  It is the `ℓ`-fold product of
`uniformIntervalMeasure a`, pushed through `WithLp.toLp 2`. -/
noncomputable def uniformParameterMeasure (a : ℝ) (ell : ℕ) :
    Measure (ParameterSpace ell) :=
  (Measure.pi (fun _ : Fin ell => uniformIntervalMeasure a)).map (WithLp.toLp 2)

/-- The affinity `𝒜(μ,ν) = ∫ √((dμ/dλ)(dν/dλ)) dλ`, with common dominating
measure `λ = μ + ν` (TeX 2522).  This is total for all measures; under finite
measures `rnDeriv` is finite `λ`-a.e., and for probabilities it lies in
`[0,1]`. -/
noncomputable def measureAffinity {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.sqrt
    ((μ.rnDeriv (μ + ν) x).toReal * (ν.rnDeriv (μ + ν) x).toReal)) ∂(μ + ν)

/-- Quadratic form `vᵀ A v` on `ℝ^ℓ`. -/
noncomputable def matrixQuad {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ)
    (v : EuclideanSpace ℝ (Fin ell)) : ℝ :=
  ∑ i : Fin ell, v i * ∑ j : Fin ell, A i j * v j

/-- Loewner order `A ≤ B` on real `ℓ × ℓ` matrices, expressed by quadratic
forms. -/
def matrixLoewnerLE {ell : ℕ} (A B : Matrix (Fin ell) (Fin ell) ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin ell), matrixQuad A v ≤ matrixQuad B v

/-- Squared Hilbert–Schmidt (Frobenius) norm of a real matrix. -/
noncomputable def matrixHSSq {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ) : ℝ :=
  ∑ i : Fin ell, ∑ j : Fin ell, (A i j) ^ 2

/-- Positive part `A₊` of a real matrix, via continuous functional calculus
(TeX 2579–2581). -/
noncomputable def matrixPositivePart {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ) :
    Matrix (Fin ell) (Fin ell) ℝ :=
  A⁺

/-- The uniform spectral sandwich `c I ≤ H ≤ C I` on `ℝ^ℓ`, expressed via
`matrixLoewnerLE`. -/
def matrixSpectralBounds {ell : ℕ} (c C : ℝ)
    (H : Matrix (Fin ell) (Fin ell) ℝ) : Prop :=
  matrixLoewnerLE (c • 1) H ∧ matrixLoewnerLE H (C • 1)

/-- The `iterated` partial derivative `∂_{i₁}…∂_{i_j} log g` at parameter
`η` and phase point `z`, evaluated within the doubled box. -/
noncomputable def paramPartialDeriv {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ) (j : ℕ)
    (η : ParameterSpace ell) (z : Phase) (indices : Fin j → Fin ell) : ℝ :=
  iteratedFDerivWithin ℝ j (fun ξ : ParameterSpace ell => Real.log (g ξ z))
    (doubledParameterBox a ell) η
    (fun k : Fin j => EuclideanSpace.single (indices k) (1 : ℝ))

/-- Equation `eq:param-der` for one density family `g = g^η` (TeX 2532–2536):
the logarithm of `g` is `C³` in `η` on the doubled box, and all coordinate
partial derivatives of orders `j = 1,2,3` are bounded by
`C_* m^{9j}` uniformly in `η ∈ [-2a,2a]^ℓ` and `z`. -/
noncomputable def paramLogDerivativeBound {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ) (m : ℕ) (Cstar : ℝ) : Prop :=
  (∀ z : Phase,
      ContDiffOn ℝ 3 (fun η : ParameterSpace ell => Real.log (g η z))
        (doubledParameterBox a ell)) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ indices : Fin j → Fin ell,
      ∀ η ∈ doubledParameterBox a ell, ∀ z : Phase,
        |paramPartialDeriv g a j η z indices| ≤ Cstar * (m : ℝ) ^ (9 * j)

/-- The parameter score `∇_η log g^η(z)` (as a vector in `ℝ^ℓ`), evaluated
within the doubled box. -/
noncomputable def fisherScore {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ)
    (η : ParameterSpace ell) (z : Phase) : Fin ell → ℝ :=
  fun i : Fin ell =>
    fderivWithin ℝ (fun ξ : ParameterSpace ell => Real.log (g ξ z))
      (doubledParameterBox a ell) η (EuclideanSpace.single i (1 : ℝ))

/-- The Fisher information matrix
`H(g) = ∫ (∇_η log g)(∇_η log g)ᵀ g dz` of TeX 2519–2521. -/
noncomputable def fisherMatrix {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ)
    (η : ParameterSpace ell) : Matrix (Fin ell) (Fin ell) ℝ :=
  fun i j : Fin ell =>
    ∫ z : Phase, fisherScore g a η z i * fisherScore g a η z j * g η z

/-- A pair of parameter-dependent density families `f₀` and `q_t`; the
`q_t` family is allowed to depend on `N` because Section 7 uses both
`q_t = f_t` and `q_t = (1-N⁻¹)f_t + N⁻¹W` (TeX 2485–2488). -/
structure ParameterizedLaw (ell : ℕ) where
  /-- Initial parameter family `f₀^η`. -/
  f0 : ParameterSpace ell → Phase → ℝ
  /-- Time-`t` reference family `q_t^{N,η}`. -/
  qt : ℕ → ℝ → ParameterSpace ell → Phase → ℝ

/-- `H₀(η) = H(f₀^η)`; the dependence on `η` is explicit. -/
noncomputable def fisherInitial {ell : ℕ} (D : ParameterizedLaw ell) (a : ℝ)
    (η : ParameterSpace ell) : Matrix (Fin ell) (Fin ell) ℝ :=
  fisherMatrix D.f0 a η

/-- `H_t(η) = H(q_t^η)`; the dependence on `η` and on `N` (for the second
choice of `q_t`) is explicit. -/
noncomputable def fisherTime {ell : ℕ} (D : ParameterizedLaw ell) (a : ℝ)
    (N : ℕ) (t : ℝ) (η : ParameterSpace ell) : Matrix (Fin ell) (Fin ell) ℝ :=
  fisherMatrix (D.qt N t) a η

/-- Integrability of all entries of the Fisher matrix of `g` on the doubled
box. -/
noncomputable def fisherEntryIntegrable {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ) : Prop :=
  ∀ η ∈ doubledParameterBox a ell, ∀ i j : Fin ell,
    Integrable (fun z : Phase =>
      fisherScore g a η z i * fisherScore g a η z j * g η z)

/-- A positive probability density on phase space (in the sense used at TeX
2518: a “one-particle density”): positivity makes `log g` genuine, and
integrability plus total mass one defines the probability law. -/
structure IsPositiveProbabilityDensity (g : Phase → ℝ) : Prop where
  positive : ∀ z : Phase, 0 < g z
  integrable : Integrable g
  integral_eq_one : ∫ z : Phase, g z = 1

/-- Uniform spectral bounds `cI ≤ H₀(η), H_t(η) ≤ CI` for every parameter
`η` in the doubled box (TeX 2530–2531). -/
noncomputable def FisherSpectralBounds {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N : ℕ) (t : ℝ) (c C : ℝ) : Prop :=
  ∀ η ∈ doubledParameterBox a ell,
    matrixSpectralBounds c C (fisherInitial D a η) ∧
    matrixSpectralBounds c C (fisherTime D a N t η)

/-- Positive-density, restricted joint parameter-phase measurability on the
doubled box and Fisher-integrability assumptions for `f₀` and `q_t`.
These are the measure-theoretic well-definedness conditions behind `H(g)`
in TeX 2520 and behind averaging over the parameter `η` in TeX 2537. -/
noncomputable def PosteriorDensityAssumptions {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N : ℕ) (t : ℝ) : Prop :=
  (∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (D.f0 η)) ∧
  (∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (D.qt N t η)) ∧
  JointMeasurableOnDoubledBox D.f0 a ∧
  JointMeasurableOnDoubledBox (D.qt N t) a ∧
  fisherEntryIntegrable D.f0 a ∧
  fisherEntryIntegrable (D.qt N t) a

/-- Equation `eq:param-der` simultaneously for `g = f₀` and `g = q_t`. -/
noncomputable def PosteriorDerivativeBounds {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N : ℕ) (t : ℝ) (m : ℕ) (Cstar : ℝ) : Prop :=
  paramLogDerivativeBound D.f0 a m Cstar ∧
  paramLogDerivativeBound (D.qt N t) a m Cstar

/-- `p := k/N` of TeX 2537.  At `N = 0` Lean's total division gives `0`;
the scale assumptions of `lem:posterior` force `N ≥ 2`, so the source
fraction is genuine. -/
noncomputable def posteriorP (N k : ℕ) : ℝ :=
  (k : ℝ) / (N : ℝ)

/-- The first-`k` marginal `F_t^{(k)}(η)` of `F_t = (S_t)_# G₀` (TeX 2485)
with `G₀ = f₀^{⊗N}`.  It uses `marginalLaw` from
`RieszChaos.Setting.Measures`. -/
noncomputable def posteriorF {ell : ℕ} {N k : ℕ} (hk : k ≤ N)
    (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell)
    (t : ℝ) (η : ParameterSpace ell) : Measure (Config k) :=
  marginalLaw S (D.f0 η) t k hk

/-- The product law `Q_t^{(k)}(η) = (q_t^η)^{⊗k}` (TeX 2485–2488), for
either choice of `q_t`. -/
noncomputable def posteriorQ {ell : ℕ} (D : ParameterizedLaw ell) (N k : ℕ)
    (t : ℝ) (η : ParameterSpace ell) : Measure (Config k) :=
  productMeasure (oneParticleMeasure (D.qt N t η)) k

/-- Affinity `𝒜(F_t^{(k)}(η), Q_t^{(k)}(η))` at parameter `η`. -/
noncomputable def posteriorPointwiseAffinity {ell : ℕ} {N k : ℕ} (hk : k ≤ N)
    (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell)
    (t : ℝ) (η : ParameterSpace ell) : ℝ≥0∞ :=
  measureAffinity (posteriorF hk S D t η) (posteriorQ D N k t η)

/-- Uniform average `E_η 𝒜(F_t^{(k)}(η), Q_t^{(k)}(η))` over
`η ∈ [-a,a]^ℓ` (TeX 2537–2540). -/
noncomputable def posteriorAveragedAffinity {ell : ℕ} {N k : ℕ} (hk : k ≤ N)
    (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell)
    (a t : ℝ) : ℝ≥0∞ :=
  ∫⁻ η : ParameterSpace ell,
    posteriorPointwiseAffinity hk S D t η ∂(uniformParameterMeasure a ell)

/-- Matrix `pH_t(η) - H₀(η)` appearing in `eq:post`. -/
noncomputable def posteriorMatrixDifference {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N k : ℕ) (t : ℝ) (η : ParameterSpace ell) :
    Matrix (Fin ell) (Fin ell) ℝ :=
  posteriorP N k • fisherTime D a N t η - fisherInitial D a η

/-- Squared Hilbert–Schmidt norm of the positive part
`‖(pH_t(η)-H₀(η))₊‖_HS²`. -/
noncomputable def posteriorPositivePartHSSq {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N k : ℕ) (t : ℝ) (η : ParameterSpace ell) : ℝ :=
  matrixHSSq (matrixPositivePart (posteriorMatrixDifference D a N k t η))

/-- Full squared Hilbert–Schmidt norm `‖H_t(η)-H₀(η)‖_HS²`, used in the
`k=N` assertion (TeX 2544). -/
noncomputable def posteriorFullHSSq {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N : ℕ) (t : ℝ) (η : ParameterSpace ell) : ℝ :=
  matrixHSSq (fisherTime D a N t η - fisherInitial D a η)

/-- Infimum of a real function over the doubled box. -/
noncomputable def infOverDoubledBox (ell : ℕ) (a : ℝ)
    (f : ParameterSpace ell → ℝ) : ℝ :=
  sInf (f '' doubledParameterBox a ell)

/-- The infimum `inf_η ‖(pH_t(η)-H₀(η))₊‖_HS²` on the doubled box. -/
noncomputable def posteriorInfExponent {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  infOverDoubledBox ell a (fun η => posteriorPositivePartHSSq D a N k t η)

/-- The full infimum `inf_η ‖H_t(η)-H₀(η)‖_HS²` for `k=N`. -/
noncomputable def posteriorFullInfExponent {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  infOverDoubledBox ell a (fun η => posteriorFullHSSq D a N t η)

end RieszChaos
end
end

-- module RieszChaos.ProofsB.AdjointRepDefs
section
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace
namespace RieszChaos
/-- A jointly continuous bounded representative of `U_t^* φ_t` for every
`t ∈ [0,T]`. -/
structure AdjointRepresentative {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) (φ : ProcessTest f T) where
  ψ : ℝ → Phase → ℝ
  continuousOn : ContinuousOn (Function.uncurry ψ)
    ((processTimeInterval T) ×ˢ (Set.univ : Set Phase))
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ processTimeInterval T, ∀ z : Phase,
    |ψ t z| ≤ C
  ae_eq : ∀ t ∈ processTimeInterval T,
    ψ t =ᵐ[vlasovMeasure f 0] adjointTestClass D φ t

end RieszChaos
end
end

-- module RieszChaos.Estimates.SchattenDefs
section
section
open MeasureTheory
open scoped InnerProduct InnerProductSpace
namespace RieszChaos
/-- The first remainder `U_t^*U_t-I+J_t` of `lem:schatten`. -/
noncomputable def schattenAdjointRemainder {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData α T f) (t : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
  A_t D.Ufam t + J_t D.Tfam t

/-- The second remainder `U_tU_t^*-I+J_t` of `lem:schatten`. -/
noncomputable def schattenCovarianceRemainder {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData α T f) (t : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
  Sigma_t D.Ufam t - 1 + J_t D.Tfam t

end RieszChaos
end
end

-- module RieszChaos.Variants.ZeroDensityDefs
section
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace
namespace RieszChaos
/-- A nonnegative classical Vlasov solution, uniformly Schwartz on
`[0,T+1]`, with initial mass one and the flatness estimate `eq:flat`:
every positive-order initial phase derivative is bounded by a constant times
`f_in^{1-λ}`, for every `0 < λ < 1`. -/
structure FlatProfile (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hT : 0 < T
  nonnegative : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ f t z
  classical : IsClassicalVlasovOnInterval α T f
  schwartz : UniformSchwartz T f
  initial_mass_one : (∫ z : Phase, f 0 z ∂(volume : Measure Phase)) = 1
  flat : ∀ n : ℕ, 0 < n → ∀ ell : ℝ, ell ∈ Set.Ioo 0 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (f 0) z‖ ≤ C * f 0 z ^ (1 - ell)

/-- The initial product law of a flat profile is a probability measure. -/
theorem isProbabilityMeasure_initialProductLaw_of_flat {α T : ℝ}
    {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (f 0) N) := sorry

end RieszChaos
end
end

-- module RieszChaos.Estimates.Micro
section
section
open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal
namespace RieszChaos
/-- The subcritical part of `lem:micro`, `eq:micro` (TeX 396–403).
After choosing the smooth symmetric corrections, the limit is first
`limsup_N`, then `R ↓ 0`, in that order. -/
theorem lemma_micro_subcritical {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) :
    ∃ P : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (S N) (P N R)) ∧
      (∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N R)
          (fun r z z' => bKernel (linearisedKernel α f) r z z' -
            bKernel (regularisedLinearisedKernel α χ R f) r z z') s) ∧
      Tendsto (fun R : ℝ => limsup
        (fun N : ℕ => microSubcriticalSupremum α T f χ S P N R) atTop)
        (𝓝[>] 0) (𝓝 0) := sorry

/-- The Coulomb part of `lem:micro`, `eq:microC` for the score kernel
`b_s = T_s + T_s^*` (TeX 403–406).  The bound is uniform in `N` and time,
and its right-hand side allows every fixed polynomial loss `N^ε`. -/
theorem lemma_micro_coulomb {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile 2 T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow 2 (S N)) :
    ∃ P : (N : ℕ) → ConfigObservable N,
      (∀ N, Measurable (Function.uncurry (P N))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        ∀ Z : Config N, |P N s Z| ≤ C) ∧
      (∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N) (bKernel (linearisedKernel 2 f)) s) ∧
      ∀ ε : ℝ, 0 < ε → LessSimENNReal
        (fun N : ℕ => microCoulombSupremum T f S P (bKernel (linearisedKernel 2 f)) N)
        (fun N : ℕ => (N : ℝ) ^ ε) := sorry

/-- The general-symbol part of `lem:micro` (TeX 405–417, 1997–2016).
The log-density derivatives may grow polynomially. The last conjunct is the
sharp short-horizon assertion: if `f,f'` and `a,a'` agree on
`[0,s+N^{-2ω}]`, then the corrections and their transport residuals agree
for each `r ∈ [0,s]`, the latter on collision-free configurations. -/
theorem lemma_micro_symbol {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile 2 T f) (hpoly : UniformPolynomialLogDerivativeBounds T f)
    (a : ℝ → Phase → Pos) (ha : UniformPolynomialSymbolBounds T a)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow 2 (S N)) :
    ∃ P : (N : ℕ) → SymbolCorrectionFamily N,
      (∀ N, Measurable (Function.uncurry (P N f a))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N f a)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        ∀ Z : Config N, |P N f a s Z| ≤ C) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        Integrable (Function.uncurry (symbolKernel 2 a s))
          ((vlasovMeasure f s).prod (vlasovMeasure f s)) ∧
        IsSeparatelyCentred (vlasovMeasure f s)
          (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s))) ∧
      (∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N f a)
          (fun r => separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) s) ∧
      (∀ ε : ℝ, 0 < ε → LessSimENNReal
        (fun N : ℕ => microCoulombSupremum T f S (fun N => P N f a)
          (fun r => separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) N)
        (fun N : ℕ => (N : ℝ) ^ ε)) ∧
      (∀ (N : ℕ) (f' : ℝ → Phase → ℝ) (a' : ℝ → Phase → Pos) s,
        s ∈ Set.Icc (0 : ℝ) T →
        (∀ t ∈ Set.Icc (0 : ℝ) (s + (N : ℝ) ^ (-2 * coulombOmega)), f t = f' t) →
        (∀ t ∈ Set.Icc (0 : ℝ) (s + (N : ℝ) ^ (-2 * coulombOmega)), a t = a' t) →
        ∀ r ∈ Set.Icc (0 : ℝ) s,
          P N f a r = P N f' a' r ∧
          ∀ Z : Config N, IsCollisionFree Z →
            particleTransportDerivative T (S N) (P N f a) r Z +
              pairKernelAverage
                (separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) Z =
            particleTransportDerivative T (S N) (P N f' a') r Z +
              pairKernelAverage
                (separatelyCentredKernel (vlasovMeasure f' r) (symbolKernel 2 a' r)) Z) := sorry

end RieszChaos
end
end

-- module RieszChaos.Estimates.Mid
section
section
open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace
namespace RieszChaos
/-- Lemma 8 (`lem:mid`) of `Coulomb-subcritical-rev1.tex`, TeX 1001–1028,
in the compact-shell formulation needed for the `O(log N)` shells.

The scales depend on `z ∈ K`, with `K` compact. All scale relations and all
conclusions use one constant and one eventual threshold independent of `z`;
in particular, the residual margin `σ` is independent of `z`. The fixed-power
statement is the singleton special case. -/
theorem lemma_mid {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hf : StrongProfile α T f)
    (K : Set ℝ) (sc : ℝ → MidScales) (scData : ShellMidScaleData K sc)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) :
    ∃ P : ℝ → (N : ℕ) → ConfigObservable N,
      (∀ z ∈ K, ∀ N s (τ : Equiv.Perm (Fin N)) Z,
        P z N s (Z ∘ τ) = P z N s Z) ∧
      (∀ z ∈ K, ∀ N, Measurable (Function.uncurry (P z N))) ∧
      (∀ z ∈ K, ∀ N, TransportDifferentiable T (S N) (P z N)) ∧
      (∀ z ∈ K, ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P z N)
          (shellSymmetrisedKernel α χ ((sc z).r N) f) s) ∧
      (∃ B : ℝ → ℕ → ℝ,
        (∀ z ∈ K, ∀ N s, s ∈ Set.Icc (0 : ℝ) T → ∀ Z : Config N,
          |P z N s Z| ≤ B z N) ∧
        ∃ η : ℝ, 0 < η ∧ UniformLittlePowerWith K η B (fun _ _ => 1)) ∧
      UniformShellTimeStarBound K T
        (fun z N s => configL1Norm f s (P z N s))
        (fun z N => Real.sqrt ((sc z).h N) * (sc z).r N ^ (sc z).d +
          (sc z).L N * (sc z).H N) ∧
      ∃ σ : ℝ, 0 < σ ∧ UniformShellTimeStarBound K T
        (fun z N s => midResidualL1 T f (S N) (P z N)
          (shellSymmetrisedKernel α χ ((sc z).r N) f) s)
        (fun z N => (sc z).h N ^ (-(1 : ℝ) / 2) * (sc z).r N ^ (sc z).d +
          (N : ℝ) ^ (-σ) * (sc z).H N) := sorry

end RieszChaos
end
end

-- module RieszChaos.Estimates.Schatten
section
section
open MeasureTheory
open scoped InnerProduct InnerProductSpace
namespace RieszChaos
/-- Lemma 6 (`lem:schatten`) of `Coulomb-subcritical-rev1.tex`, TeX 475–482.

Under `eq:base` and `1 < α ≤ 2`, there are a uniform `S₄` proof and bound for
the pulled-back generator `T_s`, and Hilbert–Schmidt proofs for
`U_t^*U_t-I+J_t` and `U_tU_t^*-I+J_t`, whose summed Hilbert–Schmidt norms are
at most `C t²`.  The theorem is quantified over every propagator-only data
structure; `IsLinearisedPropagator.unique` shows that its fields determine
`U`. -/
theorem lemma_schatten {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hbase : BaseProfile α T f)
    (D : LinearisedPropagatorData α T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ (hT : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s))
      (hR : ∀ t ∈ Set.Icc (0 : ℝ) T,
        IsHilbertSchmidt (schattenAdjointRemainder D t) ∧
        IsHilbertSchmidt (schattenCovarianceRemainder D t))
      (hJ : ∀ t ∈ Set.Icc (0 : ℝ) T,
        IntervalIntegrable (fun s : ℝ => b_s D.Tfam s) volume 0 t)
      (C : ℝ), 0 ≤ C ∧
        (∀ s hs, schatten4Norm (D.Tfam s) (hT s hs) ≤ C) ∧
        (∀ t ht, hsNorm (schattenAdjointRemainder D t) (hR t ht).1 +
          hsNorm (schattenCovarianceRemainder D t) (hR t ht).2 ≤ C * t ^ 2) := sorry

end RieszChaos
end
end

-- module RieszChaos.Estimates.Sign
section
section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators
namespace RieszChaos
/-- Lemma 9 (`lem:sign`) of `Coulomb-subcritical-rev1.tex`, TeX 1707–1724,
formulated with the explicit recursive prediction of Section 4 and at fixed
particle number `N`.

The update threshold `n₀ ≥ 3` and the analytic threshold `N₁` in `N` are
independent. Integrability is required only after `N₁`. The constant `C` is
chosen after the multiplier-bound functions but before the blocks, time and
offsets, so it depends only on those bounds and not on any particular block
family or its time-dependent multipliers. -/
theorem lemma_sign {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (r : ℕ) (hr : r ≤ 64) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n →
      ∀ (flow : IndependentVlasovFlow α T f)
        (KΘ : ℝ → ℝ) (NΘ : ℝ → ℕ) (η : ℝ), 0 < η →
        ∃ (C : ℝ) (N₁ : ℕ), 0 ≤ C ∧
        ∀ N ≥ N₁, ∀ blocks : Fin r → SignBlock N,
          SignBlocksDisjoint blocks →
          (∀ e, (blocks e).valid) →
          (∀ e, ∀ η' > 0, NΘ η' ≤ N → ∀ zi zk : Phase,
            |SignBlock.multiplier (blocks e) zi zk| ≤
              KΘ η' * (N : ℝ) ^ η' *
                (if (blocks e).isTriple then switchS row N zi zk else 1)) →
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u : Fin r → ℝ,
          (∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) →
            Integrable (signProduct row χ flow n blocks s u) (productLaw f s N) ∧
            |∫ Z : Config N, signProduct row χ flow n blocks s u Z
              ∂(productLaw f s N)| ≤
              C * (N : ℝ) ^ η * signM row N ^ signTripleCount blocks *
                (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r := sorry

end RieszChaos
end
end

-- module RieszChaos.Information.FixedDefs
section
set_option linter.style.haveILetI false
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace RieszChaos
/-- The closed horizon `[0,T]` used in `theo:fixed` (TeX 2492–2509). -/
def fixedTimeInterval (T : ℝ) : Set ℝ := Set.Icc 0 T

/-- The observation window `[T/2,T]` in `eq:fixed` and `eq:fixed-inf`. -/
noncomputable def fixedMidTimeInterval (T : ℝ) : Set ℝ := Set.Icc (T / 2) T

/-- The reference comparison density
`W(z) = 6 π^{-3} ⟨z⟩^{-8}` of TeX 2486–2487 (`⟨z⟩ = (1+|z|²)^{1/2}`). -/
noncomputable def fixedW (z : Phase) : ℝ :=
  6 / Real.pi ^ 3 / (japaneseBracket z) ^ 8

/-- The two reference choices in TeX 2485–2487: `q_t = f_t` or
`q_t = (1-N^{-1}) f_t + N^{-1} W`. -/
inductive FixedQChoice where
  | pure
  | mixture
  deriving DecidableEq, Fintype

/-- One-particle reference density for either choice.  Total for all
`N : ℕ` and all `t, z`; at `N = 0` Lean's inverse makes `mixture` equal
`pure`, and at `N = 1` it equals `W`. -/
noncomputable def fixedQ (choice : FixedQChoice) (f : ℝ → Phase → ℝ) (N : ℕ)
    (t : ℝ) (z : Phase) : ℝ :=
  match choice with
  | .pure => f t z
  | .mixture => (1 - (N : ℝ)⁻¹) * f t z + (N : ℝ)⁻¹ * fixedW z

/-- The one-particle reference measure `q_t dz`. -/
noncomputable def fixedReferenceMeasure (choice : FixedQChoice) (f : ℝ → Phase → ℝ)
    (N : ℕ) (t : ℝ) : Measure Phase :=
  oneParticleMeasure (fixedQ choice f N t)

/-- The product reference law `Q_t = q_t^{⊗N}` (TeX 2485–2487). -/
noncomputable def fixedReferenceLaw (choice : FixedQChoice) (f : ℝ → Phase → ℝ)
    (N : ℕ) (t : ℝ) : Measure (Config N) :=
  productMeasure (fixedReferenceMeasure choice f N t) N

/-- The first-`k` reference product law `Q_t^{(k)} = q_t^{⊗k}`, where
`q_t` uses the system size `N` in the mixture coefficient
`1 - N^{-1}` (TeX 2485–2489). -/
noncomputable def fixedReferenceMarginalLaw (choice : FixedQChoice)
    (f : ℝ → Phase → ℝ) (N k : ℕ) (t : ℝ) : Measure (Config k) :=
  productMeasure (fixedReferenceMeasure choice f N t) k

/-- `L_N = log N / log(2 + log N)` of TeX 2501 (`eq:fixed-inf`).  It is total
for every `N : ℕ`; at `N = 0` and `N = 1`, Mathlib's `Real.log` gives
`L_N = 0`, while the denominator is always strictly positive. -/
noncomputable def fixedLN (N : ℕ) : ℝ :=
  Real.log (N : ℝ) / Real.log (2 + Real.log (N : ℝ))

/-- The logarithm of the Radon–Nikodym density `dμ/dν`, as a total real-valued
function: `log ((μ.rnDeriv ν x).toReal)`.  It is measurable for every pair of
measures (`Measure.measurable_rnDeriv`); outside the absolutely continuous
case it carries the total convention of `Measure.rnDeriv`. -/
noncomputable def rnLogLikelihood {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : α → ℝ :=
  fun x => Real.log ((μ.rnDeriv ν x).toReal)

/-- `Λ_t^{(k)} = log(F_t^{(k)} / Q_t^{(k)})` of TeX 2488–2489 for the fixed
reference laws, where `F_t^{(k)}` is the first-`k` marginal of the particle law
and `Q_t^{(k)}` is the `k`-fold product of `q_t`. -/
noncomputable def fixedMarginalLogLikelihood {N : ℕ} (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) {k : ℕ} (hk : k ≤ N)
    (t : ℝ) : Config k → ℝ :=
  rnLogLikelihood (marginalLaw S (f 0) t k hk)
    (fixedReferenceMarginalLaw choice f N k t)

/-- The full log-likelihood `Λ_t := Λ_t^{(N)} = log(F_t/Q_t)` of TeX
2488–2489. -/
noncomputable def fixedLogLikelihood (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ) : Config N → ℝ :=
  rnLogLikelihood (particleLaw S (f 0) t) (fixedReferenceLaw choice f N t)

/-- The probability `F_t {Λ_t ≤ x}` where `F_t` is the particle law (TeX
2496, 2503). -/
noncomputable def fixedEventProbability (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ :=
  (particleLaw S (f 0) t).real
    {Z : Config N | fixedLogLikelihood N choice S f t Z ≤ x}

/-- The supremum `sup_{T/2 ≤ t ≤ T} F_t {Λ_t ≤ x}`.  For `T ≤ 0` the range is
empty when `T < 0` (`sSup ∅ = 0`) and `[0,0]` at `T = 0`; the theorem
statements require `T > 0`. -/
noncomputable def fixedEventSupProbability (T : ℝ) (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (x : ℝ) : ℝ :=
  sSup (Set.range (fun t : fixedMidTimeInterval T =>
    fixedEventProbability N choice S f t.1 x))

/-- Classical Vlasov solution on the closed window `[0,T]` (compare
`IsClassicalVlasovOnInterval` of `Setting/Profile`, whose interval is
`[0,T+1]`).  This is the form used in TeX 2274–2276 and 2492–2509. -/
structure IsFixedClassicalVlasovOn (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2)
    ((fixedTimeInterval T) ×ˢ (Set.univ : Set Phase))
  integrable : ∀ t ∈ fixedTimeInterval T, Integrable (f t)
  spatialDensity_integrable : ∀ t ∈ fixedTimeInterval T, ∀ x : Pos,
    Integrable (fun v : Pos => f t (x, v))
  field_integrable : ∀ t ∈ fixedTimeInterval T, ∀ x : Pos,
    Integrable (fun y : Pos => spatialDensity f t y • rieszKernel α (x - y))
  equation : ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
    fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
      ((fixedTimeInterval T) ×ˢ (Set.univ : Set Phase)) (t, z)
      (1, (velocity z, rieszField α f t (position z))) = 0

/-- Uniform boundedness and Lipschitz continuity on `[0,T]` in the phase
variable, with respect to the paper's Euclidean phase distance. -/
structure FixedBoundedLipschitzOn (T : ℝ) (g : ℝ → Phase → Pos) : Prop where
  bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ fixedTimeInterval T, ∀ z : Phase, ‖g t z‖ ≤ C
  lipschitz : ∃ L : ℝ, 0 ≤ L ∧
    ∀ t ∈ fixedTimeInterval T, ∀ z z' : Phase,
      ‖g t z - g t z'‖ ≤ L * phaseDist z z'

/-- Raw bundled datum: `(f₀, (f_t), (S_N))`, where `f₀` is the initial
one-particle density, `f_t` its Vlasov profile, and `S_N` the `N`-particle
Newton flows defining `F_t = (S_t)_# G_0`. -/
abbrev FixedDatumRaw : Type :=
  (Phase → ℝ) × (ℝ → Phase → ℝ) × ((N : ℕ) → ℝ → Config N → Config N)

/-- Initial probability density of a bundled datum. -/
def fixedDatumInitial (x : FixedDatumRaw) : Phase → ℝ := x.1

/-- Vlasov profile of a bundled datum. -/
def fixedDatumProfile (x : FixedDatumRaw) : ℝ → Phase → ℝ := x.2.1

/-- Family of `N`-particle flows of a bundled datum. -/
def fixedDatumFlows (x : FixedDatumRaw) :
    (N : ℕ) → ℝ → Config N → Config N := x.2.2

/-- Core properties of a datum for `theo:fixed`: positivity, classical Vlasov
solution on `[0,T]`, unit mass at every time, bounded Lipschitz field and
score, and Riesz Newton flows for every `N` (TeX 2274–2276, 2485–2497). -/
structure FixedDatumCore (T : ℝ) (x : FixedDatumRaw) : Prop where
  hT : 0 < T
  initial_eq : fixedDatumProfile x 0 = fixedDatumInitial x
  positive : ∀ t ∈ fixedTimeInterval T, ∀ z : Phase, 0 < fixedDatumProfile x t z
  classical : IsFixedClassicalVlasovOn 2 T (fixedDatumProfile x)
  mass_one : ∀ t ∈ fixedTimeInterval T,
    (∫ z : Phase, fixedDatumProfile x t z ∂(volume : Measure Phase)) = 1
  field_boundedLipschitz : FixedBoundedLipschitzOn T
    (fun t z => rieszField 2 (fixedDatumProfile x) t (position z))
  score_boundedLipschitz : FixedBoundedLipschitzOn T (velocityScore (fixedDatumProfile x))
  flows : ∀ N : ℕ, IsRieszParticleFlow 2 (fixedDatumFlows x N)

/-- Finite-regularity datum of `theo:fixed`: `f₀` and all `f_t` are `C^M`
in the phase variable, every phase derivative through order `M` has rapid
decay uniformly on `[0,T]`, and the core properties hold. -/
structure IsFiniteFixedDatum (M : ℕ) (T : ℝ) (x : FixedDatumRaw) : Prop
    extends FixedDatumCore T x where
  contDiff_initial : ContDiff ℝ (M : ℕ∞) (fixedDatumInitial x)
  contDiff_time : ∀ t ∈ fixedTimeInterval T,
    ContDiff ℝ (M : ℕ∞) (fixedDatumProfile x t)
  rapid_decay : ∀ j : ℕ, j ≤ M → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k *
        ‖iteratedFDeriv ℝ j (fixedDatumProfile x t) z‖ ≤ C

/-- Smooth datum of `theo:fixed`: `C^∞` with rapid decay at all orders. -/
structure IsSmoothFixedDatum (T : ℝ) (x : FixedDatumRaw) : Prop
    extends FixedDatumCore T x where
  contDiff_initial : ContDiff ℝ (⊤ : ℕ∞) (fixedDatumInitial x)
  contDiff_time : ∀ t ∈ fixedTimeInterval T,
    ContDiff ℝ (⊤ : ℕ∞) (fixedDatumProfile x t)
  rapid_decay : ∀ j k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k *
        ‖iteratedFDeriv ℝ j (fixedDatumProfile x t) z‖ ≤ C

/-- A probability space of random smooth data for `eq:fixed-inf`
(TeX 2499–2508): a probability measure `μ` on a measurable space `Ω`,
random initial densities `initial ω`, Vlasov profiles `profile ω` and
Newton flow families `flows ω`, such that `μ`-almost every `ω` satisfies
`IsSmoothFixedDatum T`.  No measurable-selection or regularity hypothesis
beyond the stated a.e. datum property is hidden: the expectation below is
formed with the nonnegative Lebesgue integral, which is total and bounded
because every event probability lies in `[0,1]` a.e. -/
structure FixedDataLaw (T : ℝ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  initial : Ω → Phase → ℝ
  profile : Ω → ℝ → Phase → ℝ
  flows : Ω → (N : ℕ) → ℝ → Config N → Config N
  datum_ae : ∀ᵐ ω ∂μ,
    IsSmoothFixedDatum T ((initial ω, profile ω, flows ω) : FixedDatumRaw)
  /-- Measurability of the random initial density as a map into the product
  measurable space `(Phase → ℝ)` (evaluation coordinates are measurable). -/
  measurable_initial : Measurable initial
  /-- Measurability of the random Vlasov profile into the product measurable
  space `(ℝ → Phase → ℝ)`. -/
  measurable_profile : Measurable profile
  /-- Measurability of the random Newton flow family into the dependent
  product measurable space. -/
  measurable_flows : Measurable flows
  /-- Measurability of every event-probability random variable
  `ω ↦ F_t{Λ_t ≤ x}(ω)`.  This is the interface (m9's F16) that makes
  `fixedAveragedEventProbability` an actual expectation rather than a lower
  integral of a possibly nonmeasurable function, and it makes all
  Borel–Cantelli bad-event sets measurable. -/
  event_measurable : ∀ (N : ℕ) (choice : FixedQChoice) (t x : ℝ),
    Measurable (fun ω =>
      fixedEventProbability N choice (flows ω N) (profile ω) t x)

/-- The averaged event probability `E_{f₀} F_t {Λ_t ≤ x}` (TeX 2503).
The integral is the `ℝ≥0∞` Lebesgue integral of `ENNReal.ofReal`; because
the integrand lies in `[0,1]` almost surely, this agrees with the ordinary
expectation and is automatically finite. -/
noncomputable def fixedAveragedEventProbability {T : ℝ} (L : FixedDataLaw T)
    (N : ℕ) (choice : FixedQChoice) (t x : ℝ) : ℝ :=
  (∫⁻ ω, ENNReal.ofReal
    (fixedEventProbability N choice (L.flows ω N) (L.profile ω) t x) ∂L.μ).toReal

/-- The averaged supremum in `eq:fixed-inf` (TeX 2502–2505). -/
noncomputable def fixedAveragedEventSupProbability {T : ℝ} (L : FixedDataLaw T)
    (N : ℕ) (choice : FixedQChoice) (x : ℝ) : ℝ :=
  sSup (Set.range (fun t : fixedMidTimeInterval T =>
    fixedAveragedEventProbability L N choice t.1 x))

/-- Generic Hellinger affinity `∫ sqrt((dμ/dλ)(dν/dλ)) dλ`, in `ℝ≥0∞`. -/
noncomputable def rnAffinity {α : Type*} [MeasurableSpace α]
    (base μ ν : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.sqrt
    (((μ.rnDeriv base x).toReal) * ((ν.rnDeriv base x).toReal))) ∂base

/-- Real-valued version of `rnAffinity` (total; finite in the probability
applications). -/
noncomputable def rnAffinityReal {α : Type*} [MeasurableSpace α]
    (base μ ν : Measure α) : ℝ :=
  (rnAffinity base μ ν).toReal

/-- The affinity `𝒜(F_t, Q_t) = ∫ sqrt{F_t Q_t}` of TeX 2521–2522 in the
`theo:fixed` setting. -/
noncomputable def fixedAffinity (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  rnAffinityReal (volume : Measure (Config N))
    (particleLaw S (f 0) t) (fixedReferenceLaw choice f N t)

end RieszChaos
end
end

-- module RieszChaos.Loss.TubesDefs
section
section
open MeasureTheory
open scoped InnerProduct InnerProductSpace BigOperators MatrixOrder Matrix ENNReal
set_option linter.style.haveILetI false
namespace RieszChaos
/-- The `C_b^j` norm of a phase-space test, as the supremum of the operator
norms of all iterated derivatives of order at most `j` (TeX 2325–2335).  The
definition is total; for a smooth compactly supported (or smooth bounded with
bounded derivatives) test it is finite and agrees with the usual
`C_b^j` norm. -/
noncomputable def tubeCbNorm (j : ℕ) (φ : Phase → ℝ) : ℝ≥0∞ :=
  ⨆ (k : Fin (j + 1)) (z : Phase),
    ENNReal.ofReal ‖iteratedFDeriv ℝ (k : ℕ) φ z‖

/-- A smooth bounded phase-space function. -/
structure IsSmoothBounded (φ : Phase → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) φ
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, |φ z| ≤ C

/-- A centred test with respect to the probability measure `μ`: smooth bounded
and with zero `μ`-mean (TeX 2325–2335, "centred tests"). -/
structure IsCentredTest (μ : Measure Phase) (φ : Phase → ℝ) : Prop where
  smoothBounded : IsSmoothBounded φ
  mean_zero : ∫ z : Phase, φ z ∂μ = 0

/-- A smooth bounded test is square integrable for every finite measure. -/
lemma IsSmoothBounded.memLp {μ : Measure Phase} [IsFiniteMeasure μ]
    {φ : Phase → ℝ} (hφ : IsSmoothBounded φ) : MemLp φ 2 μ := sorry

/-- The `L²(μ)` class of a smooth bounded test. -/
noncomputable def smoothBoundedLp (μ : Measure Phase) [IsFiniteMeasure μ]
    (φ : Phase → ℝ) (hφ : IsSmoothBounded φ) : Lp ℝ 2 μ :=
  (hφ.memLp (μ := μ)).toLp φ

/-- The `centredL2 μ` class of a centred test. -/
noncomputable def centredTestClass (μ : Measure Phase) [IsFiniteMeasure μ]
    (φ : Phase → ℝ) (hφ : IsCentredTest μ φ) : centredL2 μ :=
  ⟨smoothBoundedLp μ φ hφ.smoothBounded, by
    rw [mem_centredL2_iff]
    have hcoe : (smoothBoundedLp μ φ hφ.smoothBounded : Phase → ℝ) =ᵐ[μ] φ :=
      (hφ.smoothBounded.memLp (μ := μ)).coeFn_toLp
    rw [integral_congr_ae hcoe]
    exact hφ.mean_zero⟩

/-- The three operator choices in `lem:tubes`, TeX 2330–2333. -/
inductive TubeOperatorChoice where
  | negJ
  | covariance
  | adjoint
  deriving DecidableEq, Fintype

/-- The operator `D_t` for the three choices of `lem:tubes`: `-J_t`,
`U_t U_t^* - I`, and `U_t^* U_t - I` (TeX 2330–2333). -/
noncomputable def tubeOperator {μ : Measure Phase} [IsFiniteMeasure μ]
    (Tfam : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (Ufam : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (choice : TubeOperatorChoice) (t : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  match choice with
  | TubeOperatorChoice.negJ => - J_t Tfam t
  | TubeOperatorChoice.covariance => Sigma_t Ufam t - 1
  | TubeOperatorChoice.adjoint => A_t Ufam t

/-- The squared matrix-entry sum `∑_{a,b} |⟪φ_a, D φ_b⟫|²` of a bounded
operator on a real Hilbert space. -/
noncomputable def matrixSqSum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : ℕ} (D : E →L[ℝ] E) (φ : Fin l → E) : ℝ :=
  ∑ a : Fin l, ∑ b : Fin l, (⟪φ a, D (φ b)⟫_ℝ) ^ 2

/-- The squared matrix-entry sum `∑_{a,b} |⟪φ_a, D_t φ_b⟫|²` of
`lem:tubes` (TeX 2333–2334), measured in `L²(μ)` (for centred tests `μ` is
`f_0 dz`). -/
noncomputable def tubeMatrixSqSum {μ : Measure Phase} [IsFiniteMeasure μ]
    {l : ℕ} (D : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (φ : Fin l → centredL2 μ) : ℝ :=
  matrixSqSum D (fun a => (φ a : Lp ℝ 2 μ))

section SchattenAbsorption
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
end SchattenAbsorption
/-- The lower endpoint `m^{-1/2}` of the time interval in `lem:tubes`
(TeX 2331–2334).  The definition is total (`0` at `m = 0`). -/
noncomputable def tubeStartTime (m : ℕ) : ℝ :=
  ((m : ℝ)) ^ (-(1 / 2 : ℝ))

end RieszChaos
end
end

-- module RieszChaos.Information.ShortDenseDefs
section
set_option linter.style.haveILetI false
set_option autoImplicit false
set_option relaxedAutoImplicit false
section
open Filter MeasureTheory ProbabilityTheory Topology
open scoped Topology BigOperators ENNReal
namespace RieszChaos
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

/-- A function on phase space is `C_b^∞` when it is `C^∞` and every
iterated derivative is bounded on all of `ℝ^6`.  This is the space
`C_b^∞(ℝ^6)` of TeX 2788–2790, with `ℝ^6` represented by `Phase`. -/
def IsCbSmooth (u : Phase → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, ‖iteratedFDeriv ℝ n u z‖ ≤ C

lemma isCbSmooth_zero : IsCbSmooth (0 : Phase → ℝ) := sorry

lemma isCbSmooth_add {u v : Phase → ℝ} (hu : IsCbSmooth u) (hv : IsCbSmooth v) :
    IsCbSmooth (u + v) := sorry

lemma isCbSmooth_smul (a : ℝ) {u : Phase → ℝ} (hu : IsCbSmooth u) :
    IsCbSmooth (a • u) := sorry

/-- The subspace `C_b^∞(ℝ^6)` of `Phase → ℝ`, with inherited vector
space operations. -/
noncomputable def cbSmoothSubmodule : Submodule ℝ (Phase → ℝ) where
  carrier := {u | IsCbSmooth u}
  zero_mem' := isCbSmooth_zero
  add_mem' := fun hu hv => isCbSmooth_add hu hv
  smul_mem' := fun a _ hu => isCbSmooth_smul a hu

/-- The type `C_b^∞(ℝ^6)` of TeX 2788–2790. -/
abbrev CbSmoothProfile : Type := cbSmoothSubmodule

/-- The `n`-th derivative sup-seminorm `sup_z ‖D^n u(z)‖` on
`C_b^∞(ℝ^6)`.  Boundedness of the range is part of `IsCbSmooth`. -/
noncomputable def cbDerivSup (n : ℕ) (u : CbSmoothProfile) : ℝ :=
  sSup (Set.range fun z : Phase =>
    ‖iteratedFDeriv ℝ n (u : Phase → ℝ) z‖)

lemma cbDerivSup_add_le (n : ℕ) (u v : CbSmoothProfile) :
    cbDerivSup n (u + v) ≤ cbDerivSup n u + cbDerivSup n v := sorry

lemma cbDerivSup_smul (n : ℕ) (a : ℝ) (u : CbSmoothProfile) :
    cbDerivSup n (a • u) = ‖a‖ * cbDerivSup n u := sorry

/-- The `n`-th derivative seminorm on `C_b^∞(ℝ^6)`. -/
noncomputable def cbSmoothSeminorm (n : ℕ) : Seminorm ℝ CbSmoothProfile :=
  Seminorm.of (cbDerivSup n) (cbDerivSup_add_le n) (cbDerivSup_smul n)

/-- The countable seminorm family defining the topology of uniform
convergence of all derivatives, including order zero (TeX 2788–2790). -/
noncomputable def cbSmoothSeminormFamily : SeminormFamily ℝ CbSmoothProfile ℕ :=
  fun n => cbSmoothSeminorm n

/-- The topology on `C_b^∞(ℝ^6)`: uniform convergence of all derivatives,
including order zero. -/
noncomputable instance cbSmoothTopology : TopologicalSpace CbSmoothProfile :=
  cbSmoothSeminormFamily.moduleFilterBasis.topology

noncomputable instance cbSmoothMeasurableSpace : MeasurableSpace CbSmoothProfile :=
  borel CbSmoothProfile

/-- The `C_b^M` norm `∑_{n=0}^{M} sup_z ‖D^n u(z)‖` on `C_b^∞(ℝ^6)`.
For `M = 16` this is the norm used in `O_A = {‖u‖_{C_b^{16}} < A}`
of TeX 2790. -/
noncomputable def cbNormUpTo (M : ℕ) (u : CbSmoothProfile) : ℝ :=
  ∑ n ∈ Finset.range (M + 1), cbSmoothSeminorm n u

/-- The open `C_b^M`-ball `{‖u‖_{C_b^M} < A}`. -/
noncomputable def profileBall (M : ℕ) (A : ℝ) : Set CbSmoothProfile :=
  {u | cbNormUpTo M u < A}

/-- `O_A := {‖u‖_{C_b^{16}} < A}` of TeX 2790. -/
noncomputable def profileOA (A : ℝ) : Set CbSmoothProfile :=
  profileBall 16 A

/-- The normalising constant `Z_u = ∫ exp(-⟨z⟩ + u(z)) dz` of
TeX 2788–2790.  It is defined for every `u : CbSmoothProfile`; the
integral is the Bochner integral over `Phase = ℝ^6`. -/
noncomputable def expPartition (u : CbSmoothProfile) : ℝ :=
  ∫ z : Phase, Real.exp (-(japaneseBracket z) + (u : Phase → ℝ) z)

/-- The initial density `f₀^u(z) = Z_u⁻¹ exp(-⟨z⟩ + u(z))` of
TeX 2788–2790.  Division by zero is Lean's total convention; on the
`C_b^∞` profiles considered in `cor:dense` the partition function is
finite and positive (`expPartition_pos`, proved below). -/
noncomputable def normalizedExpDensity (u : CbSmoothProfile) : Phase → ℝ :=
  fun z => (expPartition u)⁻¹ * Real.exp (-(japaneseBracket z) + (u : Phase → ℝ) z)

/-- `R_N := log(N / max(1, N - k_N))` of TeX 2795–2796, with `N` and
`k_N` cast to `ℝ`.  Total at `N = 0, 1`; for large `N` under
`k_N/N → 1` and `k_N ≤ N` it is positive and equals
`log(N/(N-k_N))` whenever `N - k_N ≥ 1`. -/
noncomputable def denseRN (k : ℕ → ℕ) (N : ℕ) : ℝ :=
  Real.log ((N : ℝ) / max (1 : ℝ) ((N : ℝ) - (k N : ℝ)))

/-- `G` is dense in `S` when `G ⊆ S` and every point of `S` lies in
the closure of `G`.  For `S = O_A` this is the paper's “dense in
`O_A`”. -/
def IsDenseSubset {α : Type*} [TopologicalSpace α] (G S : Set α) : Prop :=
  G ⊆ S ∧ S ⊆ closure G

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

end RieszChaos
end
end

-- module RieszChaos.Information.VariantPowerDefs
section
set_option linter.style.haveILetI false
section
open Filter MeasureTheory ProbabilityTheory CoulombCutoff
open scoped Topology BigOperators ENNReal
namespace RieszChaos
/-- The cutoff class of TeX 2890–2893: `χ_*` is smooth on `[0,∞)`, takes
values in `[0,1]` on `[0,∞)`, vanishes on `[0,1]` and equals one on
`[2,∞)`.  No monotonicity is required (the paper does not state it). -/
structure VariantTailCutoff (χ : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) χ (Set.Ici 0)
  nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ χ r
  le_one : ∀ r : ℝ, 0 ≤ r → χ r ≤ 1
  eq_zero : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → χ r = 0
  eq_one : ∀ r : ℝ, 2 ≤ r → χ r = 1

/-- The variant kernel `K_N(x) = x |x|^{-1-α} χ_*(|x|/ρ)` of TeX
2890–2893.  The definition is total:

* for `ρ = 0` it is the original kernel `rieszKernel α` (the paper's
  convention "we allow `ρ_N = 0` for the original force", avoiding the
  junk value `|x| / 0 = 0` which would zero the force);
* for `ρ ≠ 0` it is `χ_*(|x| / ρ) • rieszKernel α x`;
* at `x = 0` it is `0`, since `rieszKernel α 0 = 0`.
-/
noncomputable def variantKernel (α ρ : ℝ) (χ : ℝ → ℝ) (x : Pos) : Pos :=
  if ρ = 0 then rieszKernel α x else χ (‖x‖ / ρ) • rieszKernel α x

/-- The Vlasov field `E_t^N = K_N * ρ_t` of TeX 2890–2897, with
`ρ_t = spatialDensity f t`. -/
noncomputable def variantRieszField (α ρ : ℝ) (χ : ℝ → ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, spatialDensity f t y • variantKernel α ρ χ (x - y)

/-- The `N`-particle acceleration with kernel `K_N` (the analogue of
`rieszAcceleration` in `Setting/ParticleFlow`). -/
noncomputable def variantRieszAcceleration {N : ℕ} (α ρ : ℝ) (χ : ℝ → ℝ)
    (Z : Config N) (i : Fin N) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
    variantKernel α ρ χ (configPosition Z i - configPosition Z j)

/-- The `N`-particle vector field `(ẋ, v̇) = (v, 𝔞)` with kernel `K_N`. -/
noncomputable def variantRieszParticleField {N : ℕ} (α ρ : ℝ) (χ : ℝ → ℝ)
    (Z : Config N) : Config N :=
  fun i => (configVelocity Z i, variantRieszAcceleration α ρ χ Z i)

/-- A global regular variant flow.  Positive cutoff radii are in this regime:
collisions are allowed, and every configuration has a global trajectory. -/
structure IsRegularVariantFlow {N : ℕ} (α ρ : ℝ) (χ : ℝ → ℝ)
    (S : ℝ → Config N → Config N) : Prop where
  zero : ∀ Z : Config N, S 0 Z = Z
  measurable : ∀ t : ℝ, Measurable (S t)
  deriv : ∀ (t : ℝ) (Z : Config N),
    HasDerivAt (fun s : ℝ => S s Z) (variantRieszParticleField α ρ χ (S t Z)) t
  flow_add : ∀ (s t : ℝ) (Z : Config N), S (s + t) Z = S s (S t Z)
  volume_preserving : ∀ t : ℝ,
    MeasurePreserving (S t) (volume : Measure (Config N)) (volume : Measure (Config N))

/-- The two flow regimes: the singular Riesz flow at `ρ = 0`, and a global
regular flow at positive cutoff radius. -/
def IsVariantRieszParticleFlow {N : ℕ} (α ρ : ℝ) (χ : ℝ → ℝ)
    (S : ℝ → Config N → Config N) : Prop :=
  if ρ = 0 then IsRieszParticleFlow α S else IsRegularVariantFlow α ρ χ S

/-- Classical Vlasov solution on `[0,T]` with the field `K_N * ρ_t`. -/
structure IsVariantClassicalVlasovOn (α ρ : ℝ) (χ : ℝ → ℝ) (T : ℝ)
    (f : ℝ → Phase → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2)
    ((fixedTimeInterval T) ×ˢ (Set.univ : Set Phase))
  integrable : ∀ t ∈ fixedTimeInterval T, Integrable (f t)
  spatialDensity_integrable : ∀ t ∈ fixedTimeInterval T, ∀ x : Pos,
    Integrable (fun v : Pos => f t (x, v))
  field_integrable : ∀ t ∈ fixedTimeInterval T, ∀ x : Pos,
    Integrable (fun y : Pos =>
      spatialDensity f t y • variantKernel α ρ χ (x - y))
  equation : ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
    fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
      ((fixedTimeInterval T) ×ˢ (Set.univ : Set Phase)) (t, z)
      (1, (velocity z, variantRieszField α ρ χ f t (position z))) = 0

/-- Raw bundled datum for `prop:variant`: the initial density `f₀` (a
single function independent of `N`), the `N`-indexed Vlasov profile
`f^N_t` (driven by `K_N`), and the `N`-particle Newton flows `S_N`
(also driven by `K_N`). -/
abbrev VariantDatumRaw : Type :=
  (Phase → ℝ) ×
    ((N : ℕ) → ℝ → Phase → ℝ) ×
    ((N : ℕ) → ℝ → Config N → Config N)

/-- Initial density of a variant datum; it is shared by all particle
numbers `N`. -/
def variantDatumInitial (x : VariantDatumRaw) : Phase → ℝ := x.1

/-- The Vlasov profile `f^N_t` of a variant datum at particle number `N`. -/
def variantDatumProfile (x : VariantDatumRaw) (N : ℕ) : ℝ → Phase → ℝ :=
  x.2.1 N

/-- The `N`-particle Newton flow family of a variant datum. -/
def variantDatumFlows (x : VariantDatumRaw) :
    (N : ℕ) → ℝ → Config N → Config N :=
  x.2.2

/-- Core properties of a datum for `prop:variant` on a horizon `T > 0`:
positivity, classical Vlasov solution with kernel `K_N`, unit mass,
bounded Lipschitz field and score, and `K_N`-Newton flows, all for
`N ≥ 2`.  The degenerate `N = 0, 1` interaction is treated separately by
the total definitions and the `N₀ ≥ 2` thresholds of the statements. -/
structure IsVariantDatumCore (T : ℝ) (α ρ : ℕ → ℝ) (χ : ℝ → ℝ)
    (x : VariantDatumRaw) : Prop where
  hT : 0 < T
  initial_eq : ∀ N : ℕ, 2 ≤ N →
    variantDatumProfile x N 0 = variantDatumInitial x
  positive : ∀ N : ℕ, 2 ≤ N →
    ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
      0 < variantDatumProfile x N t z
  classical : ∀ N : ℕ, 2 ≤ N →
    IsVariantClassicalVlasovOn (α N) (ρ N) χ T (variantDatumProfile x N)
  mass_one : ∀ N : ℕ, 2 ≤ N → ∀ t ∈ fixedTimeInterval T,
    (∫ z : Phase,
      variantDatumProfile x N t z ∂(volume : Measure Phase)) = 1
  field_boundedLipschitz : ∀ N : ℕ, 2 ≤ N → FixedBoundedLipschitzOn T
    (fun t z => variantRieszField (α N) (ρ N) χ (variantDatumProfile x N)
      t (position z))
  score_boundedLipschitz : ∀ N : ℕ, 2 ≤ N →
    FixedBoundedLipschitzOn T (velocityScore (variantDatumProfile x N))
  flows : ∀ N : ℕ, 2 ≤ N →
    IsVariantRieszParticleFlow (α N) (ρ N) χ (variantDatumFlows x N)

/-- Finite-regularity variant datum of `prop:variant`: initial density and
all `f^N_t` are `C^M` in the phase variable, every phase derivative
through order `M` has rapid decay uniformly in the particle number
`N ≥ 2` and on `[0,T]`, and the core properties hold. -/
structure IsFiniteVariantDatum (M : ℕ) (T : ℝ) (α ρ : ℕ → ℝ)
    (χ : ℝ → ℝ) (x : VariantDatumRaw) : Prop
    extends IsVariantDatumCore T α ρ χ x where
  contDiff_initial : ContDiff ℝ (M : ℕ∞) (variantDatumInitial x)
  contDiff_time : ∀ N : ℕ, 2 ≤ N → ∀ t ∈ fixedTimeInterval T,
    ContDiff ℝ (M : ℕ∞) (variantDatumProfile x N t)
  rapid_decay : ∀ j : ℕ, j ≤ M → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k *
        ‖iteratedFDeriv ℝ j (variantDatumProfile x N t) z‖ ≤ C

/-- Smooth variant datum of `prop:variant`: `C^∞` with rapid decay at all
orders uniformly in `N ≥ 2` and on `[0,T]`. -/
structure IsSmoothVariantDatum (T : ℝ) (α ρ : ℕ → ℝ) (χ : ℝ → ℝ)
    (x : VariantDatumRaw) : Prop
    extends IsVariantDatumCore T α ρ χ x where
  contDiff_initial : ContDiff ℝ (⊤ : ℕ∞) (variantDatumInitial x)
  contDiff_time : ∀ N : ℕ, 2 ≤ N → ∀ t ∈ fixedTimeInterval T,
    ContDiff ℝ (⊤ : ℕ∞) (variantDatumProfile x N t)
  rapid_decay : ∀ j k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k *
        ‖iteratedFDeriv ℝ j (variantDatumProfile x N t) z‖ ≤ C

/-- The `N`-particle law `F_t` of a variant datum at time `t`, built from
the `K_N`-flow `variantDatumFlows x N` and the initial density
`variantDatumInitial x` (which is independent of `N`). -/
noncomputable def variantDatumParticleLaw (x : VariantDatumRaw) (N : ℕ)
    (t : ℝ) : Measure (Config N) :=
  particleLaw (variantDatumFlows x N) (variantDatumInitial x) t

/-- The reference product law `Q_t` for a variant datum, with profile
`variantDatumProfile x N` (driven by `K_N`) and either choice of
`q_t = f_t` or `(1 - N^{-1}) f_t + N^{-1} W`. -/
noncomputable def variantDatumReferenceLaw (choice : FixedQChoice)
    (x : VariantDatumRaw) (N : ℕ) (t : ℝ) : Measure (Config N) :=
  fixedReferenceLaw choice (variantDatumProfile x N) N t

/-- `sup_{T/2 ≤ t ≤ T} F_t{Λ_t ≤ x}` of `prop:variant`. -/
noncomputable def variantDatumEventSupProbability (x : VariantDatumRaw)
    (T : ℝ) (N : ℕ) (choice : FixedQChoice) (threshold : ℝ) : ℝ :=
  fixedEventSupProbability T N choice (variantDatumFlows x N)
    (variantDatumProfile x N) threshold

/-- The paper's total-variation distance `‖F_T - Q_T‖_TV` for a variant
datum. -/
noncomputable def variantDatumTV (x : VariantDatumRaw) (N : ℕ)
    (choice : FixedQChoice) (T : ℝ) : ℝ :=
  tvDistPaper (variantDatumParticleLaw x N T)
    (variantDatumReferenceLaw choice x N T)

end RieszChaos
end
end

-- module RieszChaos.Infra.Concentration
section
set_option autoImplicit false
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace RieszChaos.Concentration
/-- The standard normal distribution function `Φ(x) = P(X ≤ x)` for
`X ~ gaussianReal 0 1`, exposed under the explicit probability measure
`gaussianReal 0 1` (TeX 2304--2311). -/
noncomputable def standardNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (gaussianReal 0 1) x

end RieszChaos.Concentration
end
end
end

-- module RieszChaos.Information.Posterior
section
set_option autoImplicit false
set_option relaxedAutoImplicit false
section
open MeasureTheory Filter
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder Topology
namespace RieszChaos
/-- **B15 headline** (`lem:posterior`, TeX 2528–2545).

The quantifier order is explicit:

* `c,C > 0` are fixed first;
* `c' > 0` depends only on `c,C` and is chosen before `C_*`;
* `C_* > 0` is fixed next;
* the uniform little-`o(1)` sequence `ρ : ℕ → ℝ` is chosen before all
  dimensions, scales, data, flows, parameters and times;
* `2 ≤ m ≤ N^{1/10000}`, `ℓ ≤ C m^6`, `a ≥ N^{-1/100}`, `t > 0`,
  `p = k/N ≥ 1/2` and `k ≤ N`;
* spectral bounds and `eq:param-der` hold on the doubled box, together with
  positivity, total mass one and Fisher integrability;
* `S` is the Coulomb particle flow (`IsRieszParticleFlow 2 S`).

The conclusion is `eq:post`, with the infimum over the doubled box, and the
stronger `k=N` form without positive part.  No Gaussian approximation or
Hoeffding assertion is assumed as a hypothesis here; those are the separate
support nodes above. -/
theorem lemma_posterior :
    ∀ (c C : ℝ), 0 < c → 0 < C →
      ∃ c' : ℝ, 0 < c' ∧
        ∀ Cstar : ℝ, 0 < Cstar →
          ∃ ρ : ℕ → ℝ,
            (∀ N : ℕ, 0 ≤ ρ N) ∧
            Tendsto ρ atTop (𝓝 0) ∧
            ∀ (N m ell k : ℕ) (a t : ℝ)
              (D : ParameterizedLaw ell)
              (S : ℝ → Config N → Config N) (hk : k ≤ N),
              2 ≤ m →
              (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10000) →
              (ell : ℝ) ≤ C * (m : ℝ) ^ 6 →
              (N : ℝ) ^ (-(1 : ℝ) / 100) ≤ a →
              0 < t →
              (1 / 2 : ℝ) ≤ posteriorP N k →
              FisherSpectralBounds D a N t c C →
              PosteriorDerivativeBounds D a N t m Cstar →
              PosteriorDensityAssumptions D a N t →
              IsRieszParticleFlow 2 S →
              posteriorAveragedAffinity hk S D a t ≤
                ENNReal.ofReal
                  ((1 + ρ N) *
                    Real.exp (-c' * posteriorInfExponent D a N k t)) ∧
              (k = N →
                posteriorAveragedAffinity hk S D a t ≤
                  ENNReal.ofReal
                    ((1 + ρ N) *
                      Real.exp (-c' * posteriorFullInfExponent D a N t))) := sorry

end RieszChaos
end
end

-- module RieszChaos.Loss.PathLossGaussianDefs
section
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace RieszChaos
/-- The explicit Radon–Nikodym ratio `R_s = (F_s/Q_s)(Z(s))` along the
trajectory `Z(s) = S_s Z(0)` (TeX 2284–2288), with initial law
`G_0 = f_0^{⊗ N}`:
`R_s = ∏_i f_0(Z_0)_i / ∏_i q_s(S_s Z_0)_i`.

The definition is total and depends only on the trajectory point `S_s Z_0`
(since the flow inverse on collision-free configurations gives
`jointDensity S (f 0) s (S_s Z_0) = ∏_i f_0((Z_0)_i)`); it agrees with the
true Radon–Nikodym derivative along collision-free trajectories by
`pathReferenceRatio_eq_densityRatio` and `rnDeriv_particleLaw_referenceLaw`.
At `N = 0` both finite products are `1`, so `R_s = 1`. -/
noncomputable def pathReferenceRatio {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (s : ℝ) (Z0 : Config N) : ℝ :=
  (∏ i : Fin N, f 0 (Z0 i)) /
    (∏ i : Fin N, referenceOneParticleDensity f W N ref s ((S s Z0) i))

/-- `log R_s` along the trajectory started at `Z0`. -/
noncomputable def pathLogReferenceRatio {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (s : ℝ) (Z0 : Config N) : ℝ :=
  Real.log (pathReferenceRatio S f W ref s Z0)

/-- The time-average functional `V_N(t)` of TeX 2286–2288:
`V_N(t) = (1/2) log ((1/t) ∫_0^t R_s^2 ds)`.

The definition is total: on the null collision set it is set to `0`; at
`t = 0` the product `(1/0) * …` is `0` in `ℝ` and `Real.log 0 = 0`; at
`N = 0` the integrand is `1` so `V_N(t) = 0`.  This totalisation differs
from the paper's trajectory definition only on the `G_0`-null collision set
and makes `V_N` measurable from the collision-free continuity lemmas. -/
noncomputable def pathVN {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (t : ℝ) (Z0 : Config N) : ℝ := by
  classical
  exact if Z0 ∈ collisionSet N then 0 else
    (1 / 2 : ℝ) * Real.log
      ((1 / t) * (∫ s in Set.Ioc 0 t,
        (pathReferenceRatio S f W ref s Z0) ^ 2 ∂(volume : Measure ℝ)))

/-- The path maximum `sup_{0 ≤ s ≤ t} log R_s` of TeX 2287, as the literal
order supremum of the image of `[0,t]` on collision-free configurations and
`0` on the collision null set (with Lean's `sSup ∅ = 0` and `sSup` of an
unbounded set as junk values outside the intended domain).  This
totalisation is `G_0`-a.e. the paper's path maximum. -/
noncomputable def pathLogMaximum {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (t : ℝ) (Z0 : Config N) : ℝ := by
  classical
  exact if Z0 ∈ collisionSet N then 0 else
    sSup ((fun s : ℝ => pathLogReferenceRatio S f W ref s Z0) '' Set.Icc 0 t)

/-- The standard normal distribution function `Φ` of TeX 2302–2303. -/
noncomputable def standardNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (gaussianReal 0 1) x

/-- `A := a √λ` of TeX 2301–2302 (finite `λ`). -/
noncomputable def pathLossA (a lam : ℝ) : ℝ := a * Real.sqrt lam

/-- The right side of the first liminf bound of TeX 2305–2306:
`2 Φ(a√λ) - 1` for finite `λ`, and `1` for `λ = ∞`. -/
noncomputable def pathLossTVLower (a : ℝ) (lam : WithTop ℝ) : ℝ :=
  match lam with
  | ⊤ => 1
  | (lam : ℝ) => 2 * standardNormalCDF (pathLossA a lam) - 1

/-- The right side of the second liminf bound of TeX 2307–2310:
`Φ(A - u/(2A)) - e^u Φ(-A - u/(2A))` with `A = a√λ` for finite `λ`, and
`1` for `λ = ∞`. -/
noncomputable def pathLossPathMaxLower (a : ℝ) (u : ℝ) (lam : WithTop ℝ) : ℝ :=
  match lam with
  | ⊤ => 1
  | (lam : ℝ) =>
      let A := pathLossA a lam
      standardNormalCDF (A - u / (2 * A)) -
        Real.exp u * standardNormalCDF (-A - u / (2 * A))

/-- The finite-time bound `eq:pathloss` of TeX 2297–2300 for one reference
law: for all `N ≥ 2` and all small positive times `0 < t ≤ tStar`,
`P{V_N(t) < c t log N} ≤ C exp(-(c t log N))`.

The probability is that of the initial product law `G_0 = f_0^{⊗ N}` (under
which `Z(0) ~ G_0` and `Z(s) = S_s Z(0)`); `N = 0, 1` are deliberately outside
the range, as in the theorem. -/
def PathLossFiniteBound (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (ref : PathLossReference)
    (S : (N : ℕ) → ℝ → Config N → Config N) (c C tStar : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ t : ℝ, 0 < t → t ≤ tStar →
    (initialProductLaw (f 0) N).real
        {Z0 : Config N |
          pathVN (S N) f W ref t Z0 < c * t * Real.log (N : ℝ)} ≤
      C * Real.exp (-(c * t * Real.log (N : ℝ)))

/-- The first liminf lower bound of TeX 2304–2306, uniformly over the two
finite/infinite values of `λ` encoded by `WithTop ℝ`, for one reference law.
The right side is `pathLossTVLower a λ`, equal to the paper's
`2 Φ(a√λ) - 1` for finite `λ > 0` and `1` for `λ = ∞`. -/
def PathLossLiminfTV (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (ref : PathLossReference)
    (S : (N : ℕ) → ℝ → Config N → Config N) (a γ : ℝ) : Prop :=
  ∀ (tSeq : ℕ → ℝ) (lam : WithTop ℝ), 0 < lam →
    (∀ N : ℕ, 0 < tSeq N) →
    Tendsto tSeq atTop (𝓝 0) →
    Tendsto (fun N : ℕ => ((tSeq N * Real.log (N : ℝ) : ℝ) : WithTop ℝ))
      atTop (𝓝 lam) →
    pathLossTVLower a lam ≤
      Filter.liminf (fun N : ℕ =>
        tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
            (referenceLaw f W N ref (tSeq N)) +
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              γ * Real.log (N : ℝ) <
                pathVN (S N) f W ref (tSeq N) Z0}) atTop

/-- The second liminf lower bound of TeX 2307–2310, uniformly over
`λ ∈ (0, ∞]`, for one reference law.  The right side is
`pathLossPathMaxLower a u λ`, the paper's normal-tail difference for finite
`λ`, set to `1` at `λ = ∞`. -/
def PathLossLiminfPathMax (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (ref : PathLossReference)
    (S : (N : ℕ) → ℝ → Config N → Config N) (a : ℝ) : Prop :=
  ∀ (tSeq : ℕ → ℝ) (lam : WithTop ℝ), 0 < lam →
    (∀ N : ℕ, 0 < tSeq N) →
    Tendsto tSeq atTop (𝓝 0) →
    Tendsto (fun N : ℕ => ((tSeq N * Real.log (N : ℝ) : ℝ) : WithTop ℝ))
      atTop (𝓝 lam) →
    ∀ u : ℝ, 0 ≤ u →
      pathLossPathMaxLower a u lam ≤
        Filter.liminf (fun N : ℕ =>
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              u < pathLogMaximum (S N) f W ref (tSeq N) Z0}) atTop

end RieszChaos
end
end

-- module RieszChaos.Information.Fixed
section
set_option linter.style.haveILetI false
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace RieszChaos
/-- **Support node (`eq:aff-mod`, TeX 2748–2751).**  The affinity modulus
`|𝒜(F_t,Q_t) - 𝒜(F_u,Q_u)| ≤ C_L sqrt{N |t-u|}` on `[0,T]`, with `C_L`
independent of `N, t, u`. -/
theorem theorem_fixed_affinity_modulus
    {T : ℝ} (x : FixedDatumRaw) (hx : IsFiniteFixedDatum 1 T x)
    (choice : FixedQChoice) :
    ∃ C_aff : ℝ, 0 ≤ C_aff ∧
      ∀ N : ℕ, 1 ≤ N → ∀ t u : ℝ,
        t ∈ fixedTimeInterval T → u ∈ fixedTimeInterval T →
        |fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) t -
            fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) u| ≤
          C_aff * Real.sqrt ((N : ℝ) * |t - u|) := sorry

/-- **Analytic theorem (finite-regularity construction, `eq:fixed`,
TeX 2492–2499).**  For every integer `M ≥ 6` and real `P ≥ 1` there are a
positive `C^M` initial probability density (encoded by `IsFiniteFixedDatum`)
and constants `T, C > 0` such that, for both reference choices `Q_t`, for
all sufficiently large `N`,
`sup_{T/2 ≤ t ≤ T} F_t {Λ_t ≤ P log N} ≤ C N^{-P}`.
The derivatives of `f_t` through order `M` decay rapidly on `[0,T]` and
`ψ_t` is bounded and Lipschitz by the fields of `IsFiniteFixedDatum`. -/
theorem theorem_fixed_finite (M : ℕ) (hM : 6 ≤ M) (P : ℝ) (hP : 1 ≤ P) :
    ∃ (T C : ℝ) (x : FixedDatumRaw) (N₀ : ℕ),
      0 < C ∧ IsFiniteFixedDatum M T x ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedEventSupProbability T N choice (fixedDatumFlows x N)
            (fixedDatumProfile x) (P * Real.log (N : ℝ)) ≤
          C * (N : ℝ) ^ (-P) := sorry

/-- **Analytic theorem (smooth distribution, `eq:fixed-inf`,
TeX 2499–2506).**  There are a probability law `L` of `C^∞` rapidly
decreasing data (all data satisfying `IsSmoothFixedDatum T` a.e.), some
`c, C, T > 0`, and a threshold such that, for both choices of `Q_t` and all
sufficiently large `N`,
`sup_{T/2 ≤ t ≤ T} E_{f₀} F_t {Λ_t ≤ c L_N} ≤ C e^{-c L_N}`
with `L_N = log N / log(2 + log N)`. -/
theorem theorem_fixed_distribution :
    ∃ (T : ℝ) (L : FixedDataLaw T) (c C : ℝ) (N₀ : ℕ),
      0 < T ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedAveragedEventSupProbability L N choice (c * fixedLN N) ≤
          C * Real.exp (-(c * fixedLN N)) := sorry

end RieszChaos
end
end

-- module RieszChaos.Information.ReferenceChoice
section
section
namespace RieszChaos
open Set Filter MeasureTheory
open scoped Topology
/-- First assertion of `cor:short` (TeX 2768–2770) for each reference law separately: if for one choice of `Q_t` the distance
`‖F_{t_N} − Q_{t_N}‖_TV` tends to zero for all data of the finite regularity class, then `t_N log N → 0`. -/
theorem corollary_short_choice (M : ℕ) (hM : 6 ≤ M) (t : ℕ → ℝ) (ht : IsShortTimeNullSequence t)
    (choice : FixedQChoice)
    (h : ∀ T : ℝ, 0 < T → ∀ x : FixedDatumRaw, IsFiniteFixedDatum M T x →
      Tendsto (fun N : ℕ => fixedTVLaw N choice x (t N)) atTop (𝓝 0)) :
    Tendsto (shortScale t) atTop (𝓝 0) := sorry

/-- The assertion of `theo:fixed` for a prescribed time (TeX 2506–2508), for the law of data of `theorem_fixed_distribution`:
at every `t ∈ [T/2,T]`, almost every datum satisfies the bound for all large dyadic `N`. -/
theorem theorem_fixed_prescribed :
    ∃ (T : ℝ) (L : FixedDataLaw T) (c C : ℝ), 0 < T ∧ 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, t ∈ fixedMidTimeInterval T →
        ∀ᵐ ω ∂L.μ, ∀ᶠ j : ℕ in atTop, ∀ choice : FixedQChoice,
          fixedEventProbability (2 ^ j) choice (L.flows ω (2 ^ j))
              (L.profile ω) t (c * fixedLN (2 ^ j)) ≤
            C * Real.exp (-(c * fixedLN (2 ^ j))) := sorry

end RieszChaos
end
end

-- module RieszChaos.Information.ShortDense
section
set_option linter.style.haveILetI false
set_option autoImplicit false
set_option relaxedAutoImplicit false
section
open Filter MeasureTheory ProbabilityTheory Topology
open scoped Topology BigOperators ENNReal
namespace RieszChaos
/-- **`cor:short` (TeX 2767–2773).**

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
          ∀ choice : FixedQChoice, ShortTVLimitOneAlong t s choice x) := sorry

/-- **`cor:dense`** (`cor:dense`, TeX 2793–2807,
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
short-time Vlasov/flow existence used in the proof; it is not assumed as a
hypothesis of the paper.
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
                CorDenseRandomPerturbation T_A k r D X A := sorry

end RieszChaos
end
end

-- module RieszChaos.Information.VariantPower
section
set_option linter.style.haveILetI false
section
open Filter MeasureTheory ProbabilityTheory CoulombCutoff
open scoped Topology BigOperators ENNReal
namespace RieszChaos
/-- **Analytic statement — part (i) of `prop:variant` (TeX
2899–2902).**

Let `χ_*` be a tail cutoff, `1 < α_N ≤ 2` for all `N ≥ 2` with
`α_N → 2`, and `ρ_N ≥ 0` with `ρ_N → 0`.  Then there exist a time
`T > 0`, one fixed smooth datum `x` as in Theorem 14 (`theo:fixed`) for
the `K_N` systems — its initial density is independent of `N`; its
`N`-indexed profile and flow solve the Vlasov and Newton equations with
`K_N` — and a strictly increasing subsequence of indices `≥ 2` along
which `‖F_T - Q_T‖_TV → 1`, simultaneously for both choices of the
reference law `Q_t` of TeX 2485–2489.  (TeX: "some fixed smooth datum as
in Theorem 14 gives `‖F_T − Q_T‖_TV → 1` along a subsequence for some
`T > 0`.")  The condition `subseq j ≥ 2` is a harmless normalization
(discarding finitely many terms does not change the limit). -/
theorem theorem_variant_tv
    (χ : ℝ → ℝ) (hχ : VariantTailCutoff χ)
    (α ρ : ℕ → ℝ)
    (hα_range : ∀ N : ℕ, 2 ≤ N → 1 < α N ∧ α N ≤ 2)
    (hρ_nonneg : ∀ N : ℕ, 2 ≤ N → 0 ≤ ρ N)
    (hα_lim : Tendsto α atTop (𝓝 2))
    (hρ_lim : Tendsto ρ atTop (𝓝 0)) :
    ∃ (T : ℝ) (x : VariantDatumRaw) (subseq : ℕ → ℕ),
      0 < T ∧ IsSmoothVariantDatum T α ρ χ x ∧ StrictMono subseq ∧
      (∀ j : ℕ, 2 ≤ subseq j) ∧
      ∀ choice : FixedQChoice,
        Tendsto (fun j : ℕ => variantDatumTV x (subseq j) choice T)
          atTop (𝓝 1) := sorry

/-- **Analytic statement — part (ii) of `prop:variant` (TeX
2902–2904).**

Under `1 < α_N ≤ 2`, `ρ_N ≥ 0`, `ρ_N ≤ N^{-b}` and
`2 - α_N ≤ B / log N` for all `N ≥ 2`, with `b > 0` and `B > 0`, the
finite-regularity assertion `eq:fixed` of Theorem 14 holds for the
`K_N` systems: for every integer `M ≥ 6` and real `P ≥ 1` there exist
`C > 0`, `T > 0`, one fixed finite-regularity datum `x` (initial
density independent of `N`, `C^M` and rapidly decaying uniformly for
`N ≥ 2`) and a threshold `N₀ ≥ 2` such that for all `N ≥ N₀` and both
choices of `Q_t`,
`sup_{T/2≤t≤T} F_t{Λ_t ≤ P log N} ≤ C N^{-P}`.

The quantitative assumptions imply `α_N → 2` and `ρ_N → 0`; they need
not be repeated as separate hypotheses.  The exponent minimum used in
the proof is `variantMinExponent`, with the terms `log(1/ρ_N)` and
`1/(2 - α_N)` omitted when `ρ_N = 0` or `α_N = 2` respectively. -/
theorem theorem_variant_finite
    (χ : ℝ → ℝ) (hχ : VariantTailCutoff χ)
    (α ρ : ℕ → ℝ)
    (hα_range : ∀ N : ℕ, 2 ≤ N → 1 < α N ∧ α N ≤ 2)
    (hρ_nonneg : ∀ N : ℕ, 2 ≤ N → 0 ≤ ρ N)
    (b B : ℝ) (hb : 0 < b) (hB : 0 < B)
    (hρ_bound : ∀ N : ℕ, 2 ≤ N → ρ N ≤ (N : ℝ) ^ (-b))
    (hα_bound : ∀ N : ℕ, 2 ≤ N → 2 - α N ≤ B / Real.log (N : ℝ))
    (M : ℕ) (hM : 6 ≤ M) (P : ℝ) (hP : 1 ≤ P) :
    ∃ (T C : ℝ) (x : VariantDatumRaw) (N₀ : ℕ),
      0 < C ∧ IsFiniteVariantDatum M T α ρ χ x ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        variantDatumEventSupProbability x T N choice (P * Real.log (N : ℝ)) ≤
          C * (N : ℝ) ^ (-P) := sorry

/-- **Analytic statement — part (iii) of `prop:variant` (TeX
2904–2911).**

For fixed `2 < α < 3` and no cutoff (`ρ_N = 0`, so `K_N = K_α` is the
original Riesz kernel), there exist a fixed smooth datum `x`, constants
`c, C, T > 0` and a threshold `N₀ ≥ 2` such that, for all `N ≥ N₀` and
both choices of `Q_t`,
`sup_{T/2≤t≤T} F_t{Λ_t ≤ exp(c L_N)} ≤ C exp(-exp(c L_N))`,
with `L_N = log N / log(2 + log N)`.  The threshold `N₀ ≥ 2` makes both
`L_N` and the particle system well-defined. -/
theorem theorem_variant_supercritical
    (χ : ℝ → ℝ) (hχ : VariantTailCutoff χ)
    {α : ℝ} (hα : 2 < α ∧ α < 3) :
    ∃ (T c C : ℝ) (x : VariantDatumRaw) (N₀ : ℕ),
      0 < T ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
      IsSmoothVariantDatum T (fun _ : ℕ => α) (fun _ : ℕ => 0) χ x ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        variantDatumEventSupProbability x T N choice
            (Real.exp (c * fixedLN N)) ≤
          C * Real.exp (-Real.exp (c * fixedLN N)) := sorry

end RieszChaos
end
end

-- module RieszChaos.Loss.PathLoss
section
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace RieszChaos
/-- **`theo:pathloss`, Gaussian reference law.**
Theorem 12 (`theo:pathloss`) of `Coulomb-subcritical-rev1.tex`,
TeX 2294–2313, for the reference law `Q_s = G_s = f_s^{⊗ N}`.

The constants `a, c, C, γ, t_*` are positive and depend only on the profile
`PathLossProfile T f` (TeX 2274–2276: positivity, bounded Lipschitz
field/score, and rapid uniform decay of `f_s` through derivative order 2; no
all-order Schwartz hypothesis; `BaseProfile.toPathLossProfile` shows that
`BaseProfile` is a special case).  They are chosen before the flow family
`S`.  The condition
`t_* ≤ T` is harmless (the existence assertion is unchanged by replacing
`t_*` with `min t_* T`, since `T > 0`).  The finite-time bound is
`PathLossFiniteBound`, and both liminf lower bounds are
`PathLossLiminfTV` and `PathLossLiminfPathMax`, with the right sides extended
to `1` at `λ = ∞`.  The analytic proof (quadratic-form Gaussian tails,
replacement argument, triangular CLT) is given in the proofs below; no paper-proved
hypothesis is added as a headline assumption. -/
theorem theorem_pathloss_gaussian {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    ∃ a c C γ tStar : ℝ,
      0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
          PathLossFiniteBound f (fun _ => 0) .gaussian S c C tStar ∧
          PathLossLiminfTV f (fun _ => 0) .gaussian S a γ ∧
          PathLossLiminfPathMax f (fun _ => 0) .gaussian S a := sorry

/-- **`theo:pathloss`, mixture reference law.**
Theorem 12 (`theo:pathloss`) of `Coulomb-subcritical-rev1.tex`,
TeX 2294–2313, for the mixture reference law
`Q_s = ((1 - N⁻¹) f_s + N⁻¹ W)^{⊗ N}` of TeX 2279–2281.

For every marginal bound `M > 0`, the constants `a, c, C, γ, t_*` are chosen
before `W` and depend only on the profile `PathLossProfile T f` (finite-order
C² rapid decay, TeX 2274–2276; `BaseProfile` is a special case) and on
`M`; `W`
enters only through `IsReferenceMixtureDensity W M` (continuous probability
density with spatial marginal bounded by `M`).  The condition `t_* ≤ T` is
again harmless. -/
theorem theorem_pathloss_mixture {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    ∀ M : ℝ, 0 < M →
      ∃ a c C γ tStar : ℝ,
        0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
        ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W M →
          ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
            (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
              PathLossFiniteBound f W .mixture S c C tStar ∧
              PathLossLiminfTV f W .mixture S a γ ∧
              PathLossLiminfPathMax f W .mixture S a := sorry

/-- `theorem_pathloss` packages the two reference-law cases of
Theorem 12 (`theo:pathloss`, TeX 2294–2313); it is the headline
declaration of `Loss/PathLoss.lean`.  It is a direct consequence of the two
theorems `theorem_pathloss_gaussian` and
`theorem_pathloss_mixture`. -/
theorem theorem_pathloss {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    (∃ a c C γ tStar : ℝ,
      0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
          PathLossFiniteBound f (fun _ => 0) .gaussian S c C tStar ∧
          PathLossLiminfTV f (fun _ => 0) .gaussian S a γ ∧
          PathLossLiminfPathMax f (fun _ => 0) .gaussian S a) ∧
    (∀ M : ℝ, 0 < M →
      ∃ a c C γ tStar : ℝ,
        0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
        ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W M →
          ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
            (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
              PathLossFiniteBound f W .mixture S c C tStar ∧
              PathLossLiminfTV f W .mixture S a γ ∧
              PathLossLiminfPathMax f W .mixture S a) := sorry

end RieszChaos
end
end

-- module RieszChaos.Loss.Tubes
section
section
open MeasureTheory
open scoped InnerProduct InnerProductSpace BigOperators MatrixOrder Matrix ENNReal
namespace RieszChaos
/-- Lemma 13 (`lem:tubes`) of `Coulomb-subcritical-rev1.tex`, TeX 2325–2335.

In the Coulomb setting `α = 2` of TeX 2274–2292 and under the finite-`C²`
path-loss profile assumptions of TeX 2274–2276 (positivity, bounded
Lipschitz field/score, and uniform rapid decay of `f_s` and its first two
phase derivatives; encoded by `PathLossProfile T f`, with `BaseProfile`
only as a special case), for any sufficiently large integer `m` there is an
orthonormal family `(φ_a)_{1 ≤ a ≤ l}` of centred tests (zero `f_0`-mean)
with `l ≲ m^6` and `‖φ_a‖_{C_b^j} ≲_j m^{3+j}` such that for each of the
three operators `D_t = -J_t`, `U_t U_t^* - I`, `U_t^* U_t - I`,
`∑_{a,b} |⟨φ_a, D_t φ_b⟩|² ≥ c t log m` for all `m^{-1/2} ≤ t ≤ t_*`.

The propagator input `D : LinearisedPropagatorData 2 T f` is kept separate
from the profile predicate.  The constants `m0, c, t_*, C6, Cj` are quantified
outside `∀ m`, so they are independent of `m` and of the family; `m0 ≥ 2` and
`m0^{-1/2} ≤ t_*` make the quantified time interval nonempty.  The proof
(`Proofs/Tb*.lean`) uses the encounter lower bound `eq:encounter` (TeX 2342–2346). -/
theorem lemma_tubes {T : ℝ} {f : ℝ → Phase → ℝ}
    (hprofile : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ (m0 : ℕ) (c tStar C6 : ℝ) (Cj : ℕ → ℝ),
      2 ≤ m0 ∧ 0 < c ∧ 0 < tStar ∧ tStar ≤ T ∧
      tubeStartTime m0 ≤ tStar ∧ 0 < C6 ∧ (∀ j : ℕ, 0 < Cj j) ∧
      ∀ m : ℕ, m0 ≤ m →
        ∃ (l : ℕ) (φ : Fin l → Phase → ℝ)
          (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
          (l : ℝ) ≤ C6 * (m : ℝ) ^ 6 ∧
          Orthonormal ℝ
            (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) ∧
          (∀ j : ℕ, ∀ a : Fin l,
            tubeCbNorm j (φ a) ≤ ENNReal.ofReal (Cj j * (m : ℝ) ^ (3 + j))) ∧
          ∀ (choice : TubeOperatorChoice) (t : ℝ),
            tubeStartTime m ≤ t → t ≤ tStar →
            c * t * Real.log (m : ℝ) ≤
              tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam choice t)
                (fun a : Fin l =>
                  centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) := sorry

end RieszChaos
end
end

-- module RieszChaos.Main.TheoremProcess
section
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace
namespace RieszChaos
/-- The joint path-valued random variable of `theorem_process`, with a zero
continuous default on the collision set. -/
noncomputable def processJointPath {α T : ℝ} {f : ℝ → Phase → ℝ}
    (_hbase : BaseProfile α T f) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N) (_hS : IsRieszParticleFlow α S)
    {m : ℕ} (φ : Fin m → ProcessTest f T) (Z : Config N) :
    C(processTimeInterval T, (Fin m → ℝ) × ℝ) := by
  classical
  exact if hZ : IsCollisionFree Z then
    if h : Continuous (fun t : processTimeInterval T =>
        (fun k : Fin m => processFieldAt D S t.1 ((φ k).toFun t.1) Z,
          processLambdaAt S f t.1 Z)) then
      ⟨fun t : processTimeInterval T =>
        (fun k : Fin m => processFieldAt D S t.1 ((φ k).toFun t.1) Z,
          processLambdaAt S f t.1 Z), h⟩
    else 0
  else 0

/-- The uniform-in-probability residual at time `t`, evaluated with an
explicit jointly continuous adjoint representative (TeX 207–208). -/
noncomputable def processResidualValue {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (S : ℝ → Config N → Config N)
    (φ : ProcessTest f T) (ψ : AdjointRepresentative D φ) (t : ℝ) (Z : Config N) : ℝ :=
  processFieldAt D S t (φ.toFun t) Z -
    pulledBackEmpiricalField (backwardCharacteristic D.Φ) 0 (ψ.ψ t) Z

/-- The destination value at time `t` for the chosen isonormal process `W`
and linearised data `D`: the finite vector
`(W(U_t^* φ^k_t))_k` together with
`	frac12 I₂(A_t) + m(A_t)`, where `A_t = U_t^* U_t - I`, `I₂(A_t)` is the
second Gaussian chaos along the chosen spectral resolution
`res t` (`secondChaos`), and `m` is the trace-log scalar of
`RieszChaos.Infra.TraceLog` (TeX 184–194, 202–206).  The same isonormal
field `W` drives both components. -/
noncomputable def processLimitAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    {m : ℕ} (φ : Fin m → ProcessTest f T) (ω : W.Ω)
    (t : processTimeInterval T) : (Fin m → ℝ) × ℝ := by
  letI : MeasurableSpace W.Ω := W.mΩ
  haveI : IsProbabilityMeasure W.μ := W.prob
  let ht : t.1 ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval t.2
  exact
    (fun k : Fin m => W.W (adjointTestClass D (φ k) t.1) ω,
      (1 / 2 : ℝ) * secondChaos (res t.1 ht) W.W W.μ ω +
        RieszChaos.m (A_t D.Ufam t.1))

/-- A continuous modification of the limiting Gaussian path (TeX 196–209).
The field `path` is a genuine continuous-map-valued random variable, and
`ae_eq` identifies every time evaluation with `processLimitAt`; no sample is
replaced by the zero path. -/
structure ContinuousLimitModel {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    {m : ℕ} (φ : Fin m → ProcessTest f T) where
  /-- The continuous-map-valued limiting path (TeX 196–209). -/
  path : W.Ω → C(processTimeInterval T, (Fin m → ℝ) × ℝ)
  /-- Measurability of the continuous-map-valued random variable (TeX 196–209). -/
  measurable : letI : MeasurableSpace W.Ω := W.mΩ; Measurable path
  /-- Every time evaluation agrees with the explicit Gaussian limit almost surely
  (TeX 202–206). -/
  ae_eq : letI : MeasurableSpace W.Ω := W.mΩ; ∀ t : processTimeInterval T, ∀ᵐ ω ∂W.μ,
    path ω t = processLimitAt D W res φ ω t

/-- The limiting path-valued random variable determined by an arbitrary
continuous modification `L` (TeX 196–209, 202–206). -/
noncomputable def processLimitPath {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (L : ContinuousLimitModel D W res φ) (ω : W.Ω) :
    C(processTimeInterval T, (Fin m → ℝ) × ℝ) :=
  L.path ω

/-- Theorem `theo:process` (`eq:joint`) of `Coulomb-subcritical-rev1.tex`,
TeX 196–209.

Let `1 < α ≤ maxSubcriticalAlpha = 1927/1000` (TeX 141), let `f` satisfy
`eq:base` on `[0,T+1]` (`BaseProfile α T f`, TeX 106–114), and let `f` also
satisfy `eq:strong` when `shortProofThreshold = 9 - √51 ≤ α` (TeX 117–120,
142).  The Riesz exponent predicate `IsRieszExponent α` (TeX 75) is derived
internally from `1 < α ≤ maxSubcriticalAlpha`, not assumed separately.

Let `S_N` be a Riesz particle flow for every `N : ℕ`,
`hS : ∀ N, IsRieszParticleFlow α (S N)` (TeX 73–82; existence of such flows
is the separate node `exists_rieszParticleFlow`), with initial product law
`G_0 = initialProductLaw (f 0) N` (TeX 93).  Let `φ^1, …, φ^m` be a finite
list of admissible time-dependent tests (`ProcessTest f T`, TeX 198–200),
each in `HH = L²₀(f_0 dz)` via zero average `integralCLM₂`, jointly `C¹` in
time and phase and uniformly bounded in `C_b¹` together with its time
derivative.

Then, for arbitrary `D : LinearisedData α T f`, isonormal data `W`, a
separately supplied spectral family `res`, and continuous modification `L`,
we have:

1. **Joint convergence in `C([0,T])`** (TeX 200–206):
   the `C([0,T], (Fin m → ℝ) × ℝ)`-valued random variables
   `Z ↦ (t ↦ ((X_{N,t}(φ^k_t))_k, Λ_{N,t}))` converge in distribution under
   `initialProductLaw (f 0) N`, as `N → ∞`, to
   `ω ↦ (t ↦ ((W(U_t^* φ^k_t))_k, 1/2 I₂(A_t) + m(A_t)))`.
   Here `X_{N,t}(φ^k_t) = N^{-1/2} ∑_i φ^k_t(Φ_{0,t}(S_N(t)Z)_i)` is the
   existing `pulledBackEmpiricalField` (TeX 168–171, 181–182),
   `Λ_{N,t}` is the existing `pathLogRatio` (`eq:log`, TeX 97–100),
   `I₂(A_t)` is `secondChaos` along the supplied resolution `res t`, and
   `m` is `TraceLog.m` (TeX 184–194).  The same isonormal `W` drives both the
   empirical and likelihood components.

2. **Uniform-in-probability residual** (TeX 207–208): for every `ε > 0`,
   the initial-product probability of
   `{∃ t ∈ [0,T], ∃ k : Fin m, |X_{N,t}(φ^k_t) − X_{N,0}(U_t^* φ^k_t)| > ε}`
   tends to `0` as `N → ∞`.

The quantifiers over `α, T, f`, the conditional strong hypothesis, the flow
family `S` and the finite test list `φ` are all outside the limits `N → ∞`;
`D`, `W`, `res` and `L` are universally quantified, not chosen objects. -/
theorem theorem_process {T : ℝ} {f : ℝ → Phase → ℝ} {α : ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    (L : ContinuousLimitModel D W res φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) :
    letI : MeasurableSpace W.Ω := W.mΩ
    haveI : IsProbabilityMeasure W.μ := W.prob
    letI : ∀ N : ℕ, IsProbabilityMeasure (initialProductLaw (f 0) N) :=
      fun N => isProbabilityMeasure_initialProductLaw_of_base hbase N
    TendstoInDistribution
        (fun (N : ℕ) (Z : Config N) => processJointPath hbase D (S N) (hS N) φ Z)
        atTop
        (fun ω => processLimitPath D W res φ L ω)
        (fun N => initialProductLaw (f 0) N)
        W.μ ∧
      ∀ ε : ℝ, 0 < ε → Tendsto
        (fun N : ℕ => initialProductLaw (f 0) N
          {Z : Config N | ∃ t ∈ processTimeInterval T, ∃ k : Fin m,
            ε < |processResidualValue D (S N) (φ k) (ψ k) t Z|})
        atTop (𝓝 0) := sorry

end RieszChaos
end
end

-- module RieszChaos.Main.Covariance
section
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal
set_option linter.style.haveILetI false
namespace RieszChaos
universe u
variable {X : Type u} [MeasurableSpace X]
/-- The Gaussian law `N_C` on the countable product of real lines, with mean
zero and covariance `C` in the coordinates of the chosen centred basis
(TeX 132–138).  The covariance proof `hC` is explicit so the law can be
chosen through `exists_gaussianCoordinateLaw`. -/
noncomputable def gaussianLaw {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (B : CountableCentredBasis μ)
    (C : centredL2 μ →L[ℝ] centredL2 μ) (hC : IsCovarianceOperator C) :
    Measure (ℕ → ℝ) :=
  Classical.choose (exists_gaussianCoordinateLaw B.b B.orthonormal C hC)

/-- The standard normal coordinate law `N_I` on `ℕ → ℝ` (TeX 132–138). -/
noncomputable def gaussianIdentityLaw {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (B : CountableCentredBasis μ) :
    Measure (ℕ → ℝ) :=
  gaussianLaw B (ContinuousLinearMap.id ℝ (centredL2 μ)) isCovarianceOperator_id

/-- The Gaussian total-variation distance `‖N_C - N_I‖_TV` in the paper's
normalisation (TeX 146–151). -/
noncomputable def covarianceDistance {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (B : CountableCentredBasis μ)
    (C : centredL2 μ →L[ℝ] centredL2 μ) (hC : IsCovarianceOperator C) : ℝ :=
  tvDistPaper (gaussianLaw B C hC) (gaussianIdentityLaw B)

/-- The absolute difference in `eq:TV` between the particle-marginal TV
distance and the Gaussian covariance-shift distance (TeX 146–151). -/
noncomputable def mainTVError {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact |tvDistPaper (marginalLaw S (f 0) t k hk) (productLaw f t k) -
    covarianceDistance B (centredCovariance D k hk t ht)
      (isCovarianceOperator_scaledSigma D k hk t ht)|

end RieszChaos
end
end

-- module RieszChaos.Main.OverlapError
section
section
namespace RieszChaos
/-- The time-dependent factor `N^{-ω} + τ N^ω`, with
`ω = coulombOmega = 19/400`, in the bound `eq:overlap` of `theo:overlap`
(`Coulomb-subcritical-rev1.tex`, TeX 225–233).  Here `τ = t - s ≥ 0` is the
time gap; the full bound is `C * (N : ℝ)^ε * overlapError N (t - s)`. -/
noncomputable def overlapError (N : ℕ) (τ : ℝ) : ℝ :=
  (N : ℝ) ^ (-coulombOmega) + τ * (N : ℝ) ^ coulombOmega

end RieszChaos
end
end

-- module RieszChaos.Main.TheoremMain
section
section
open Filter Asymptotics MeasureTheory ProbabilityTheory
open scoped Topology
namespace RieszChaos
/-- The error in `eq:TV` at a time in `[0,T]` (TeX 146–151). -/
noncomputable def mainProcessTVError {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    {t : ℝ} (ht : t ∈ processTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact mainTVError D B S t
    (mem_profileTimeInterval_of_mem_processTimeInterval ht) k hk

/-- The literal supremum in `eq:TV`, over `t ∈ [0,T]` and `1 ≤ k ≤ N`
(TeX 146–151).  At `N = 0` the indexing type is empty and `sSup ∅ = 0` in
`ℝ`, which is consistent with the limit as `N → ∞`. -/
noncomputable def mainTVSupremum {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (S : (N : ℕ) → ℝ → Config N → Config N) (N : ℕ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact sSup (Set.range (fun q : (processTimeInterval T) ×
      {k : ℕ // 1 ≤ k ∧ k ≤ N} =>
    mainProcessTVError D B (S N) q.1.2 q.2.1 q.2.2.2))

/-- The first assertion of `theo:main`: `Sigma_t - I` is Hilbert–Schmidt
on the centred space (TeX 143–146). -/
theorem theorem_main_hilbertSchmidt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) := sorry

/-- The uniform formula `eq:TV` of `theo:main` (TeX 146–151). -/
theorem theorem_main_tv {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    Tendsto (mainTVSupremum D B S) atTop (𝓝 0) := sorry

/-- Mutual contiguity of the particle and product laws along every sequence
of times `t_N ∈ [0,T]` (TeX 154–156).  Events are measurable subsets;
`Measure.real` expresses their probabilities as real numbers. -/
theorem theorem_main_contiguity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N))
    (t : ℕ → ℝ) (ht : ∀ N, t N ∈ processTimeInterval T)
    (A : (N : ℕ) → Set (Config N)) (hA : ∀ N, MeasurableSet (A N)) :
    Tendsto (fun N : ℕ =>
      (particleLaw (S N) (f 0) (t N)).real (A N)) atTop (𝓝 0) ↔
    Tendsto (fun N : ℕ => (productLaw f (t N) N).real (A N)) atTop (𝓝 0) := sorry

/-- At each fixed `t ∈ (0,T]`, the marginal TV distance tends to zero
exactly when `k_N = o(N)` (TeX 152–154). -/
theorem theorem_main_dichotomy {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N))
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N) :
    Tendsto (fun N : ℕ => tvDistPaper
      (marginalLaw (S N) (f 0) t (k N) (hk N)) (productLaw f t (k N)))
      atTop (𝓝 0) ↔
    (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := sorry

/-- Theorem 1 (`theo:main`) of `Coulomb-subcritical-rev1.tex`, TeX 140–156.

Under `eq:base`, `1 < α ≤ 1927/1000`, and `eq:strong` when
`9 - √51 ≤ α`, for every family of Riesz particle flows:

* `Sigma_t - I` is Hilbert–Schmidt for every `t ∈ [0,T+1]`;
* the supremum over `t ∈ [0,T]` and `1 ≤ k ≤ N` of the absolute difference
  between the marginal and Gaussian TV distances tends to zero;
* at every fixed `t ∈ (0,T]`, marginal TV convergence to zero is equivalent
  to `k_N = o(N)`; and
* for every `t_N ∈ [0,T]` and every sequence of measurable events `A_N`,
  `F_{t_N}(A_N) → 0` iff `G_{t_N}(A_N) → 0`.

The quantifiers over the profile, flow family, fixed time, sequence `k`, time
sequence and events are exactly those of the component theorems above. -/
theorem theorem_main {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    (∀ t : ℝ, ∀ ht : t ∈ profileTimeInterval T,
      IsHilbertSchmidt (centredSigmaOperator D t ht - 1)) ∧
    Tendsto (mainTVSupremum D B S) atTop (𝓝 0) ∧
    (∀ {t : ℝ}, t ∈ Set.Ioc 0 T → ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
      Tendsto (fun N : ℕ => tvDistPaper
        (marginalLaw (S N) (f 0) t (k N) (hk N)) (productLaw f t (k N)))
        atTop (𝓝 0) ↔
      (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ))) ∧
    (∀ (t : ℕ → ℝ), (∀ N, t N ∈ processTimeInterval T) →
      ∀ (A : (N : ℕ) → Set (Config N)), (∀ N, MeasurableSet (A N)) →
        (Tendsto (fun N : ℕ =>
          (particleLaw (S N) (f 0) (t N)).real (A N)) atTop (𝓝 0) ↔
        Tendsto (fun N : ℕ => (productLaw f (t N) N).real (A N)) atTop (𝓝 0))) := sorry

open scoped InnerProduct InnerProductSpace
/-- The flow `S_{t,s}` from time `s` to time `t`, written using the
autonomous one-parameter flow `S` as `S (t - s)` (TeX 158-166). -/
def timeShiftFlow {N : ℕ} (S : ℝ → Config N → Config N) (s t : ℝ) : Config N → Config N :=
  S (t - s)

/-- The shifted particle law at time `t`, started at time `s` from
independent samples of `f_s`: `(S_{t,s})_# (f_s)^{⊗N}` (TeX 158-166). -/
noncomputable def timeShiftParticleLaw {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (s t : ℝ) : Measure (Config N) :=
  pushforwardLaw (timeShiftFlow S s t) (initialProductLaw (f s) N)

/-- The first-`k` marginal `(F_{t,s})^{(k)}` of the shifted particle law
(TeX 158-166). -/
noncomputable def timeShiftMarginalLaw {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (s t : ℝ) (k : ℕ) (hk : k ≤ N) : Measure (Config k) :=
  firstKMarginal (timeShiftParticleLaw S f s t) k hk

universe u
/-- The two-time covariance `Σ_{t,s} := U_{t,s} U_{t,s}^*` (TeX 143 and
158–166, with `U_{t,s}` in place of `U_t`). -/
noncomputable def Sigma_ts {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : ℝ → ℝ → E →L[ℝ] E) (t s : ℝ) : E →L[ℝ] E :=
  (U t s) ∘L (U t s)†

lemma average_sigmaShifted {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    integralCLM₂ (vlasovMeasure f 0) (Sigma_ts D.Ufam t s x) =
      integralCLM₂ (vlasovMeasure f 0) x := sorry

/-- `Σ_{t,s} := U_{t,s} U_{t,s}^*` restricted to the zero-average Hilbert
space `L²₀(f_0)` (TeX 143 and 158–166). -/
noncomputable def centredSigmaShifted {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) (s t : ℝ)
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0) := by
  letI := D.finiteMeasure
  exact centredRestriction (Sigma_ts D.Ufam t s) (average_sigmaShifted D hs ht)

/-- The shifted covariance `I + (k/N)(Σ_{t,s} - I)` on `L²₀(f_0)`
(TeX 146–151 and 158–166). -/
noncomputable def centredCovarianceShifted {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (k : ℕ) (_hk : k ≤ N)
    (s t : ℝ) (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0) := by
  letI := D.finiteMeasure
  exact (1 : centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0)) +
    ((k : ℝ) / (N : ℝ)) • (centredSigmaShifted D s t hs ht - 1)

/-- Positivity of `I + (k/N)(Σ_{t,s} - I)` for `k ≤ N` (TeX 146–151 and
158–166), including `N = 0`, with no Hilbert–Schmidt assumption. -/
theorem isCovarianceOperator_scaledSigmaShifted {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    IsCovarianceOperator (centredCovarianceShifted D k hk s t hs ht) := sorry

/-- The triangular time domain `0 ≤ s ≤ t ≤ T` of the shifted remark
(TeX 158–162). -/
abbrev processTimeTriangle (T : ℝ) : Type :=
  {p : ℝ × ℝ // p.1 ∈ processTimeInterval T ∧ p.2 ∈ processTimeInterval T ∧ p.1 ≤ p.2}

/-- The time-shifted `eq:TV` error at `0 ≤ s ≤ t ≤ T`, with `U_{t,s}` and
the shifted initial law `f_s^{⊗N}` (TeX 158–166). -/
noncomputable def timeShiftTVError {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact |tvDistPaper (timeShiftMarginalLaw S f s t k hk) (productLaw f t k) -
    covarianceDistance B (centredCovarianceShifted D k hk s t
        (mem_profileTimeInterval_of_mem_processTimeInterval hs)
        (mem_profileTimeInterval_of_mem_processTimeInterval ht))
      (isCovarianceOperator_scaledSigmaShifted D k hk
        (mem_profileTimeInterval_of_mem_processTimeInterval hs)
        (mem_profileTimeInterval_of_mem_processTimeInterval ht))|

/-- The literal supremum of the shifted `eq:TV` error over
`0 ≤ s ≤ t ≤ T` and `1 ≤ k ≤ N` (TeX 158–166).  At `N = 0` the `k`-index
is empty and the real `sSup` is `0`. -/
noncomputable def timeShiftTVSupremum {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (S : (N : ℕ) → ℝ → Config N → Config N) (N : ℕ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact sSup (Set.range (fun q : processTimeTriangle T ×
      {k : ℕ // 1 ≤ k ∧ k ≤ N} =>
    timeShiftTVError D B (S N) q.1.2.1 q.1.2.2.1 q.2.1 q.2.2.2))

/-- The shifted Gaussian total-variation expression
`‖N_{I+(k/N)(Σ_{t,s}-I)} - N_I‖_TV` in `eq:TV` (TeX 148 and 158–166). -/
noncomputable def shiftedCovarianceDistance {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact covarianceDistance B (centredCovarianceShifted D k hk s t
      (mem_profileTimeInterval_of_mem_processTimeInterval hs)
      (mem_profileTimeInterval_of_mem_processTimeInterval ht))
    (isCovarianceOperator_scaledSigmaShifted D k hk
      (mem_profileTimeInterval_of_mem_processTimeInterval hs)
      (mem_profileTimeInterval_of_mem_processTimeInterval ht))

/-- **Gaussian well-definedness in the full range `1 < α < 2`** (TeX
163–165).  The data are the finite-Schur propagator data
`P : LinearisedPropagatorData α T f` (with `P.kernel_schur` and
`P.kernel_centred`); no Hilbert–Schmidt or `eq:strong` assumption is used,
and the particle theorem's bound `α ≤ 1.927` is not imposed. -/
theorem remark_gaussianWellDefined {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α < 2)
    (hbase : BaseProfile α T f)
    (P : LinearisedPropagatorData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) P.finiteMeasure)
    {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (hst : s ≤ t) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := P.finiteMeasure
    let D := LinearisedData.ofPropagatorData P
    let hs' := mem_profileTimeInterval_of_mem_processTimeInterval hs
    let ht' := mem_profileTimeInterval_of_mem_processTimeInterval ht
    let C := centredCovarianceShifted D k hk s t hs' ht'
    let hC := isCovarianceOperator_scaledSigmaShifted D k hk hs' ht'
    IsCovarianceOperator C ∧
    GaussianCoordinateLaw B.b C (gaussianLaw B C hC) ∧
    0 ≤ shiftedCovarianceDistance D B k hk hs ht ∧
    shiftedCovarianceDistance D B k hk hs ht ≤ 1 := sorry

/-- **Remark 2 (`remark_timeShift`, TeX 158–162): shifted assertion.**
Under the hypotheses of `theo:main`, for independent sampling from `f_s`:

* `eq:TV` holds uniformly for `0 ≤ s ≤ t ≤ T` with `U_{t,s}` in place of
  `U_t` and with `f_s^{⊗N}` as the initial law;
* mutual contiguity holds uniformly for `0 ≤ s ≤ t ≤ T`, for arbitrary
  time sequences `s_N ≤ t_N` in `[0,T]`;
* necessity of `k = o(N)` holds for fixed `s < t`, and uniformly when
  `t - s` is bounded away from zero.

The Gaussian well-definedness part of the remark in the full range
`1 < α < 2` is `remark_gaussianWellDefined`, kept separate as in `PLAN.md`
B02.  The four component theorems above are proved in this file; the paper's
remark supplies no proof of them. -/
theorem remark_timeShift {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    Tendsto (timeShiftTVSupremum D B S) atTop (𝓝 0) ∧
    (∀ (s t : ℕ → ℝ), (∀ N, s N ∈ processTimeInterval T) →
      (∀ N, t N ∈ processTimeInterval T) → (∀ N, s N ≤ t N) →
      ∀ (A : (N : ℕ) → Set (Config N)), (∀ N, MeasurableSet (A N)) →
        (Tendsto (fun N : ℕ =>
          (timeShiftParticleLaw (S N) f (s N) (t N)).real (A N)) atTop (𝓝 0) ↔
        Tendsto (fun N : ℕ => (productLaw f (t N) N).real (A N)) atTop (𝓝 0))) ∧
    (∀ {s t : ℝ}, s ∈ processTimeInterval T → t ∈ processTimeInterval T → s < t →
      ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
        Tendsto (fun N : ℕ => tvDistPaper
          (timeShiftMarginalLaw (S N) f s t (k N) (hk N))
          (productLaw f t (k N))) atTop (𝓝 0) →
        (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ))) ∧
    (∀ {δ : ℝ}, 0 < δ →
      ∀ (s t : ℕ → ℝ), (∀ N, s N ∈ processTimeInterval T) →
      (∀ N, t N ∈ processTimeInterval T) →
      (∀ N, δ ≤ t N - s N) →
      ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
        Tendsto (fun N : ℕ => tvDistPaper
          (timeShiftMarginalLaw (S N) f (s N) (t N) (k N) (hk N))
          (productLaw f (t N) (k N))) atTop (𝓝 0) →
        (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ))) := sorry

end RieszChaos
end
end

-- module RieszChaos.Main.TheoremOverlap
section
section
namespace RieszChaos
/-- Theorem 4 (`theo:overlap`, `eq:overlap`) of
`Coulomb-subcritical-rev1.tex`, TeX 225–233, at the Coulomb exponent
`α = 2` and `ω = coulombOmega = 19/400`.

The exact statement is: for every profile `f` satisfying `eq:base` and
`eq:strong` at `α = 2` (`hf : StrongProfile 2 T f`), every `ε > 0` admits a
nonnegative real `C`, independent of `N`, of the flow `S` and of `s, t`
(depending only on `T`, `f` and `ε`), such that for every `N : ℕ`, every
`S : ℝ → Config N → Config N` satisfying `IsRieszParticleFlow 2 S`, and all
real `0 ≤ s ≤ t ≤ T`,
`tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t N) ≤
C * (N : ℝ)^ε * overlapError N (t - s)`.

Here the left measure is `(S_{t-s})_# G_s` (with `G_s = productLaw f s N`)
and the right measure is `G_t = f_t^{⊗N} = productLaw f t N`; `tvDistPaper`
is the paper's `sup_A |P(A) - Q(A)|` convention (TeX 132).  The quantifier
order `ε`, then `C`, then `N`, `S`, `s`, `t` is preserved; no separate
constant is chosen for each `N`, and no `lem:micro`, collision-freeness,
mass-conservation or other paper-proved hypothesis is added. -/
theorem theorem_overlap {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (S : ℝ → Config N → Config N),
        IsRieszParticleFlow 2 S →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
          tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t N)
            ≤ C * (N : ℝ) ^ ε * overlapError N (t - s) := sorry

end RieszChaos
end
end

-- module RieszChaos.ProofsB.DenseData.DexMain
section
section
set_option autoImplicit false
set_option relaxedAutoImplicit false
section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace RieszChaos.ProofsB
open RieszChaos
/-- **Dense data existence, by choice.** There is a choice of smooth fixed datums
`X u` for all `C_b^∞` profiles `u`. -/
theorem dense_data_exists (T : ℝ) (hT : 0 < T) : ∃ X : CbSmoothProfile → FixedDatumRaw,
    ∀ u, fixedDatumInitial (X u) = normalizedExpDensity u ∧ IsSmoothFixedDatum T (X u) := sorry

end RieszChaos.ProofsB
end
end
end

-- module RieszChaos.ProofsB.VarCor.VarCorDenseMain
section
section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace RieszChaos
open RieszChaos.ProofsB
/-- The random perturbation in `cor:dense` (TeX 2804-2807), with a distribution which does
not depend on the profile `u`. -/
def CorDensePerturbationLaw (T : ℝ) (k : ℕ → ℕ) (r : ℕ → ℝ) (D : Set ℝ)
    (X : CbSmoothProfile → FixedDatumRaw) (A : ℝ) : Prop :=
  ∀ V₀ : Set CbSmoothProfile, IsOpen V₀ → (0 : CbSmoothProfile) ∈ V₀ →
    ∃ V : Set CbSmoothProfile, IsOpen V ∧ (0 : CbSmoothProfile) ∈ V ∧ V ⊆ V₀ ∧
      (∀ u ∈ profileOA A, ∀ v ∈ V, u + v ∈ profileOA (A + 1)) ∧
      ∃ ν : Measure CbSmoothProfile, IsProbabilityMeasure ν ∧ (∀ᵐ v ∂ν, v ∈ V) ∧
        ∀ u ∈ profileOA A, ∀ᵐ v ∂ν, CorDenseSubsequenceProperty T k r D X (u + v)

theorem corollary_dense_law :
    ∀ A : ℝ, 0 < A → ∃ T_A : ℝ, 0 < T_A ∧
      ∀ (k : ℕ → ℕ) (r : ℕ → ℝ), (∀ N : ℕ, k N ≤ N) →
        Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1) →
        (∀ᶠ N : ℕ in atTop, 1 ≤ r N) →
        Tendsto (fun N : ℕ => r N / denseRN k N) atTop (𝓝 0) →
        ∀ (D : Set ℝ), IsDenseSubset D (Set.Ioc (0 : ℝ) T_A) → D.Countable →
          ∀ (X : CbSmoothProfile → FixedDatumRaw),
            (∀ u ∈ profileOA (A + 1), fixedDatumInitial (X u) = normalizedExpDensity u) →
            (∀ u ∈ profileOA (A + 1), IsSmoothFixedDatum T_A (X u)) →
              CorDenseDenseGdelta T_A k r D X A ∧ CorDensePerturbationLaw T_A k r D X A := sorry

end RieszChaos
end
end

-- module RieszChaos.ProofsB.DenseData.DenseLawData
section
section
open MeasureTheory Filter Topology Set
namespace RieszChaos
open RieszChaos.ProofsB
/-- `cor:dense` for the global solutions with initial densities `normalizedExpDensity u`, one law of the
perturbation for all `u`. The family `X` is chosen before the ranks, the radii and the set of times. -/
theorem corollary_dense_law_data :
    ∀ A : ℝ, 0 < A → ∃ T_A : ℝ, 0 < T_A ∧ ∃ X : CbSmoothProfile → FixedDatumRaw,
      (∀ u, fixedDatumInitial (X u) = normalizedExpDensity u ∧ IsSmoothFixedDatum T_A (X u)) ∧
      ∀ (k : ℕ → ℕ) (r : ℕ → ℝ), (∀ N : ℕ, k N ≤ N) →
        Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1) →
        (∀ᶠ N : ℕ in atTop, 1 ≤ r N) →
        Tendsto (fun N : ℕ => r N / denseRN k N) atTop (𝓝 0) →
        ∀ (D : Set ℝ), IsDenseSubset D (Set.Ioc (0 : ℝ) T_A) → D.Countable →
          CorDenseDenseGdelta T_A k r D X A ∧ CorDensePerturbationLaw T_A k r D X A := sorry

end RieszChaos
end
end

-- module RieszChaos.ProofsB.MaxwellLayer.MxwDefs
section
set_option autoImplicit false
section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal
namespace RieszChaos
/-- The assumptions of Section `sec:maxwell` (TeX 2157–2161), with the convention that `f_0` is a
probability density. -/
structure MaxwellProfile (β : ℝ) (ρ₀ : Pos → ℝ) (T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hT : 0 < T
  hβ : 0 < β
  density_pos : ∀ x, 0 < ρ₀ x
  /-- The positive order derivatives of `log ρ₀` have polynomial growth. -/
  log_density : ∀ n : ℕ, 0 < n → ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : Pos,
    ‖iteratedFDeriv ℝ n (fun y => Real.log (ρ₀ y)) x‖ ≤ C * (1 + ‖x‖) ^ k
  initial : ∀ x v : Pos, f 0 (x, v) =
    ρ₀ x * (β / (2 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖v‖ ^ 2 / 2)
  classical : IsClassicalVlasovOnInterval 2 T f
  schwartz : UniformSchwartz T f
  initial_mass_one : (∫ z : Phase, f 0 z) = 1

namespace ProofsB.Mxw
end ProofsB.Mxw
end RieszChaos
end
end

-- module RieszChaos.ProofsB.VarConc.VarConcDefs
section
section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction
namespace RieszChaos
/-- The empirical mean of a test function. -/
noncomputable def concMean {N : ℕ} (φ : Phase →ᵇ ℝ) (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, φ (Z i)

/-- `w_λ(s,t)` of TeX 2240-2244: the infimum of the radii of the intervals which contain
the empirical mean with probability at least `1 - lam` under `(S_{t-s})_# G_s`. -/
noncomputable def concWidth {N : ℕ} (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ)
    (φ : Phase →ᵇ ℝ) (lam s t : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ c : ℝ,
    1 - lam ≤ (particleLaw S (f s) (t - s)).real {Z | |concMean φ Z - c| ≤ r}}

/-- The sufficient condition of TeX 2244-2249. -/
def ConcCondition (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∀ φ : Phase →ᵇ ℝ, ‖φ‖ ≤ 1 → ∀ lam ∈ Ioo (0 : ℝ) (1 / 4), ∃ γ : ℝ, coulombOmega < γ ∧
    Tendsto (fun N : ℕ => ENNReal.ofReal ((N : ℝ) ^ γ) *
      ⨆ t ∈ Icc (0 : ℝ) T, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (concWidth (S N) f φ lam s t))
      atTop (𝓝 0)

end RieszChaos
end
end

-- module RieszChaos.ProofsB.VarCor.VarCorFixed
section
section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace RieszChaos.ProofsB
end RieszChaos.ProofsB
namespace RieszChaos
/-- TeX 2511-2512: for the data of `eq:fixed` the distance in total variation tends to one,
uniformly on `[T/2, T]`; both assertions hold for the same datum. -/
theorem fixed_finite_tv (M : ℕ) (hM : 6 ≤ M) (P : ℝ) (hP : 1 ≤ P) :
    ∃ (T C : ℝ) (x : FixedDatumRaw), 0 < C ∧ IsFiniteFixedDatum M T x ∧
      ∀ choice : FixedQChoice,
        (∀ᶠ N : ℕ in atTop, fixedEventSupProbability T N choice (fixedDatumFlows x N)
          (fixedDatumProfile x) (P * Real.log N) ≤ C * (N : ℝ) ^ (-P)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (T / 2) T,
          1 - ε ≤ tvDistPaper (particleLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) t)
            (fixedReferenceLaw choice (fixedDatumProfile x) N t) := sorry

end RieszChaos
end
end

-- module RieszChaos.ProofsB.VarCor.VarCorPath
section
section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace RieszChaos.ProofsB
end RieszChaos.ProofsB
namespace RieszChaos
/-- TeX 2316-2317: the path maximum tends to zero in probability only if `t_N log N → 0`. -/
theorem pathloss_maximum_necessary {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (W : Phase → ℝ) (ref : PathLossReference)
    (href : ref = .gaussian ∨ ∃ M, 0 < M ∧ IsReferenceMixtureDensity W M)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N))
    (tSeq : ℕ → ℝ) (ht : ∀ N, 0 < tSeq N) (ht0 : Tendsto tSeq atTop (𝓝 0))
    (hmax : ∀ u : ℝ, 0 < u → Tendsto (fun N : ℕ => (initialProductLaw (f 0) N).real
      {Z0 : Config N | u < pathLogMaximum (S N) f W ref (tSeq N) Z0}) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => tSeq N * Real.log N) atTop (𝓝 0) := sorry

/-- TeX 2317-2319: the same necessary condition for the convergence of the full laws in total
variation, provided `V_N(t_N) = o_P(log N)`. -/
theorem pathloss_tv_necessary {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (W : Phase → ℝ) (ref : PathLossReference)
    (href : ref = .gaussian ∨ ∃ M, 0 < M ∧ IsReferenceMixtureDensity W M)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N))
    (tSeq : ℕ → ℝ) (ht : ∀ N, 0 < tSeq N) (ht0 : Tendsto tSeq atTop (𝓝 0))
    (hV : ∀ γ : ℝ, 0 < γ → Tendsto (fun N : ℕ => (initialProductLaw (f 0) N).real
      {Z0 : Config N | γ * Real.log N < pathVN (S N) f W ref (tSeq N) Z0}) atTop (𝓝 0))
    (hTV : Tendsto (fun N : ℕ => tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
      (referenceLaw f W N ref (tSeq N))) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => tSeq N * Real.log N) atTop (𝓝 0) := sorry

end RieszChaos
end
end

-- module RieszChaos.Soft.FractionTV
section
section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
namespace RieszChaos
/-- The main normal term `2 Φ((k/N) √(ℓ_N β(t)/2)) - 1` of `eq:softTV`
(TeX 3030–3031). -/
noncomputable def softTVMainTerm (σ : ℝ) (β : ℝ → ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  2 * RieszChaos.Concentration.standardNormalCDF
      (((k : ℝ) / (N : ℝ)) * Real.sqrt (softLogScale σ N * β t / 2)) - 1

/-- The pointwise `eq:softTV` error: absolute difference between the
marginal total-variation distance and `softTVMainTerm`. -/
noncomputable def softTVError (σ : ℝ) (β : ℝ → ℝ) {N : ℕ}
    (S : ℝ → Config N → Config N) (fin : Phase → ℝ)
    (fd : ℝ → Phase → ℝ) (t : ℝ) (k : ℕ) (hk : k ≤ N) : ℝ :=
  |tvDistPaper (marginalLaw S fin t k hk) (productLaw fd t k) -
    softTVMainTerm σ β N k t|

/-- The uniform `o(1)` assertion of `eq:softTV` (TeX 3029–3033): for every
`ε > 0`, eventually in `N`, for every `t ∈ [0,T]` and every `k` with
`1 ≤ k ≤ N`, the `eq:softTV` error is at most `ε`. -/
def SoftUniformTVFormula (σ : ℝ) (β : ℝ → ℝ) (T : ℝ)
    (fin : Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ softTimeInterval T,
    ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k → softTVError σ β (S N) fin (fd N) t k hk ≤ ε

end RieszChaos
end
end

-- module RieszChaos.Soft.Conclusion
section
section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace RieszChaos
/-- The joint process-limit conclusion of Theorem 19 for fixed `T, M`, flow
family `S` and independent Brownian model `L`.  Both processes are paired in
the product space `C([0,T],ℝ) × C([0,M],ℝ)`; their laws are taken under the
initial product law `f_0^{⊗N}`. -/
noncomputable def SoftProcessLimitConclusion {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (T M : ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N))
    (L : SoftGaussianLimit (softBeta f) (softKappa f) T M) : Prop :=
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  letI : ∀ N : ℕ, IsProbabilityMeasure (initialProductLaw (f 0) N) :=
    fun N => softInitialProductLaw_isProbability h N
  TendstoInDistribution
    (fun (N : ℕ) (Z : Config N) => softJointPathWithin h (S N) (hS N) Z)
    atTop
    (fun ω => softGaussianPair L ω)
    (fun N : ℕ => initialProductLaw (f 0) N)
    L.μ

/-- The full conclusion of Theorem 19 at a fixed time horizon `T`: the
joint process limits for every `M > 0`, every regularised flow family and
every independent Brownian model, together with the uniform fraction-TV
formula `eq:softTV`. -/
noncomputable def SoftTheoremConclusion {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (T : ℝ) : Prop :=
  (∀ (M : ℝ), 0 < M →
    ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
      (hS : ∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
      ∀ (L : SoftGaussianLimit (softBeta f) (softKappa f) T M),
        SoftProcessLimitConclusion h T M S hS L) ∧
  (∀ (S : (N : ℕ) → ℝ → Config N → Config N),
      (hS : ∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
      SoftUniformTVFormula σ (softBeta f) T (f 0) fd S)

end RieszChaos
end
end

-- module RieszChaos.Soft.TheoremSoft
section
section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace RieszChaos
/-- **Theorem 19 (`theo:soft`), TeX 3020–3039.**  Under the regularised
setup of TeX 2986–3018, `0 < σ < 1/3`, `0 < T0` and a smooth cutoff `χ`,
there is `T ∈ (0,T0]`, chosen from `σ`, `T0`, `χ` and the explicit profile
bounds `B` alone (before the limiting profile `f` and the regularised
family `fd`), such that for every fixed `M > 0` the joint Gaussian limits
of `(Λ_{N,t} - ℓ_N β(t))/√ℓ_N` and `Λ_{N,u/ℓ_N}` hold in
`C([0,T],ℝ) × C([0,M],ℝ)` with independent standard Brownian motions, and
the uniform total-variation formula `eq:softTV` holds. -/
theorem theorem_soft :
    ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds),
      0 < σ → σ < 1 / 3 → 0 < T0 → SmoothCutoff χ →
        ∃ T : ℝ, 0 < T ∧ T ≤ T0 ∧
          ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
            (h : SoftSetup σ T0 χ B f fd),
            SoftTheoremConclusion h T := sorry

end RieszChaos
end
end

-- module RieszChaos.ProofsB.VarCor.VarCorSoft
section
section
open MeasureTheory Filter Set Topology
namespace RieszChaos.ProofsB
end RieszChaos.ProofsB
namespace RieszChaos
/-- TeX 3043-3045: on `[0,T]` the full law approaches the product if and only if `t ℓ → 0`. -/
theorem soft_full_law_iff :
    ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds),
      0 < σ → σ < 1 / 3 → 0 < T0 → SmoothCutoff χ → ∃ T : ℝ, 0 < T ∧ T ≤ T0 ∧
        ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ) (h : SoftSetup σ T0 χ B f fd)
          (S : (N : ℕ) → ℝ → Config N → Config N),
          (∀ N, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
          SoftTheoremConclusion h T ∧
          (∀ tSeq : ℕ → ℝ, (∀ N, tSeq N ∈ Icc (0 : ℝ) T) →
            (Tendsto (fun N => tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
                (productLaw (fd N) (tSeq N) N)) atTop (𝓝 0) ↔
              Tendsto (fun N : ℕ => tSeq N * Real.log N) atTop (𝓝 0))) ∧
          -- the transition at a fixed positive time, for `k ≤ N` of order `N / √(log N)`
          ∀ t ∈ Ioc (0 : ℝ) T, ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N), (∀ᶠ N in atTop, 1 ≤ k N) →
            ((Tendsto (fun N => tvDistPaper (marginalLaw (S N) (f 0) t (k N) (hk N))
                (productLaw (fd N) t (k N))) atTop (𝓝 0) ↔
              Tendsto (fun N : ℕ => (k N : ℝ) * Real.sqrt (Real.log N) / N) atTop (𝓝 0)) ∧
            (Tendsto (fun N => tvDistPaper (marginalLaw (S N) (f 0) t (k N) (hk N))
                (productLaw (fd N) t (k N))) atTop (𝓝 1) ↔
              Tendsto (fun N : ℕ => (k N : ℝ) * Real.sqrt (Real.log N) / N) atTop atTop)) := sorry

end RieszChaos
end
end

-- module RieszChaos.Variants.Concentration
section
section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction
namespace RieszChaos
/-- Concentration of the empirical means under the particle law, uniformly in time. -/
theorem concentration_criterion {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N))
    (hc : ConcCondition T f S) :
    ∀ φ : Phase →ᵇ ℝ, ‖φ‖ ≤ 1 → ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T, (particleLaw (S N) (f 0) t).real
        {Z | δ < |concMean φ Z - ∫ z, φ z ∂vlasovMeasure f t|} ≤ ε := sorry

/-- Weak convergence of all fixed marginals, uniformly in time for each test function. -/
theorem concentration_weak_chaos {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N))
    (hc : ConcCondition T f S) :
    ∀ (k : ℕ) (Ψ : Config k →ᵇ ℝ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hk : k ≤ N), ∀ t ∈ Icc (0 : ℝ) T,
        |(∫ Z, Ψ Z ∂marginalLaw (S N) (f 0) t k hk) - ∫ Z, Ψ Z ∂productLaw f t k| ≤ ε := sorry

end RieszChaos
end
end

-- module RieszChaos.Variants.ZeroDensityObjects
section
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace
namespace RieszChaos
/-- The flat-profile error in `eq:TV`. -/
noncomputable def zeroTVError {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact |tvDistPaper (marginalLaw S (f 0) t k hk) (productLaw f t k) -
    covarianceDistance B
      (centredCovariance D k hk t ht)
      (isCovarianceOperator_scaledSigma D k hk t ht)|

/-- The flat-profile error at a time in `[0,T]`. -/
noncomputable def zeroProcessTVError {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    {t : ℝ} (ht : t ∈ processTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact zeroTVError D B S t
    (mem_profileTimeInterval_of_mem_processTimeInterval ht) k hk

/-- The literal uniform error in the flat-profile `eq:TV`. -/
noncomputable def zeroTVSupremum {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (S : (N : ℕ) → ℝ → Config N → Config N) (N : ℕ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact sSup (Set.range (fun q : (processTimeInterval T) ×
      {k : ℕ // 1 ≤ k ∧ k ≤ N} =>
    zeroProcessTVError D B (S N) q.1.2 q.2.1 q.2.2.2))

/-- The subcritical TV formula as a reusable proposition. -/
def ZeroTVFormula {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  Tendsto (zeroTVSupremum D B S) atTop (𝓝 0)

/-- Mutual contiguity as a reusable proposition. -/
def ZeroMutualContiguity (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∀ (t : ℕ → ℝ), (∀ N, t N ∈ processTimeInterval T) →
    ∀ (A : (N : ℕ) → Set (Config N)), (∀ N, MeasurableSet (A N)) →
      (Tendsto (fun N : ℕ =>
        (particleLaw (S N) (f 0) (t N)).real (A N)) atTop (𝓝 0) ↔
      Tendsto (fun N : ℕ => (productLaw f (t N) N).real (A N)) atTop (𝓝 0))

/-- The empirical-only continuous path uses the same collision-safe field
component as `theo:process`. -/
noncomputable def zeroEmpiricalPath {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hT : 0 < T) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow α S)
    {m : ℕ} (φ : Fin m → ProcessTest f T) (Z : Config N) :
    C(processTimeInterval T, Fin m → ℝ) :=
  processFieldPath hT D S hS φ Z

/-- The empirical-only Gaussian value at time `t`. -/
noncomputable def zeroEmpiricalLimitAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    {m : ℕ} (φ : Fin m → ProcessTest f T) (ω : W.Ω)
    (t : processTimeInterval T) : Fin m → ℝ := by
  letI : MeasurableSpace W.Ω := W.mΩ
  exact fun k : Fin m => W.W (adjointTestClass D (φ k) t.1) ω

/-- A continuous modification of the empirical-only Gaussian path. -/
structure ZeroEmpiricalLimitModel {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    {m : ℕ} (φ : Fin m → ProcessTest f T) where
  path : W.Ω → C(processTimeInterval T, Fin m → ℝ)
  measurable : letI : MeasurableSpace W.Ω := W.mΩ; Measurable path
  ae_eq : letI : MeasurableSpace W.Ω := W.mΩ
    ∀ t : processTimeInterval T, ∀ᵐ ω ∂W.μ,
      path ω t = zeroEmpiricalLimitAt D W φ ω t

/-- The empirical limiting path-valued random variable determined by an
arbitrary continuous modification `L`. -/
noncomputable def zeroEmpiricalLimitPath {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (L : ZeroEmpiricalLimitModel D W φ) (ω : W.Ω) :
    C(processTimeInterval T, Fin m → ℝ) :=
  L.path ω

/-- The empirical-field conclusions of `theo:process` for flat profiles,
with no likelihood component. -/
def ZeroEmpiricalConclusion {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) : Prop :=
  letI : MeasurableSpace W.Ω := W.mΩ
  haveI : IsProbabilityMeasure W.μ := W.prob
  letI : ∀ N : ℕ, IsProbabilityMeasure (initialProductLaw (f 0) N) :=
    fun N => isProbabilityMeasure_initialProductLaw_of_flat hf N
  TendstoInDistribution
      (fun (N : ℕ) (Z : Config N) => zeroEmpiricalPath hf.hT D (S N) (hS N) φ Z)
      atTop (fun ω => zeroEmpiricalLimitPath D W φ L ω)
      (fun N => initialProductLaw (f 0) N) W.μ ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun N : ℕ => initialProductLaw (f 0) N
        {Z : Config N | ∃ t ∈ processTimeInterval T, ∃ k : Fin m,
          ε < |processResidualValue D (S N) (φ k) (ψ k) t Z|})
      atTop (𝓝 0)

/-- `eq:overlap` at `α = 2`, as a reusable proposition. -/
def ZeroOverlapEstimate (T : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ) (S : ℝ → Config N → Config N),
      IsRieszParticleFlow 2 S →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t N) ≤
          C * (N : ℝ) ^ ε * overlapError N (t - s)

/-- The three subcritical conclusions packaged together. -/
def ZeroSubcriticalConclusion {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) : Prop :=
  ZeroTVFormula D B S ∧ ZeroMutualContiguity T f S ∧
    ZeroEmpiricalConclusion hf S hS φ D W L ψ

end RieszChaos
end
end

-- module RieszChaos.Variants.MaxwellLayer
section
set_option autoImplicit false
section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace RieszChaos
/-- The general-symbol part of `lem:micro` for a flat profile, whose score may be unbounded. The
kernel is centred separately in its two variables. -/
theorem micro_symbol_flat {T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile 2 T f)
    (a : ℝ → Phase → Pos) (ha : UniformPolynomialSymbolBounds T a)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N)) :
    ∃ P : (N : ℕ) → ConfigObservable N,
      (∀ N, Measurable (Function.uncurry (P N))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Icc (0 : ℝ) T → ∀ Z : Config N, |P N s Z| ≤ C) ∧
      (∀ N s, s ∈ Icc (0 : ℝ) T → MicroIntegrable T f (S N) (P N)
        (fun s => separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)) s) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) T,
        microCoulombError T f (S N) (P N)
          (fun s => separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)) s ≤
            C * (N : ℝ) ^ ε := sorry

/-- `eq:maxwell`, TeX 2162–2166: the distance of the particle law to the product law in the initial
layer, uniformly in the particle flow and in time. -/
theorem maxwell_layer {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (hf : MaxwellProfile β ρ₀ T f) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ t ∈ Icc (0 : ℝ) T,
          tvDistPaper (particleLaw S (f 0) t) (productLaw f t N) ≤
            C * (N : ℝ) ^ ε * ((N : ℝ) ^ (-coulombOmega) + Real.sqrt t +
              t ^ 3 * (N : ℝ) ^ coulombOmega) := sorry

/-- Convergence up to the time `N^(-γ)` for every `γ > ω/3`, TeX 2167–2168. -/
theorem maxwell_layer_convergence {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (hf : MaxwellProfile β ρ₀ T f)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N)) {γ : ℝ}
    (hγ : coulombOmega / 3 < γ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) (min T ((N : ℝ) ^ (-γ))),
      tvDistPaper (particleLaw (S N) (f 0) t) (productLaw f t N) ≤ ε := sorry

end RieszChaos
end
end

-- module RieszChaos.Variants.ZeroDensity
section
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace
namespace RieszChaos
/-- The flat-profile `eq:TV` (TeX 2051–2053). -/
theorem corollary_zero_tv {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure) :
    ZeroTVFormula D B S := sorry

/-- Mutual contiguity for flat profiles (TeX 2051–2053). -/
theorem corollary_zero_contiguity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) : ZeroMutualContiguity T f S := sorry

/-- The empirical-field part of `cor:zero` (TeX 2051–2053). -/
theorem corollary_zero_process {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) :
    ZeroEmpiricalConclusion hf S hS φ D W L ψ := sorry

/-- The Coulomb overlap estimate for flat profiles (TeX 2053–2054). -/
theorem corollary_zero_overlap {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile 2 T f) : ZeroOverlapEstimate T f := sorry

/-- The subcritical form of `cor:zero`. -/
theorem corollary_zero_subcritical {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) :
    ZeroSubcriticalConclusion hf S hS φ D B W L ψ := sorry

/-- Corollary 11 (`cor:zero`) of `Coulomb-subcritical-rev1.tex`.
For either `α ≤ maxSubcriticalAlpha` or `α = 2`, the corresponding
subcritical conclusions or Coulomb overlap estimate hold.  There is no
likelihood or strict-distance assertion. -/
theorem corollary_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (_hαrange : α ≤ maxSubcriticalAlpha ∨ α = 2)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) :
    ((hαmax : α ≤ maxSubcriticalAlpha) →
        ZeroSubcriticalConclusion hf S hS φ D B W L ψ) ∧
      (α = 2 → ZeroOverlapEstimate T f) := sorry

end RieszChaos
end
end


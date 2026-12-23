module

public import VPFPChaos.Setting.MainStatement
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Secondary statements: repulsion, sharper i.i.d. bounds, pair occupation, and the range `k = o(N^{1/3})`

The statements of the paper's remarks and of the companion note `VPFP-occupation.tex`, in the
style of `MainStatement.lean`. Each one is a `def … : Prop`; none is proved here.

* `RepulsionNoExplosionPart` (paper `VPFP-rev1.tex` L142-150 and L1026-1035): for the repulsive
  sign `ε = 1`, every start `z0` in the collision-free set, and almost every noise, the particle
  solution exists for all times (`lifetime = ⊤`), so `ξ_N = ∞` a.s.
* `RepulsiveIIDBoundClaim` (paper L739-748, `rem:rep`): for `ε = 1` the bound `eq:claim` holds with
  `1/log N` replaced by `N^{-1/5}` in both estimates, with the same `T, C` structure as part (b).
* `PathBoundPart`, `OccupationPart`, `EntropyRangePart`, `OccupationClaim` (companion note
  `VPFP-occupation.tex`, L42-55, L166-190): the path bound with the rate `√(k/N^{1/3})` for i.i.d.
  data, the pair occupation bound `E ∫_0^{T∧ζ} r^{-4} 1_{b ≤ r < D} dt ≲ b^{-1}` with
  `b = N^{-2/3}`, `D = N^{-3/8}`, and the range `k = o(N^{1/3})` for symmetric initial laws of bounded
  entropy.

Readings and deviations:
* `ζ` is the earliest stop of section 3 of the paper (L345-364). It satisfies `ζ ≤ ξ_N` and depends on
  the initial data, on the noise and on an independent exponential variable. `OccupationPart` asserts
  that there is such a time with `P(ζ ≤ T) ≤ C q_N` and the occupation bound; it does not
  say which stops define it. Here `q_N` is `failureRate`: `1/log N` for attraction and `N^{-1/5}` for
  repulsion (L53-55 of the note).
* In the path bound, `P(ζ ≤ T)` is replaced by its bound `q_N`, as in L53-55 of the note.
* The distance of a pair is the distance to the periods, `Metric.infDist (x - y) periods`: this is
  `|x - y|` on `ℝ³` and the distance of the torus on `𝕋³`.
* The bound `sup_t E m(t) ≲ N² b²` (L171) concerns an auxiliary count of the proof and is not stated.
* The repulsive sign is `ε = 1` (paper L77).

Main declarations: `RepulsionNoExplosionPart`, `RepulsiveIIDBoundPart`, `RepulsiveIIDBoundClaim`,
`failureRate`, `PathBoundPart`, `pairOccupation`, `OccupationPart`, `EntropyRangePart`,
`OccupationClaim`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Asymptotics
open scoped NNReal ENNReal

/-- **Part (a): no explosion for repulsion** (paper L142-150: "For repulsion `ξ_N = ∞` almost
surely"; L1026-1035: "Starting at any point of `𝒪` ... Hence `ξ_N = ∞` almost surely").

For `ε = 1`, every `N`, every start `z0` in the collision-free set `𝒪`, and every Wiener measure
`W` (C3), the pathwise solution of the particle system exists for all times for almost every noise
`w ∼ W^{⊗N}`, that is `lifetime I w z0 = ⊤`. The default value of `lifetime` (the supremum over an
empty family is `0`) is never used for this conclusion: `⊤` is only reached by solutions on every
`[0,T]`. -/
def RepulsionNoExplosionPart : Prop :=
  ∀ I : Interaction, I.ε = 1 → ∀ (N : ℕ) (z0 : Config N), z0 ∈ collisionFree I.geom N →
    ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
      ∀ᵐ w ∂(Measure.pi fun _ : Fin N => W), lifetime I w z0 = ⊤

/-- **Part (b) for repulsion** (paper L739-748, `rem:rep`: "For repulsion one can replace `1/log N`
in `eq:claim` by `N^{-1/5}`").

The statement of `eq:claim` (part (b) of `MainStatement.lean`), with `1/log N` replaced by
`N^{-1/5}` in both the probability bound and the total variation bound. Hypotheses and
quantifiers are those of `IIDBoundPart`: every probability solution `f` with bounded field, every
Wiener measure `W`, every `N ≥ 3` and `1 ≤ k ≤ N`. The hypothesis `ε = 1` is put in
`RepulsiveIIDBoundClaim`. -/
def RepulsiveIIDBoundPart (I : Interaction) (T : ℝ≥0) (C : ℝ) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
  ∀ (N : ℕ), 3 ≤ N → ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
    particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W
        {ω | ∀ i : Fin N, ω i = Sum.inr ()} ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 5 : ℝ))) ∧
    tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T fIn (canonicalField I f) W)
      ≤ C * ((N : ℝ) ^ (-(1 / 5 : ℝ)) + Real.sqrt k * (N : ℝ) ^ (-(4 / 25 : ℝ)))

/-- The repulsive sharpening of the i.i.d. bound, with the same structure as
`MainStatement`'s `VPFPMainStatement`: for every interaction with `ε = 1`, `α > 0`, `Mα`, `Λ`,
there are `T > 0` and `C > 0`, chosen before the initial density, such that
`RepulsiveIIDBoundPart` holds for every `f_in` in the class `IsInitialDensity`. -/
def RepulsiveIIDBoundClaim : Prop :=
  ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → I.ε = 1 →
    ∃ (T : ℝ≥0) (C : ℝ), 0 < T ∧ 0 < C ∧
      ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn → RepulsiveIIDBoundPart I T C fIn

/-- The bound of `P(ζ ≤ T)` without its constant (companion note L53-55): `N^{-1/5}` for repulsion,
`1/log N` for attraction. -/
noncomputable def failureRate (I : Interaction) (N : ℕ) : ℝ :=
  if I.ε = 1 then (N : ℝ) ^ (-(1 / 5 : ℝ)) else 1 / Real.log N

/-- **The path bound** (companion note, L48-55: "For independent, identically distributed initial
data the resulting path bound is `‖P_N^{(k)} - P^{⊗k}‖_TV ≲ P(ζ ≤ T) + √(k/N^{1/3})`", with
`P(ζ ≤ T) ≲ 1/log N` for attraction and `≲ N^{-1/5}` for repulsion). -/
def PathBoundPart (I : Interaction) (T : ℝ≥0) (C : ℝ) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
  ∀ (N : ℕ), 3 ≤ N → ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
    tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T fIn (canonicalField I f) W)
      ≤ C * (failureRate I N + Real.sqrt ((k : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)))

open Classical in
/-- The pair occupation `∫_0^{T ∧ ζ} r^{-4} 1_{b ≤ r < D} dt ∈ [0,∞]` of the particles `i, j`, for
the initial configuration `z0`, the noise `w` and a time `ζ`. Here `r` is the distance of the two
positions (modulo the periods). The integrand is `0` for `t ≥ lifetime`; since `ζ ≤ lifetime` in
`OccupationPart`, this default is not used. -/
noncomputable def pairOccupation (I : Interaction) (T : ℝ≥0) {N : ℕ} (b D : ℝ) (i j : Fin N)
    (z0 : Config N) (w : Fin N → C(ℝ≥0, Pos)) (ζ : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t < ζ},
    if h : (t.toNNReal : ℝ≥0∞) < lifetime I w z0 then
      let r : ℝ := Metric.infDist ((solOf I h t i).1 - (solOf I h t j).1) I.geom.periods
      if b ≤ r ∧ r < D then ENNReal.ofReal (r ^ (-4 : ℤ)) else 0
    else 0

/-- **The pair occupation bound** (companion note, L172-176: "`E ∫_0^{T∧ζ} r^{-4}
1_{b ≤ r < D} dt ≲ b^{-1}`", with `b = N^{-2/3}` and `D = N^{-3/8}`, L45-46).

For i.i.d. initial data, every Wiener measure `W` and every `N ≥ 3` there is a measurable time `ζ` of
the initial data, the noise and an independent exponential variable of mean one, with `ζ ≤ ξ_N`,
`P(ζ ≤ T) ≤ C q_N` (`failureRate`), and for every pair `i ≠ j` the expected occupation up to
`T ∧ ζ` is at most `C / b`. -/
def OccupationPart (I : Interaction) (T : ℝ≥0) (C : ℝ) (fIn : Phase → ℝ) : Prop :=
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W → ∀ N : ℕ, 3 ≤ N →
    ∃ ζ : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → ℝ≥0∞, Measurable ζ ∧
      (∀ ω, ζ ω ≤ lifetime I ω.1.2 ω.1.1) ∧
      (((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
          (ProbabilityTheory.expMeasure 1)) {ω | ζ ω ≤ (T : ℝ≥0∞)}
        ≤ ENNReal.ofReal (C * failureRate I N) ∧
      ∀ i j : Fin N, i ≠ j →
        ∫⁻ ω, pairOccupation I T ((N : ℝ) ^ (-(2 / 3 : ℝ))) ((N : ℝ) ^ (-(3 / 8 : ℝ))) i j
            ω.1.1 ω.1.2 (ζ ω)
          ∂(((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
            (ProbabilityTheory.expMeasure 1))
        ≤ ENNReal.ofReal (C * (N : ℝ) ^ (2 / 3 : ℝ))

/-- **The range `k = o(N^{1/3})`** (companion note, L187-190: "The same block transfer
for symmetric initial laws of bounded total relative entropy applies whenever `k = o(N^{1/3})`").

For every solution `f` with bounded field, every Wiener measure `W`, every family of symmetric
probability initial laws `μ_N` with bounded entropy (`HasBoundedEntropy`, C5), and every
`k = k(N)` with `k N ≤ N` and `k = o(N^{1/3})`, the total variation between the `k`-marginal of the
particle law and `P^{⊗k}` tends to `0`. This is `EntropyCasePart` with `8/25` replaced by `1/3`. -/
def EntropyRangePart (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
  ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N : ℕ, IsProbabilityMeasure (μ N)) →
    (∀ N : ℕ, IsSymmetric (μ N)) → HasBoundedEntropy fIn μ →
  ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
    (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (1 / 3 : ℝ)) →
    Tendsto (fun N : ℕ => tvDist (firstMarginal (hk N) (particleLaw I T (μ N) W))
        (Measure.pi fun _ : Fin (k N) => onePathLawCem I T fIn (canonicalField I f) W))
      atTop (𝓝 0)

/-- The companion note's claims with the same `T, C` structure as `VPFPMainStatement`: for every
interaction, `α > 0`, `Mα`, `Λ`, there are `T > 0` and `C > 0`, chosen before the initial density,
such that for every `f_in` in the class `IsInitialDensity` the path bound, the pair occupation
bound and the range `k = o(N^{1/3})` hold. -/
def OccupationClaim : Prop :=
  ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α →
    ∃ (T : ℝ≥0) (C : ℝ), 0 < T ∧ 0 < C ∧
      ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
        PathBoundPart I T C fIn ∧ OccupationPart I T C fIn ∧ EntropyRangePart I T fIn

end VPFPChaos

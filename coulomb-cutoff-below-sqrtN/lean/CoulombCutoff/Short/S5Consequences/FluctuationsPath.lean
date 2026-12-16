module

public import CoulombCutoff.Short.S5Consequences.Fluctuations
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Remark 7, path space: convergence in `C([0,T], H^{-r}(ℝ⁶))` (statement only)

States the last sentence of Remark 7 of rev4 (L829-831, R4.5.3): "For convergence in
`C([0,T], H^{-r}(ℝ⁶))`, `r > 3`, see [Rev3, Section 7]."

Deviation D13: the paper only cites this from rev3 §7 (Theorem 4, `theo:fluct`); here it is the
`Prop`-valued definition `FluctuationPathLimit`, **proved in Stage B** (nodes B.1.5, B.7.x,
B.I7.7; `fluct_holds`). No theorem is stated in Stage A.
Lean form: `H^{-r}(ℝ⁶)` is realised on the Fourier side as the weighted space
`L²(ℂ; (1 + |ξ|²)^{-r} dξ)` (`HNeg r`; `r > 3` makes the weight integrable, so `𝒵_N(t)`, whose
Fourier transform is bounded, lies in it); `fluctFourier` is the Fourier transform of
`𝒵_N(t)`; `fluctPath` is the path `t ↦ 𝒵_N(t)` in `C([0,T], HNeg r)` (with the junk value `0`
off the event, of probability one, where it is a continuous `L²` path).
The statement: for every `r > 3` the laws of the paths converge weakly to the law of a centred
Gaussian random element of `C([0,T], HNeg r)`.
Differs from the paper / RECOMMENDED for Stage B: the identification of the covariance of the
limit (the paper: through the adjoint solutions `b`, as in `FluctuationStatement`) is not
written here, since it needs the pairing of `HNeg r` with test functions (Fourier
transform of `φ` on `Phase`); Stage B should add it to this `Prop`, or replace it by rev3
Theorem 4 (B.1.5). Until then this `Prop` states only existence of a centred Gaussian limit.

Main declarations: `hNegWeight`, `HNeg`, `fluctFourier`, `fluctElement`, `fluctPath`,
`FluctuationPathLimit`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Filter Topology

/-- `|ξ|² = |ξ_x|² + |ξ_v|²` on phase space. -/
noncomputable def phaseNormSq (ξ : Phase) : ℝ := ‖ξ.1‖ ^ 2 + ‖ξ.2‖ ^ 2

/-- The weight `(1 + |ξ|²)^{-r} dξ` of the Fourier side of `H^{-r}(ℝ⁶)` (A.S5.11 path part). -/
noncomputable def hNegWeight (r : ℝ) : Measure Phase :=
  volume.withDensity (fun ξ => ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)))

/-- `H^{-r}(ℝ⁶)` on the Fourier side: `L²(ℂ; (1 + |ξ|²)^{-r} dξ)`. -/
abbrev HNeg (r : ℝ) : Type := Lp ℂ 2 (hNegWeight r)

/-- Fourier transform of `𝒵_N(t) = N^{-1/2} ∑_i (δ_{z_i} - μ_t)`:
`ξ ↦ N^{-1/2} ∑_i (e^{-i⟨ξ, z_i⟩} - ∫ e^{-i⟨ξ, z⟩} dμ_t)`, `⟨ξ, z⟩ = ξ_x·z_x + ξ_v·z_v`. -/
noncomputable def fluctFourier (f : ℝ → Phase → ℝ) {N : ℕ} (t : ℝ) (Z : Config N) (ξ : Phase) : ℂ :=
  ((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * ∑ i,
    (Complex.exp (-(Complex.I * (inner ℝ ξ.1 (Z i).1 + inner ℝ ξ.2 (Z i).2 : ℝ))) -
      ∫ z, Complex.exp (-(Complex.I * (inner ℝ ξ.1 z.1 + inner ℝ ξ.2 z.2 : ℝ)))
        ∂(vlasovMeasure f t))

/-- `𝒵_N(t)` as an element of `H^{-r}` (junk value `0` if `fluctFourier` is not in `L²`; it
always is for `r > 3`). -/
noncomputable def fluctElement (r : ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (t : ℝ) (Z : Config N) :
    HNeg r :=
  open scoped Classical in
  if h : MemLp (fluctFourier f t Z) 2 (hNegWeight r) then h.toLp _ else 0

/-- The path `t ↦ 𝒵_N(t)` in `C([0,T], H^{-r})` for the configuration `Z₀` at time `0` (junk
value `0` if `t ↦ 𝒵_N(t)` is not continuous, which does not happen). -/
noncomputable def fluctPath (r T : ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (Φ : ℝ → Config N → Config N)
    (Z₀ : Config N) : C(Set.Icc (0 : ℝ) T, HNeg r) :=
  open scoped Classical in
  if h : Continuous (fun t : Set.Icc (0 : ℝ) T => fluctElement r f (t : ℝ) (Φ t Z₀)) then
    ⟨_, h⟩ else 0

/-- The Borel `σ`-algebra on `C([0,T], H^{-r})` (Mathlib has no instance; A.S5.11 path part). -/
noncomputable instance (r T : ℝ) : MeasurableSpace C(Set.Icc (0 : ℝ) T, HNeg r) := borel _

/-- **Remark 7, last sentence** (rev4 L829-831; R4.5.3): for `r > 3` the paths
`t ↦ 𝒵_N(t)` converge in law in `C([0,T], H^{-r}(ℝ⁶))` to a centred Gaussian random element.
Proved in Stage B (D13; B.1.5, rev3 Theorem 4); the covariance identification is missing here
(see the module docstring). -/
def FluctuationPathLimit : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∀ r : ℝ, 3 < r →
    ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ Φ : (N : ℕ) → ℝ → Config N → Config N,
        (∀ N : ℕ, 2 ≤ N → IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) (Φ N)) →
        ∃ ν : Measure C(Set.Icc (0 : ℝ) T, HNeg r), IsProbabilityMeasure ν ∧ IsGaussian ν ∧
          (∫ x : C(Set.Icc (0 : ℝ) T, HNeg r), x ∂ν = 0) ∧
          ∀ g : BoundedContinuousFunction C(Set.Icc (0 : ℝ) T, HNeg r) ℝ,
            Tendsto (fun N : ℕ => ∫ Z₀, g (fluctPath r T f (Φ N) Z₀) ∂(initialLaw fin N))
              atTop (𝓝 (∫ x, g x ∂ν))

end CoulombCutoff

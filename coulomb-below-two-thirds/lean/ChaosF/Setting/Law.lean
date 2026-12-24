module

public import ChaosF.Setting.Basic

/-! # Part F: the laws `F_N(t)`, `G_t`, the logarithm `Lambda_t`, and the conclusions of Theorem `I:result` (gate F-S2)

Source: `Coulomb-739.tex` L100-124 (the objects), L124-152 (`I:result` and the chaos corollary), L174-191 (trajectories and encounters; proved at L11335-11352).
The architecture is that of Part D (`RepulsiveChaos/Setting/Law.lean`): the flow is the Newton flow on the good set, the
law `F_N(t)` is the push-forward of `f_0^{⊗N}` (a measure: `Measure.map` is `0` for a non-a.e.-measurable map, so the
conclusion contains `DensityVersion`, which says it is a probability measure with the explicit density), the density
version is `F_N(t, Z) = prod_i f_0((Phi_{-t} Z)_i)`, `Lambda_t(Z_0) = log F_N(t, Z(t)) - log G_t(Z(t))`.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- `F_N(t)`: the law of `Z(t)` when `Z(0) ~ f_0^{⊗N}` (`F_N(0) = G_0`). -/
noncomputable def particleLaw {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : Measure (Config N) :=
  (productLaw f 0 N).map (particleFlow ζ β t)

/-- The density version `F_N(t, Z) = prod_i f_0((Phi_{-t} Z)_i)` (on the good set; `0` off it). -/
noncomputable def particleDensity {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  by
    classical
    exact if Z ∈ goodInitial ζ β then ∏ i, f 0 (particleFlow ζ β (-t) Z i) else 0

/-- `Lambda_t(Z_0) = log (F_N(t)/G_t)(Z(t))`, `G_t = f_t^{⊗N}` (`referenceDensity`); `0` off the good set. -/
noncomputable def likelihood {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  by
    classical
    exact if Z ∈ goodInitial ζ β then
      Real.log (particleDensity ζ β f t (particleFlow ζ β t Z)) -
        Real.log (referenceDensity f t (particleFlow ζ β t Z)) else 0

/-- `{ sup_{[0,T]} |Lambda_t| > C p }` as `{Z_0 | ∃ t ∈ [0,T], C p < |Lambda_t(Z_0)|}` (the two sets are equal; its
measure is the outer measure, so no measurability is needed to state the bound). -/
def likelihoodBad {N : ℕ} (ζ : ℝ → ℝ) (β T C : ℝ) (f : ℝ → Phase → ℝ) : Set (Config N) :=
  {Z | ∃ t ∈ Icc 0 T, C * likelihoodScale N < |likelihood ζ β f t Z|}

/-- The law `F_N(t)` is a probability measure with the (measurable in `(t,Z)`) density version `particleDensity`, equal to
`f_0^{⊗N}` along the flow: the only place where the paper's "the flow preserves volume and is unique off a null set"
enters (L394-408). -/
def DensityVersion (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  Measurable (fun p : ℝ × Config N => particleDensity ζ β f p.1 p.2) ∧
  (∀ t, IsProbabilityMeasure (particleLaw (N := N) ζ β f t)) ∧
  (∀ t, particleLaw (N := N) ζ β f t =
    volume.withDensity (fun Z => ENNReal.ofReal (particleDensity ζ β f t Z))) ∧
  (∀ t (Z : Config N), Z ∈ goodInitial ζ β →
    particleDensity ζ β f t (particleFlow ζ β t Z) = ∏ i, f 0 (Z i))

/-- Theorem `I:result`, for fixed `f`, `N`: `p = likelihoodScale N`; `H(F_N(t)|G_t) = klDiv` (in `ℝ≥0∞`, so finiteness is
part of the claim); `TV = tvDist / 2` (half the `L^1` distance). -/
def MainConclusion (ζ : ℝ → ℝ) (β T C c : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  DensityVersion ζ β f N ∧
  (productLaw f 0 N) (likelihoodBad ζ β T C f) ≤ ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) ∧
  (∀ t ∈ Icc 0 T,
    klDiv (particleLaw (N := N) ζ β f t) (productLaw f t N) ≤ ENNReal.ofReal (C * likelihoodScale N)) ∧
  ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm : m ≤ N), ∀ t ∈ Icc 0 T,
    tvDist (marginal (particleLaw (N := N) ζ β f t) m hm) (productLaw f t m) / 2 ≤
      C * Real.sqrt ((m : ℝ) * likelihoodScale N / N)

/-! ## Trajectories and close encounters (L174-191, `paths:results`) -/

/-- `#C(r)`: the unordered pairs `i < j` which come within distance `r` (`|X_i(t) - X_j(t)| <= r`) for some `t ∈ [0,T]`. -/
noncomputable def encounterPairs {N : ℕ} (ζ : ℝ → ℝ) (β T r : ℝ) (Z : Config N) : Finset (Fin N × Fin N) := by
  classical
  exact Finset.univ.filter fun ij : Fin N × Fin N =>
    ij.1 < ij.2 ∧ ∃ t ∈ Icc 0 T, ‖(particleFlow ζ β t Z ij.1).1 - (particleFlow ζ β t Z ij.2).1‖ ≤ r

/-- The good event of `paths:results`: `(1/N) ∑_i sup_t |Z_i(t) - Zbar_i(t)| <= C N^(-1/3)` (stated with a family of bounds
`s i`, so no `sSup` is needed) and `#C(r) <= C N^2 max(r, eps)^2` for all `r >= 0`.  `φ` is the Vlasov characteristic flow
(`Zbar_i(t) = φ t 0 (Z_i)`), a `ReferenceFlow`; the sup norm on `ℝ³ × ℝ³` replaces the Euclidean norm (only `C` changes). -/
def TrajectoryGood {N : ℕ} (ζ : ℝ → ℝ) (β T C : ℝ) (φ : ℝ → ℝ → Phase → Phase) (Z : Config N) : Prop :=
  (∃ s : Fin N → ℝ, (∀ i, ∀ t ∈ Icc 0 T, ‖particleFlow ζ β t Z i - φ t 0 (Z i)‖ ≤ s i) ∧
      (N : ℝ)⁻¹ * ∑ i, s i ≤ C * (N : ℝ) ^ (-(1 / 3 : ℝ))) ∧
  ∀ r : ℝ, 0 ≤ r →
    ((encounterPairs ζ β T r Z).card : ℝ) ≤ C * (N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2

/-- The probability (outer measure) that `TrajectoryGood` fails is at most `C e^{-cp}`.  The quantification over `φ` is not void:
a `ReferenceFlow T pad f φ` exists for every datum of Part D's class, hence for every `ChaosData` (`ChaosData.toRepulsive`), by
`RepulsiveChaos.referenceFlow_exists` (`Infra/Flow.lean`, with measure preservation and transport of `f`); on the padded window it is
unique, because `E f t` is Lipschitz (time-dependent ODE uniqueness, `RepulsiveChaos.reference_local_unique`, `Infra/Flow/Reference.lean`). -/
def TrajectoryConclusion (ζ : ℝ → ℝ) (β T pad C c : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
    (productLaw f 0 N) {Z : Config N | ¬ TrajectoryGood ζ β T C φ Z} ≤
      ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N))

end ChaosF

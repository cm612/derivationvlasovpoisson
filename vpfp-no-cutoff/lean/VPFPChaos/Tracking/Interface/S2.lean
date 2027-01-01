module

public import VPFPChaos.Tracking.Statements
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Interface S2: the fixed-noise reference flow

This file states the target of block S2 of `PLAN.md` (TeX lines 161--171 and 243--247)
as the proposition `trkS2All : Prop`.  For a bounded, Lipschitz-in-`x` field
`E : ℝ → Pos → Pos` on `[0,T]` and a fixed noise path `p`, the reference equation
`X' = V`, `V' = E_t(X) + √(2ν) Ẇ` has a flow `Φ p s t` from time `s` to time `t`.
The target asserts that:

* `Φ` is a `C¹` flow in the initial phase, preserves phase-space Lebesgue measure for
  fixed noise, and satisfies `‖D_v X_{s,t}‖ ≤ C (t-s)` (TeX line 245);
* for every `s ≤ t` the spatial image of `(1+|v|²) w(z)`, with
  `w(z) = ⟨x⟩^{-m} e^{-λ|v|²}`, has a bounded density and finite mass (TeX line 244);
* for every `s ≤ t` the spatial image of any `f_in` dominated by
  `C₀ ⟨x⟩^{-m} e^{-κ|v|²}` has a bounded density and finite mass (TeX lines 161--165).

The constants are chosen before `ν` and are independent of `N`, the noise path, the
times `s,t` and the diffusivity `ν`.  There are no proofs in this interface file.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open VPFPChaos
open VPFPChaos.Tracking
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The reference weight `w(z) = ⟨x⟩^{-m} e^{-κ|v|²}` with `⟨x⟩² = 1 + |x|²`. -/
noncomputable def trkS2_weight (m κ : ℝ) (z : Phase) : ℝ :=
  (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2))

/-- The reference equation on `[s,t]` from the phase `z` and fixed noise `p`, with the
noise increment `noiseAt p u - noiseAt p s`. -/
def trkS2IsRefFrom (ν : ℝ) (E : ℝ → Pos → Pos) (s t : ℝ) (z : Phase)
    (p : C(ℝ≥0, Pos)) (γ : ℝ → Phase) : Prop :=
  ContinuousOn γ (Icc s t) ∧
    IntervalIntegrable (fun r => E r (γ r).1) volume s t ∧
    γ s = z ∧
    (∀ u ∈ Icc s t, (γ u).1 = z.1 + ∫ r in s..u, (γ r).2) ∧
    (∀ u ∈ Icc s t, (γ u).2 = z.2 + (∫ r in s..u, E r (γ r).1)
      + Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s))

/-- A family of endpoint maps `Φ p s t z` satisfies the reference flow equation on
`[0,T]` if for every fixed noise `p` and every `0 ≤ s ≤ t ≤ T` its value at `z` is the
endpoint `γ t` of a solution of `trkS2IsRefFrom` starting at `z`. -/
def trkS2FlowEq (ν : ℝ) (E : ℝ → Pos → Pos) (T : ℝ)
    (Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase) : Prop :=
  ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T → ∀ z : Phase,
    ∃ γ : ℝ → Phase, trkS2IsRefFrom ν E s t z p γ ∧ Φ p s t z = γ t

/-- The derivative `D_v X_{s,t}` of the endpoint position with respect to the initial
velocity, the initial position being held fixed. -/
noncomputable def trkS2DvX (Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase)
    (p : C(ℝ≥0, Pos)) (s t : ℝ) (z : Phase) : Pos →L[ℝ] Pos :=
  fderiv ℝ (fun v : Pos => (Φ p s t (z.1, v)).1) z.2

/-- The spatial image at time `t` of the phase density `F` under the fixed-noise flow
`Φ p s t`. -/
noncomputable def trkS2_spatialImage (Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase)
    (p : C(ℝ≥0, Pos)) (s t : ℝ) (F : Phase → ℝ) : Measure Pos :=
  (volume.withDensity (fun z => ENNReal.ofReal (F z))).map (fun z => (Φ p s t z).1)

/-- A measure on `Pos` has a (Lebesgue) density bounded by `C`. -/
def trkS2_boundedDensity (μ : Measure Pos) (C : ℝ) : Prop :=
  ∃ g : Pos → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ C) ∧
    μ = volume.withDensity (fun x => ENNReal.ofReal (g x))

/-- A measure on `Pos` has bounded density `C` and total mass at most `C`. -/
def trkS2_densityMass (μ : Measure Pos) (C : ℝ) : Prop :=
  trkS2_boundedDensity μ C ∧ μ Set.univ ≤ ENNReal.ofReal C

/-- The flow part of S2: for every bounded Lipschitz field `E` on `[0,T]` there is a
fixed-noise reference flow `Φ` which is `C¹`, preserves phase-space volume, and satisfies
`‖D_v X_{s,t}‖ ≤ C (t-s)` (TeX lines 161--171 and 243--247).  The constant `C` is chosen
before `ν` and is uniform for `0 ≤ ν ≤ 1`. -/
def trkS2Flow : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
        ∀ (E : ℝ → Pos → Pos),
          (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
          (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
          (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x)) →
          (∀ x : Pos, Measurable (fun t : ℝ => E t x)) →
          ∃ Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase,
            trkS2FlowEq ν E T Φ ∧
              (∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
                ContDiff ℝ 1 (Φ p s t)) ∧
              (∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
                Measure.map (Φ p s t) volume = volume) ∧
              (∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T → ∀ z : Phase,
                ‖trkS2DvX Φ p s t z‖ ≤ C * (t - s))

/-- The spatial image of `(1+|v|²) w`, with `w(z) = ⟨x⟩^{-m} e^{-λ|v|²}`, under the
fixed-noise flow has a bounded density and finite mass, uniformly in the noise path and
times (TeX line 244).  The constant is chosen before `ν`. -/
def trkS2WeightDensity : Prop :=
  ∀ (T C₀ m κ lam : ℝ), 0 < T → 3 < m → 0 < κ → 0 < lam →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
        ∀ (E : ℝ → Pos → Pos),
          (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
          (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
          (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x)) →
          (∀ x : Pos, Measurable (fun t : ℝ => E t x)) →
          ∀ (Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase),
            trkS2FlowEq ν E T Φ →
            ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
              trkS2_densityMass
                (trkS2_spatialImage Φ p s t
                  (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkS2_weight m lam z)) C

/-- The spatial image of any initial density `f_in` dominated by
`C₀ ⟨x⟩^{-m} e^{-κ|v|²}` under the fixed-noise flow has a bounded density and finite
mass, uniformly in the noise path and times (TeX lines 161--165).  The constant is
chosen before `ν`. -/
def trkS2FInDensity : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
        ∀ (E : ℝ → Pos → Pos),
          (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
          (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
          (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x)) →
          (∀ x : Pos, Measurable (fun t : ℝ => E t x)) →
          ∀ (fIn : Phase → ℝ),
            Measurable fIn →
            (∀ z : Phase, 0 ≤ fIn z) →
            (∀ z : Phase, fIn z ≤ C₀ * trkS2_weight m κ z) →
            ∀ (Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase),
              trkS2FlowEq ν E T Φ →
              ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
                trkS2_densityMass (trkS2_spatialImage Φ p s t fIn) C

/-- **Block S2.** The fixed-noise reference flow: `C¹`, phase-volume preserving,
`‖D_v X_{s,t}‖ ≤ C(t-s)`, and bounded spatial densities and masses for `(1+|v|²) w` and
`f_in`. -/
def trkS2All : Prop :=
  trkS2Flow ∧ trkS2WeightDensity ∧ trkS2FInDensity

end VPFPChaos.Tracking.Interface

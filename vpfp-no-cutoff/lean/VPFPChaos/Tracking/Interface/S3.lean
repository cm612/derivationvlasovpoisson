module

public import VPFPChaos.Tracking.Statements
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Interface S3: smoothing the field, `eq:defect`, Hölder modulus and return to the limit

This file states the target of block S3 of `PLAN.md` (TeX lines 154--172, Remark
`rem:smooth`) as the proposition `trkS3All : Prop`.  It contains:

* `trkS3Mollification`: spatial mollification of the bounded Lipschitz field `E` at
  scale `ε > 0` yields a smooth-in-`x` field `E^ε` with associated reference process
  `γ^ε`, satisfying `‖E^ε_t - E_t‖∞ ≤ C ε` uniformly on `[0,T]`, with a constant
  independent of higher derivatives of `E`;
* `trkS3Defect`: at fixed `N` the mollification parameter can be chosen so that the
  defect satisfies `eq:defect`, `sup_{t≤T} ‖K * ρ^ε_t - E^ε_t‖∞ ≤ N^{-1/3}`;
* `trkS3Holder`: the original field and its mollifications have a uniform
  `1/4`-Hölder modulus in time;
* `trkS3TVLsc`: lower semicontinuity of total variation under weak convergence, which
  lets the bound proved for the smoothed field pass to the original field as `ε → 0`.

The constants are chosen before `ν` and are independent of `ν`.  There are no proofs in
this interface file.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open VPFPChaos
open VPFPChaos.Tracking
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The spatial law `ρ_t` of the reference position at time `t`. -/
noncomputable def trkS3_rho (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) : Measure Pos :=
  (oneLaw fIn W).map fun p => (γ p t).1

/-- `K * ρ`, the Coulomb convolution of a measure `ρ` on `Pos`. -/
noncomputable def trkS3_conv (ρ : Measure Pos) (x : Pos) : Pos :=
  ∫ y, kC (x - y) ∂ρ

/-- The regular data of a (smoothed) field and its reference process: the field is
smooth in `x` on `[0,T]`, bounded by `C₀` and `C₀`-Lipschitz in `x`, and `γ` solves the
reference equation for `E` almost surely. -/
def trkS3IsSmoothData (T C₀ _m _κ ν : ℝ) (fIn : Phase → ℝ)
    (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => E t x)) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) ∧
    (∀ᵐ p ∂(oneLaw fIn W), IsRef ν E T p.1 p.2 (γ p)) ∧
    (∀ t ∈ Icc (0 : ℝ) T, AEMeasurable (fun p => γ p t) (oneLaw fIn W))

/-- Spatial mollification of `E` at scale `ε`: `E^ε` is smooth in `x`, keeps the
`C₀` bounds, approximates `E` uniformly to `O(ε)`, and admits a reference process `γ^ε`
for the same initial density `f_in` and Wiener measure `W`.  The constant is chosen
before `ν`. -/
def trkS3Mollification : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C₀ m κ ν fIn W E γ →
          ∀ ε : ℝ, 0 < ε →
            ∃ (Eε : ℝ → Pos → Pos) (γε : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
              trkS3IsSmoothData T C₀ m κ ν fIn W Eε γε ∧
                (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖Eε t x - E t x‖ ≤ C * ε)

/-- `eq:defect`: at fixed `N`, the smoothed field can be chosen (with `ε > 0` depending
only on `T, C₀, m, κ, N`, not on `ν` or the data) so that
`sup_{t≤T} ‖K * ρ^ε_t - E^ε_t‖∞ ≤ ℓ`, where `ℓ = N^{-1/3}`. -/
def trkS3Defect : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (N : ℕ), 2 ≤ N →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
            IsData T C₀ m κ ν fIn W E γ →
            ∃ (Eε : ℝ → Pos → Pos) (γε : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
              trkS3IsSmoothData T C₀ m κ ν fIn W Eε γε ∧
                (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖Eε t x - E t x‖ ≤ (1 + C₀) * ε) ∧
                (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
                  ‖trkS3_conv (trkS3_rho fIn W γε t) x - Eε t x‖
                    ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)))

/-- Uniform `1/4`-Hölder modulus in time, for the original field of `IsData` and for
its smooth spatial mollifications.  The constant is chosen before `ν`. -/
def trkS3Holder : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C₀ m κ ν fIn W E γ →
          (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
            ‖E s x - E t x‖ ≤ C * |s - t| ^ (1 / 4 : ℝ)) ∧
          (∀ ε : ℝ, 0 < ε →
            ∃ (Eε : ℝ → Pos → Pos) (γε : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
              trkS3IsSmoothData T C₀ m κ ν fIn W Eε γε ∧
                (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖Eε t x - E t x‖ ≤ (1 + C₀) * ε) ∧
                (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
                  ‖Eε s x - Eε t x‖ ≤ C * |s - t| ^ (1 / 4 : ℝ)))

/-- Weak convergence of finite measures, tested on bounded continuous functions. -/
def trkS3WeakConv {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
    (μn : ℕ → Measure α) (μ : Measure α) : Prop :=
  ∀ f : α → ℝ, Continuous f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
    Tendsto (fun n : ℕ => ∫ x, f x ∂(μn n)) atTop (𝓝 (∫ x, f x ∂μ))

/-- Lower semicontinuity of total variation under weak convergence: a uniform bound
`tvDist (μn n) (νn n) ≤ C` passes to the weak limit.  This is the step that returns
from the smoothed field `E^ε` to the original field `E` as `ε → 0`. -/
def trkS3TVLsc : Prop :=
  ∀ {α : Type} [MeasurableSpace α] [TopologicalSpace α] [PolishSpace α] [BorelSpace α]
    (μn νn : ℕ → Measure α) (μ ν : Measure α),
    (∀ n : ℕ, IsProbabilityMeasure (μn n)) →
    (∀ n : ℕ, IsProbabilityMeasure (νn n)) →
    IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    trkS3WeakConv μn μ → trkS3WeakConv νn ν →
    ∀ C : ℝ, (∀ n : ℕ, tvDist (μn n) (νn n) ≤ C) → tvDist μ ν ≤ C

/-- **Block S3.** Smooth-field approximation `trkS3Mollification`, the defect
`eq:defect` (`trkS3Defect`), the uniform `1/4`-Hölder modulus in time (`trkS3Holder`),
and the return to the original field by lower semicontinuity of total variation
(`trkS3TVLsc`). -/
def trkS3All : Prop :=
  trkS3Mollification ∧ trkS3Defect ∧ trkS3Holder ∧ trkS3TVLsc

end VPFPChaos.Tracking.Interface

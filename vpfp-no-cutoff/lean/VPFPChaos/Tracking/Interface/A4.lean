module

public import VPFPChaos.Tracking.Statements
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Interface A4: the backward test function estimates `eq:back`

Target of `harness/tracking/PLAN.md`, block A4 (frozen `VPFP-tracking.tex`, L237--269):
for the reference process with drift `E` and diffusion `ν`, the backward quantity
`u(s,z) = P_{s,t} J_a(z)` with `J_a(x)` a component of `(K * φ_a)(y - x)` and
`G = ∇_v u`, the time `h = t - s` and the weight `w(z) = ⟨x⟩^{-m} e^{-λ|v|²}`, one has
`U = ‖G(s)‖_∞ ≲ min{h a^{-3}, a^{-2}/√(ν h)}`, `g_1 ≲ h L`, and
`ν ∫_0^t g_2 ds ≲ a^{-1}`, where `g_j = ‖ |G(s)|^j ‖_{L^{q'}(w)}`, `L = log(e+N)`,
`a = (L²/N)^{1/3}` and `q' = q/(q - 1)` with `q = ⌈L⌉`.

The statement is purely a proposition (`def … : Prop`), with no proof.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- A mollifier as in Section 2: smooth, radial, nonnegative, a probability density
supported in the closed ball of radius `1/2`. -/
def trkA4_Mollifier (φ : Pos → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧ (∃ f : ℝ → ℝ, ∀ x, φ x = f ‖x‖) ∧
    (∀ x, φ x ≠ 0 → ‖x‖ ≤ 1 / 2) ∧ ∫ x, φ x = 1

/-- The rescaled mollifier `φ_a(x) = a^{-3} φ(x/a)`. -/
noncomputable def trkA4_phiA (φ : Pos → ℝ) (a : ℝ) (x : Pos) : ℝ :=
  (a ^ 3)⁻¹ * φ (a⁻¹ • x)

/-- The vector convolution `K * φ_a` at `x`. -/
noncomputable def trkA4_convK (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  ∫ u, trkA4_phiA φ a u • kC (x - u)

/-- One component `J_a(x)` of `(K * φ_a)(y - x)`. -/
noncomputable def trkA4_Ja (φ : Pos → ℝ) (a : ℝ) (y x : Pos) (k : Fin 3) : ℝ :=
  (trkA4_convK φ a (y - x)) k

/-- The backward test function `u(s,z) = P_{s,t} J_a(z)`: expectation over the Wiener
noise `W` of `J_a` evaluated at the position at time `t` of the reference flow started
from `z` at time `s`. -/
noncomputable def trkA4_u (φ : Pos → ℝ) (a : ℝ) (W : Measure C(ℝ≥0, Pos))
    (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase) (s t : ℝ) (y : Pos) (k : Fin 3)
    (z : Phase) : ℝ :=
  ∫ w : C(ℝ≥0, Pos), trkA4_Ja φ a y ((Φ s t z w) t).1 k ∂W

/-- The velocity gradient `G(s,z) = ∇_v u(s,z)`. -/
noncomputable def trkA4_G (φ : Pos → ℝ) (a : ℝ) (W : Measure C(ℝ≥0, Pos))
    (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase) (s t : ℝ) (y : Pos) (k : Fin 3)
    (z : Phase) : Pos :=
  gradient (fun v : Pos => trkA4_u φ a W Φ s t y k (z.1, v)) z.2

/-- The exponential weight `w(z) = ⟨x⟩^{-m} e^{-λ |v|²}`. -/
noncomputable def trkA4_w (m lam : ℝ) (z : Phase) : ℝ :=
  (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(lam * ‖z.2‖ ^ 2))

/-- `g_j = ‖ |G(s)|^j ‖_{L^{q'}(w)}` as an `ℝ≥0∞`-valued integral. -/
noncomputable def trkA4_g (φ : Pos → ℝ) (a : ℝ) (W : Measure C(ℝ≥0, Pos))
    (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase) (m lam q' j s t : ℝ) (y : Pos)
    (k : Fin 3) : ℝ≥0∞ :=
  (∫⁻ z : Phase,
      ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ (j * q') * trkA4_w m lam z)) ^ (1 / q')

/-- `L = log(e + N)`. -/
noncomputable def trkA4_L (N : ℕ) : ℝ :=
  Real.log (Real.exp 1 + (N : ℝ))

/-- `a = (L² / N)^{1/3}`. -/
noncomputable def trkA4_a (N : ℕ) : ℝ :=
  ((trkA4_L N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)

/-- `q = ⌈L⌉`. -/
noncomputable def trkA4_q (N : ℕ) : ℕ := Nat.ceil (trkA4_L N)

/-- `q' = q / (q - 1)`. -/
noncomputable def trkA4_q' (N : ℕ) : ℝ :=
  (trkA4_q N : ℝ) / ((trkA4_q N : ℝ) - 1)

/-- The reference equation on `[s,t]` from the phase `z` with the noise increment
`noiseAt w u - noiseAt w s`. -/
structure trkA4_IsRefFrom (ν : ℝ) (E : ℝ → Pos → Pos) (s t : ℝ) (z : Phase)
    (w : C(ℝ≥0, Pos)) (γ : ℝ → Phase) : Prop where
  /-- Continuity on `[s,t]`. -/
  continuousOn : ContinuousOn γ (Icc s t)
  /-- Integrability of the field along the path. -/
  integrable : IntervalIntegrable (fun r => E r (γ r).1) volume s t
  /-- Initial value at `s`. -/
  start : γ s = z
  /-- Position integral equation. -/
  position : ∀ u ∈ Icc s t, (γ u).1 = z.1 + ∫ r in s..u, (γ r).2
  /-- Velocity integral equation. -/
  velocity : ∀ u ∈ Icc s t, (γ u).2 = z.2 + (∫ r in s..u, E r (γ r).1)
    + Real.sqrt (2 * ν) • (noiseAt w u - noiseAt w s)

/-- A two-parameter reference flow on `[0,T]` compatible with the deterministic noise
increment equation, measurable in the noise at the terminal time. -/
structure trkA4_Flow (ν : ℝ) (T : ℝ) (E : ℝ → Pos → Pos) (W : Measure C(ℝ≥0, Pos))
    (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase) : Prop where
  /-- Every `Φ s t z w` solves the reference equation on `[s,t]` from `z`. -/
  isRefFrom : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ (z : Phase) (w : C(ℝ≥0, Pos)),
    trkA4_IsRefFrom ν E s t z w (Φ s t z w)
  /-- Measurability of the terminal position in the noise. -/
  aemeasurable : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z : Phase,
    AEMeasurable (fun w : C(ℝ≥0, Pos) => (Φ s t z w) t) W

/-- **Block A4** (TeX L237--269, `eq:back`). The backward test function estimates:
`U ≲ min{h a^{-3}, a^{-2}/√(ν h)}`, `g_1 ≲ h L`, `ν ∫_0^t g_2 ds ≲ a^{-1}`. -/
def trkA4All : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkA4_Mollifier φ →
  ∀ (lam : ℝ), 0 < lam → lam ≤ κ / 2 → lam ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (N : ℕ), 2 ≤ N →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
        ∀ (y : Pos) (k : Fin 3) (t : ℝ), 0 ≤ t → t ≤ T →
          let a := trkA4_a N
          let q' := trkA4_q' N
          (∀ s : ℝ, 0 ≤ s → s ≤ t →
            (∀ z : Phase, ‖trkA4_G φ a W Φ s t y k z‖ ≤
                C * min ((t - s) * (a ^ 3)⁻¹)
                  ((a ^ 2)⁻¹ / Real.sqrt (ν * (t - s)))) ∧
            trkA4_g φ a W Φ m lam q' 1 s t y k ≤
              ENNReal.ofReal (C * ((t - s) * trkA4_L N))) ∧
          ENNReal.ofReal ν * ∫⁻ s in Set.Ioc (0 : ℝ) t,
              trkA4_g φ a W Φ m lam q' 2 s t y k ≤
            ENNReal.ofReal (C * a⁻¹)

end VPFPChaos.Tracking.Interface

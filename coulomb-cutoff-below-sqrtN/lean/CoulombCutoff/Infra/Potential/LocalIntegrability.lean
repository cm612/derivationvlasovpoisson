module

public import CoulombCutoff.Setting.VlasovPoisson
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Local integrability of the Coulomb kernel

Infrastructure I3, node A.I3.1 (PLAN §3). Realises the elementary fact behind every estimate on
`E = K ∗ ρ` in rev4 §2 (eq:bounds sketch, L279-295) and the Schur test of rev4 §4: `|K(x)| =
|x|⁻²` is locally integrable on `ℝ³`, with `∫_{B_r} |K| = 4π r` (polar coordinates).
Lean form: exact radial integrals `∫_{B_r} |x|^{-s} dx = 4π r^{3-s}/(3-s)` for `s < 3`, and the
convolution `kernelConv ω ρ x = ∫ ρ(y) K(x - y) dy` (the self-consistent field of A.Set.9 for
`ρ = spatialDensity f t`).

Main declarations: `kernelConv`, `selfField_eq_kernelConv`, `integrableOn_rpow_norm_ball`,
`integral_rpow_norm_ball`, `integrableOn_coulombKernel_ball`, `integral_norm_coulombKernel_ball`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric

/-- The potential-theoretic field `K ∗ ρ (x) = ∫ ρ(y) K(x - y) dy` (A.I3.1; rev4 `E_t = K ∗ ρ_t`). -/
noncomputable def kernelConv (ω : ℝ) (ρ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y, ρ y • coulombKernel ω (x - y)

/-- A.I3.1: the self-consistent field `E_t` is `K ∗ ρ_t` (A.Set.9). -/
theorem selfField_eq_kernelConv (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) :
    selfField ω f t = kernelConv ω (spatialDensity f t) := by
  sorry

/-- A.I3.1: `|x|^{-s}` is integrable on balls of `ℝ³` iff `s < 3`; here `s < 3`, radius `r > 0`. -/
theorem integrableOn_rpow_norm_ball {s r : ℝ} (hs : s < 3) (hr : 0 < r) :
    IntegrableOn (fun x : Pos => ‖x‖ ^ (-s)) (ball 0 r) := by
  sorry

/-- A.I3.1 (radial integration): `∫_{B_r} |x|^{-s} dx = 4π r^{3-s}/(3-s)` for `s < 3`. -/
theorem integral_rpow_norm_ball {s r : ℝ} (hs : s < 3) (hr : 0 < r) :
    ∫ x in ball (0 : Pos) r, ‖x‖ ^ (-s) = 4 * Real.pi * r ^ (3 - s) / (3 - s) := by
  sorry

/-- A.I3.1: the Coulomb kernel is integrable on balls (`ω` arbitrary). -/
theorem integrableOn_coulombKernel_ball (ω : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (coulombKernel ω) (ball 0 r) := by
  sorry

/-- A.I3.1: `∫_{B_r} |K| = 4π |ω| r`. -/
theorem integral_norm_coulombKernel_ball (ω : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ x in ball (0 : Pos) r, ‖coulombKernel ω x‖ = 4 * Real.pi * |ω| * r := by
  sorry

end CoulombCutoff

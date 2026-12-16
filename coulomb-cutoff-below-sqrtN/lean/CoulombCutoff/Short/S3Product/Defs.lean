module

public import CoulombCutoff.Short.S3Product.Parameter
public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Setting.CutoffKernel
public import CoulombCutoff.Setting.VlasovPoisson

/-!
# The force error: notation `M`, `C_{ik}` and the hypotheses on `f_t`

Realises the definitions at rev4 L466-471 (R4.3.4, node A.S3.2): `M := (N ε²)^{-1} = N^{0.02}` and
`C_{ik} := N^{-1} K_ε(x_i - x_k) - (N-1)^{-1} E_t(x_i)` for `i ≠ k` (diagonal set to zero), so that
`ΔF_i = ∑_{k≠i} C_{ik}`.
Lean form: `Mscale N = (N ε²)⁻¹` with `ε = shortCutoff N` (and `Mscale_eq_MScale` identifies it with
`MScale N = N^{1/50}` of Conventions); `Cik` is vector valued (`Pos`) and takes the whole
configuration `Z : Config N` (it depends on `x_i, x_k`). The bounds `eq:bounds` (R4.2.1) enter
through `SlicedBounds`, the part of `vp_bounds` (Infra/VP/Bounds.lean) used in §3: positivity, the
velocity decay `f_t ≤ C e^{-c'|v|}`, `|E_t| ≤ C`, plus total mass one.
Differs from the paper: mass one of `f_t` is an explicit field (the paper takes `μ_t` to be a
probability measure); it is not part of `vp_bounds`.

Main declarations: `Mscale`, `Cik`, `sliceMeasure`, `SlicedBounds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `M := (N ε²)⁻¹` with `ε = N^{-51/100}` (rev4 L466; R4.3.4; A.S3.2). -/
noncomputable def Mscale (N : ℕ) : ℝ := ((N : ℝ) * shortCutoff N ^ 2)⁻¹

/-- `M = N^{1/50}` (rev4 L466 "`= N^{0.02}`"; A.S3.2), for `N ≥ 1`. -/
theorem Mscale_eq_MScale (N : ℕ) (hN : 1 ≤ N) : Mscale N = MScale N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold Mscale MScale shortCutoff
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_one_add' hN0.le (by norm_num),
    ← Real.rpow_neg hN0.le]
  norm_num

/-- The one-particle law `μ_t = f_t dz` (rev4 §3). -/
noncomputable def sliceMeasure (f : ℝ → Phase → ℝ) (t : ℝ) : Measure Phase :=
  volume.withDensity (fun z => ENNReal.ofReal (f t z))

/-- `C_{ik} := N⁻¹ K_ε(x_i - x_k) - (N-1)⁻¹ E_t(x_i)` for `i ≠ k`, `0` for `i = k`
(rev4 L467-471; R4.3.4; A.S3.2). Here `K_ε = maxCutoffKernel ω ε` with `ε = shortCutoff N`. -/
noncomputable def Cik (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (Z : Config N) (i k : Fin N) :
    Pos :=
  if i = k then 0 else
    (N : ℝ)⁻¹ • maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)
      - ((N : ℝ) - 1)⁻¹ • selfField ω f t (Z i).1

/-- The hypotheses on `f_t` used in §3: the part of `eq:bounds` (R4.2.1) that is needed
(positivity, continuity, `f_t(x,v) ≤ C e^{-c'|v|}`, `‖E_t‖ ≤ C`; discharged by `vp_bounds`) and mass one. -/
structure SlicedBounds (ω : ℝ) (f : ℝ → Phase → ℝ) (t c' C : ℝ) : Prop where
  /-- `f_t > 0`. -/
  pos : ∀ z, 0 < f t z
  /-- `f_t` is continuous (true for classical solutions); gives measurability, so that
  `withDensity` and Bochner integrals have no junk values (REVIEW_FINDINGS F12). -/
  continuous : Continuous (f t)
  /-- Velocity decay. -/
  decay : ∀ z : Phase, f t z ≤ C * Real.exp (-(c' * ‖z.2‖))
  /-- Bounded field. -/
  field : ∀ x, ‖selfField ω f t x‖ ≤ C
  /-- `μ_t` is a probability measure. -/
  mass : ∫⁻ z, ENNReal.ofReal (f t z) = 1

/-- Under `SlicedBounds`, `μ_t` is a probability measure. -/
theorem SlicedBounds.isProbabilityMeasure {ω : ℝ} {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (h : SlicedBounds ω f t c' C) : IsProbabilityMeasure (sliceMeasure f t) := by
  exact ⟨by rw [sliceMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h.mass]⟩

end CoulombCutoff

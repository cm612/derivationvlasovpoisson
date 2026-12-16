module

public import CoulombCutoff.Setting.VlasovPoisson
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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
  funext x
  rfl

/-- A.I3.1: `|x|^{-s}` is integrable on balls of `ℝ³` iff `s < 3`; here `s < 3`, radius `r > 0`. -/
theorem integrableOn_rpow_norm_ball {s r : ℝ} (hs : s < 3) (hr : 0 < r) :
    IntegrableOn (fun x : Pos => ‖x‖ ^ (-s)) (ball 0 r) := by
  refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := s) (r := r) ?_ ?_ ?_ ?_
  · simp
  · simpa using hs
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  · exact (measurable_norm.pow_const _).aestronglyMeasurable

/-- A.I3.1 (radial integration): `∫_{B_r} |x|^{-s} dx = 4π r^{3-s}/(3-s)` for `s < 3`. -/
theorem integral_rpow_norm_ball {s r : ℝ} (hs : s < 3) (hr : 0 < r) :
    ∫ x in ball (0 : Pos) r, ‖x‖ ^ (-s) = 4 * Real.pi * r ^ (3 - s) / (3 - s) := by
  have h1 : ∫ x in ball (0 : Pos) r, ‖x‖ ^ (-s) =
      ∫ x : Pos, (Set.Iio r).indicator (fun y : ℝ => y ^ (-s)) ‖x‖ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : ‖x‖ < r <;> simp [Set.indicator, hx]
  have h2 := integral_fun_norm_addHaar (E := Pos) (volume : Measure Pos)
    ((Set.Iio r).indicator fun y : ℝ => y ^ (-s))
  have h3 : ∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ Pos - 1) •
      (Set.Iio r).indicator (fun y : ℝ => y ^ (-s)) y = r ^ (3 - s) / (3 - s) := by
    have hd : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
    rw [hd]
    have : ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • (Set.Iio r).indicator (fun y : ℝ => y ^ (-s)) y
        = ∫ y in Set.Ioc (0 : ℝ) r, y ^ (2 - s) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have : ∀ᵐ y : ℝ, y ≠ r := by
        simp [ae_iff]
      filter_upwards [this] with y hy
      by_cases h0 : 0 < y
      · by_cases hyr : y < r
        · have : y ≤ r := hyr.le
          simp only [Set.indicator, Set.mem_Ioi, h0, ite_true, Set.mem_Iio, hyr, Set.mem_Ioc, this,
            and_self, smul_eq_mul]
          rw [show (2 - s) = (2 : ℕ) + (-s) by push_cast; ring, Real.rpow_add h0]
          simp
        · have : ¬ y ≤ r := fun h => hyr (lt_of_le_of_ne h hy)
          simp [Set.indicator, h0, hyr, this]
      · simp [Set.indicator, h0]
    rw [this, ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl (by linarith))]
    rw [show (2 - s + 1) = 3 - s by ring]
    simp [Real.zero_rpow (show (3 - s) ≠ 0 by linarith)]
  have h4 : (volume : Measure Pos).real (ball 0 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
    ring
  rw [h1, h2, h3, h4]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  have : (3 - s) ≠ 0 := by linarith
  push_cast
  field_simp

/-- `‖K(x)‖ = |ω| ‖x‖^{-2}` (also at `x = 0`, where both sides vanish). -/
theorem norm_coulombKernel_eq (ω : ℝ) (x : Pos) :
    ‖coulombKernel ω x‖ = |ω| * ‖x‖ ^ (-(2 : ℝ)) := by
  by_cases hx : x = 0
  · simp [coulombKernel, hx]
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [coulombKernel, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (by positivity :
      0 ≤ ‖x‖ ^ 3), Real.rpow_neg hn.le, Real.rpow_two]
    field_simp

/-- A.I3.1: the Coulomb kernel is integrable on balls (`ω` arbitrary). -/
theorem integrableOn_coulombKernel_ball (ω : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (coulombKernel ω) (ball 0 r) := by
  refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := |ω|) (α := 2) (r := r) ?_ ?_ ?_ ?_
  · simp
  · simp; norm_num
  · exact Filter.Eventually.of_forall fun x => (norm_coulombKernel_eq ω x).le
  · unfold coulombKernel
    exact (((measurable_norm.pow_const 3).inv.const_mul ω).smul measurable_id).aestronglyMeasurable

/-- A.I3.1: `∫_{B_r} |K| = 4π |ω| r`. -/
theorem integral_norm_coulombKernel_ball (ω : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ x in ball (0 : Pos) r, ‖coulombKernel ω x‖ = 4 * Real.pi * |ω| * r := by
  simp_rw [norm_coulombKernel_eq]
  have := integral_rpow_norm_ball (s := 2) (by norm_num) hr
  rw [integral_const_mul, this]
  norm_num
  ring

end CoulombCutoff

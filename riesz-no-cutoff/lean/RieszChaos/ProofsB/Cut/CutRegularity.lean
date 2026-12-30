module

public import RieszChaos.ProofsB.Cut.CutDefs
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Function
open scoped BigOperators

private theorem cut_measurable_intervalIntegral {X : Type*} [MeasurableSpace X]
    {F : X → ℝ → ℝ} (hF : Measurable (uncurry F)) {h : ℝ} (hh : 0 ≤ h) :
    Measurable (fun x => ∫ u in (0 : ℝ)..h, F x u) := by
  simp_rw [intervalIntegral.integral_of_le hh]
  exact (hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 h))).measurable

/-- Joint measurability of the tapered primitive follows from joint
measurability of the switched multiplier. -/
theorem cut_measurable_P {N : ℕ} {row : ScalesRow}
    {L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ} (hh : 0 ≤ signH row N)
    (hL : ∀ i j, Measurable (fun p : (ℝ × Config N) × ℝ => L p.1.1 i j p.2 p.1.2)) :
    Measurable (uncurry (cutP row L)) := by
  unfold uncurry cutP
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => ?_)
  apply cut_measurable_intervalIntegral _ hh
  exact (measurable_const.sub (measurable_snd.div_const _)).mul (hL i j)

theorem cut_measurable_A {N : ℕ} {row : ScalesRow}
    {L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ} (hh : 0 ≤ signH row N)
    (hL : ∀ i j, Measurable (fun p : (ℝ × Config N) × ℝ => L p.1.1 i j p.2 p.1.2)) :
    Measurable (uncurry (cutA row L)) := by
  unfold uncurry cutA
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => cut_measurable_intervalIntegral (hL i j) hh)

/-- Parametric integration preserves joint regularity of the switched
multiplier, including the fixed affine taper. -/
theorem cut_smooth_P_conditional {N : ℕ} {row : ScalesRow}
    {L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ} (hh : 0 ≤ signH row N)
    (hL : ∀ i j, ContDiff ℝ 1 (fun p : (ℝ × Config N) × ℝ => L p.1.1 i j p.2 p.1.2)) :
    ContDiff ℝ 1 (uncurry (cutP row L)) := by
  unfold uncurry cutP
  refine contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)
  simp_rw [intervalIntegral.integral_of_le hh]
  have hc : ContDiff ℝ 1 (fun p : (ℝ × Config N) × ℝ =>
      (1 - p.2 / signH row N) * L p.1.1 i j p.2 p.1.2) :=
    (contDiff_const.sub (contDiff_snd.div_const _)).mul (hL i j)
  exact hc.parametric_integral isCompact_Icc Ioc_subset_Icc_self
    (measure_Ioc_lt_top (μ := volume)).ne

end RieszChaos.ProofsB

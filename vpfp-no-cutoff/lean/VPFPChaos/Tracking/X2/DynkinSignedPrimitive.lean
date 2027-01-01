module

public import VPFPChaos.Infra.Dynkin.Formula
public import VPFPChaos.Infra.Dynkin.FormulaLim
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# X2: signed Dynkin support definitions and integrating factor

This file contains the integrating-factor identity for an interval primitive and the
bounded-interval-integrability lemma used by the signed Dynkin argument.  It also
defines the shifted integrand and the uniform norm bound used to split the signed
killed Dynkin identity into files of at most 450 lines.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- The signed integrand with an added nonnegative killing shift `Cc`:
`exp(-(A + Cc*t)) * (L ψ - (c + Cc) ψ)` multiplied by `G`. -/
noncomputable def trkX2_shiftedJ
    {U : Type*} [MeasurableSpace U] {N k : ℕ}
    (σ : ℝ) (ψ : (Fin k → Phase) → ℝ)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase)
    (b : ℝ≥0 → Samp U N → Fin k → Pos)
    (c : ℝ≥0 → Samp U N → ℝ) (Cc : ℝ)
    (A : ℝ≥0 → Samp U N → ℝ) (G : Samp U N → ℝ) (u : ℝ) (p : Samp U N) : ℝ :=
  G p * (Real.exp (-(A u.toNNReal p + Cc * (u.toNNReal : ℝ))) *
    (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
      - (c u.toNNReal p + Cc) * ψ (Z u.toNNReal p)))

/-- Uniform pointwise norm bound for `trkX2_shiftedJ` on `[0,t]`. -/
noncomputable def trkX2_shiftedNormBound
    (B : ℝ) (k : ℕ) (K M C σ Cc t : ℝ) : ℝ :=
  Real.exp (2 * Cc * t) *
    (max B 0 * ((k : ℝ) * K * (M + C + 3 * |σ|) + 2 * Cc * K))

/-- Integrating factor for a merely interval-integrable right-hand side. -/
theorem trkX2_exp_mul_primitive {r b F0 : ℝ} (hr : 0 ≤ r) {H F : ℝ → ℝ}
    (hH : IntervalIntegrable H volume 0 r)
    (hF : ∀ a ∈ Icc (0 : ℝ) r, F a = F0 + ∫ s in (0 : ℝ)..a, H s) :
    Real.exp (b * r) * F r - F0 =
      ∫ a in (0 : ℝ)..r, Real.exp (b * a) * (H a + b * F a) := by
  let G (a : ℝ) := F0 + ∫ s in (0 : ℝ)..a, H s
  let e (a : ℝ) := Real.exp (b * a)
  have hzero : (0 : ℝ) ∈ uIcc 0 r := by rw [uIcc_of_le hr]; exact ⟨le_rfl, hr⟩
  have hGac : AbsolutelyContinuousOnInterval G 0 r :=
    ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => F0)).contDiffOn.absolutelyContinuousOnInterval).add
      (hH.absolutelyContinuousOnInterval_intervalIntegral hzero)
  have heac : AbsolutelyContinuousOnInterval e 0 r :=
    (show ContDiff ℝ 1 e from by unfold e; fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have heder (a : ℝ) : HasDerivAt e (b * e a) a := by
    have h := ((hasDerivAt_id a).const_mul b).exp
    convert h using 1 <;> simp [e, mul_comm]
  have hp := heac.integral_deriv_mul_eq_sub hGac
  have hh : (∫ a in (0 : ℝ)..r, deriv e a * G a + e a * deriv G a) =
      ∫ a in (0 : ℝ)..r, Real.exp (b * a) * (H a + b * F a) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hH.ae_hasDerivAt_integral] with a ha hmem
    have hin := uIoc_subset_uIcc hmem
    have hGder : HasDerivAt G (H a) a := by
      simpa [G] using (ha hin 0 hzero).const_add F0
    have hF' := hF a (by simpa [uIcc_of_le hr] using hin)
    rw [(heder a).deriv, hGder.deriv, hF']
    dsimp only [e, G]
    ring
  rw [hh] at hp
  rw [hF r ⟨hr, le_rfl⟩]
  simpa [e, G] using hp.symm

/-- A bounded measurable function of real time (through `toNNReal`) is interval
integrable on every bounded interval. -/
lemma trkX2_shifted_intervalIntegrable_bound {U : Type*} [MeasurableSpace U] {N : ℕ}
    {g : ℝ≥0 → Samp U N → ℝ} {Cg : ℝ}
    (hg : Measurable fun q : ℝ≥0 × Samp U N => g q.1 q.2)
    (hgb : ∀ u p, |g u p| ≤ Cg) (p : Samp U N) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => g u.toNNReal p) volume a b := by
  have hmeas : Measurable fun u : ℝ => g u.toNNReal p :=
    hg.comp (measurable_real_toNNReal.prodMk measurable_const)
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := Cg))
    (hmeas.aestronglyMeasurable) (ae_of_all _ fun u => ?_)
  change ‖g u.toNNReal p‖ ≤ Cg
  rw [Real.norm_eq_abs]
  exact hgb _ _

end VPFPChaos.Tracking.X2

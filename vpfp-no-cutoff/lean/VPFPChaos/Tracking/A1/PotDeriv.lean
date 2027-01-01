module

public import VPFPChaos.Tracking.A1.RadialField
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Block A1: derivative of the radial Newton potential

For a radial density `ρ` supported in the ball of radius `R`, the radial function
`P(r) = ∫₀ᴿ s² ρ(s) / max(r,s) ds` has derivative `-r⁻² ∫₀ʳ s² ρ(s) ds` for `r > 0`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open CoulombCutoff MeasureTheory Set Real Filter
open scoped NNReal ENNReal

/-- Radial potential integral `P(r) = ∫₀ᴿ s² ρ(s) / max(r,s) ds`. -/
noncomputable def trkA1_potInt (ρ : Pos → ℝ) (R r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..R, s ^ 2 * trkA1_prof ρ s / max r s

/-- Splitting formula for `P(r)` for `r > 0`. -/
lemma trkA1_potInt_eq_split {ρ : Pos → ℝ} {R : ℝ} (hρ : trkA1_RadialDensity ρ R)
    {r : ℝ} (hr : 0 < r) :
    trkA1_potInt ρ R r =
      r⁻¹ * (∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s) +
        ∫ s in r..R, s * trkA1_prof ρ s := by
  let f2 : ℝ → ℝ := fun s => s ^ 2 * trkA1_prof ρ s
  let f1 : ℝ → ℝ := fun s => s * trkA1_prof ρ s
  let F : ℝ → ℝ := fun s => s ^ 2 * trkA1_prof ρ s / max r s
  have hf1cont : Continuous f1 := continuous_id.mul hρ.prof_continuous
  have hf2cont : Continuous f2 := (continuous_pow 2).mul hρ.prof_continuous
  have hmaxpos : ∀ s : ℝ, 0 < max r s := fun s =>
    lt_of_lt_of_le hr (le_max_left r s)
  have hFcont : Continuous F := by
    refine Continuous.div hf2cont (continuous_const.max continuous_id) ?_
    intro s
    exact ne_of_gt (hmaxpos s)
  by_cases hle : r ≤ R
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hFcont.intervalIntegrable (μ := volume) 0 r) (hFcont.intervalIntegrable (μ := volume) r R)
    have h1 : (∫ s in (0 : ℝ)..r, F s) = ∫ s in (0 : ℝ)..r, r⁻¹ * f2 s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hr.le] at hs
      have hmax : max r s = r := max_eq_left hs.2
      dsimp only [F, f2]
      rw [hmax]
      ring
    have h2 : (∫ s in r..R, F s) = ∫ s in r..R, f1 s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hle] at hs
      have hmax : max r s = s := max_eq_right hs.1
      have hsne : s ≠ 0 := ne_of_gt (lt_of_lt_of_le hr hs.1)
      dsimp only [F, f1]
      rw [hmax]
      field_simp [hsne]
    have hleft : trkA1_potInt ρ R r =
        (∫ s in (0 : ℝ)..r, F s) + (∫ s in r..R, F s) := by
      unfold trkA1_potInt
      exact hsplit.symm
    rw [hleft, h1, h2, intervalIntegral.integral_const_mul]
  · have hRr : R < r := lt_of_not_ge hle
    have hRnonneg : 0 ≤ R := hρ.nonneg_R
    have hF_eq : (∫ s in (0 : ℝ)..R, F s) = r⁻¹ * ∫ s in (0 : ℝ)..R, f2 s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hRnonneg] at hs
      have hmax : max r s = r := max_eq_left (le_trans hs.2 hRr.le)
      dsimp only [F, f2]
      rw [hmax]
      ring
    have hzero2 : (∫ s in R..r, f2 s) = 0 := by
      rw [intervalIntegral.integral_of_le hRr.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
        dsimp only [f2]
        rw [hρ.prof_eq_zero hs.1, mul_zero]
    have hzero1 : (∫ s in R..r, f1 s) = 0 := by
      rw [intervalIntegral.integral_of_le hRr.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
        dsimp only [f1]
        rw [hρ.prof_eq_zero hs.1, mul_zero]
    have hsplit0 : (∫ s in (0 : ℝ)..r, f2 s) =
        (∫ s in (0 : ℝ)..R, f2 s) + (∫ s in R..r, f2 s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (μ := volume) (hf2cont.intervalIntegrable (μ := volume) 0 R)
        (hf2cont.intervalIntegrable (μ := volume) R r)).symm
    have hsym1 : (∫ s in r..R, f1 s) = -∫ s in R..r, f1 s :=
      intervalIntegral.integral_symm R r
    have hfirst : (∫ s in (0 : ℝ)..r, f2 s) = ∫ s in (0 : ℝ)..R, f2 s := by
      rw [hsplit0, hzero2]
      simp
    have hsecond : (∫ s in r..R, f1 s) = 0 := by
      rw [hsym1, hzero1, neg_zero]
    have hleft : trkA1_potInt ρ R r = ∫ s in (0 : ℝ)..R, F s := rfl
    rw [hleft, hF_eq, hfirst, hsecond, add_zero]

/-- Derivative of the radial potential integral at `r > 0`. -/
lemma trkA1_potInt_hasDerivAt {ρ : Pos → ℝ} {R : ℝ} (hρ : trkA1_RadialDensity ρ R)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u : ℝ => trkA1_potInt ρ R u)
      (-((∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s) / r ^ 2)) r := by
  let f2 : ℝ → ℝ := fun s => s ^ 2 * trkA1_prof ρ s
  let f1 : ℝ → ℝ := fun s => s * trkA1_prof ρ s
  have hf1cont : Continuous f1 := continuous_id.mul hρ.prof_continuous
  have hf2cont : Continuous f2 := (continuous_pow 2).mul hρ.prof_continuous
  have hA : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, f2 s) (f2 r) r :=
    intervalIntegral.integral_hasDerivAt_right (hf2cont.intervalIntegrable (μ := volume) 0 r)
      hf2cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf2cont.continuousAt
  have hB : HasDerivAt (fun u : ℝ => ∫ s in u..R, f1 s) (-f1 r) r :=
    intervalIntegral.integral_hasDerivAt_left (hf1cont.intervalIntegrable (μ := volume) r R)
      hf1cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf1cont.continuousAt
  have hInv : HasDerivAt (fun u : ℝ => u⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
  have hprod := hInv.mul hA
  have hsum := hprod.add hB
  change HasDerivAt (fun u : ℝ => u⁻¹ * (∫ s in (0 : ℝ)..u, f2 s) +
      ∫ s in u..R, f1 s)
    ((-(r ^ 2)⁻¹ * ∫ s in (0 : ℝ)..r, f2 s) + r⁻¹ * f2 r + -f1 r) r at hsum
  have hev : (fun u : ℝ => trkA1_potInt ρ R u) =ᶠ[nhds r]
      (fun u : ℝ => u⁻¹ * (∫ s in (0 : ℝ)..u, f2 s) + ∫ s in u..R, f1 s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu
    exact trkA1_potInt_eq_split hρ hu
  have hderiv := hsum.congr_of_eventuallyEq hev
  convert hderiv using 1
  dsimp only [f2, f1]
  field_simp [hr.ne']
  ring

end VPFPChaos.Tracking.A1

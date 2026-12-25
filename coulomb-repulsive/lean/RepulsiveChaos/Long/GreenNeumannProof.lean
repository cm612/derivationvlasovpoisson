module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Green potential on `[-1,1]` (helper for G5b, `green_neumann`)

For continuous `h` on `ℝ`, `greenF h y = (1-y)/2 * P y - (1+y)/2 * Q y` with
`P y = ∫_{-1}^y (1+z) h z` and `Q y = ∫_1^y (1-z) h z`. It is `C²` on `ℝ`,
vanishes at `±1`, satisfies `-(greenF h)'' = h` everywhere, and on `[-1,1]`
equals the Green integral `∫_{[-1,1]} (1+min y z)(1-max y z)/2 * h z`. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace RepulsiveChaos

open MeasureTheory Set

/-- `∫_{-1}^y (1+z) h z`. -/
noncomputable def greenP (h : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in (-1:ℝ)..y, (1+z) * h z

/-- `∫_1^y (1-z) h z`. -/
noncomputable def greenQ (h : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in (1:ℝ)..y, (1-z) * h z

/-- Green potential of `h` with zero boundary values at `±1`. -/
noncomputable def greenF (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1-y)/2 * greenP h y - (1+y)/2 * greenQ h y

theorem hasDerivAt_greenP {h : ℝ → ℝ} (hh : Continuous h) (y : ℝ) :
    HasDerivAt (greenP h) ((1+y) * h y) y := by
  have hc : Continuous fun z => (1+z) * h z := by fun_prop
  exact (hc.integral_hasStrictDerivAt (-1) y).hasDerivAt

theorem hasDerivAt_greenQ {h : ℝ → ℝ} (hh : Continuous h) (y : ℝ) :
    HasDerivAt (greenQ h) ((1-y) * h y) y := by
  have hc : Continuous fun z => (1-z) * h z := by fun_prop
  exact (hc.integral_hasStrictDerivAt 1 y).hasDerivAt

theorem hasDerivAt_greenF {h : ℝ → ℝ} (hh : Continuous h) (y : ℝ) :
    HasDerivAt (greenF h) (-(greenP h y + greenQ h y)/2) y := by
  have h1 : HasDerivAt (fun y : ℝ => (1-y)/2) (-1/2) y := by
    have := HasDerivAt.div_const (HasDerivAt.const_sub (1:ℝ) (hasDerivAt_id y)) 2
    simpa using this
  have h2 : HasDerivAt (fun y : ℝ => (1+y)/2) (1/2) y := by
    have := HasDerivAt.div_const (HasDerivAt.const_add (1:ℝ) (hasDerivAt_id y)) 2
    simpa using this
  have hF := HasDerivAt.sub (HasDerivAt.mul h1 (hasDerivAt_greenP hh y))
    (HasDerivAt.mul h2 (hasDerivAt_greenQ hh y))
  refine HasDerivAt.congr_deriv hF ?_
  ring

theorem deriv_greenF {h : ℝ → ℝ} (hh : Continuous h) :
    deriv (greenF h) = fun y => -(greenP h y + greenQ h y)/2 :=
  funext fun y => (hasDerivAt_greenF hh y).deriv

theorem hasDerivAt_deriv_greenF {h : ℝ → ℝ} (hh : Continuous h) (y : ℝ) :
    HasDerivAt (deriv (greenF h)) (-h y) y := by
  rw [deriv_greenF hh]
  have hP := hasDerivAt_greenP hh y
  have hQ := hasDerivAt_greenQ hh y
  have hS := HasDerivAt.div_const (HasDerivAt.neg (HasDerivAt.add hP hQ)) 2
  convert hS using 1
  ring

theorem deriv_deriv_greenF {h : ℝ → ℝ} (hh : Continuous h) :
    deriv (deriv (greenF h)) = fun y => -h y :=
  funext fun y => (hasDerivAt_deriv_greenF hh y).deriv

theorem contDiff_two_greenF {h : ℝ → ℝ} (hh : Continuous h) :
    ContDiff ℝ 2 (greenF h) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun y => (hasDerivAt_greenF hh y).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (hasDerivAt_deriv_greenF hh y).differentiableAt, ?_⟩
  rw [deriv_deriv_greenF hh]
  exact (hh.neg)

theorem greenF_neg_one (h : ℝ → ℝ) : greenF h (-1) = 0 := by
  simp [greenF, greenP, greenQ]

theorem greenF_one (h : ℝ → ℝ) : greenF h 1 = 0 := by
  simp [greenF, greenP, greenQ]

/-- The Green integral on `[-1,1]` with the explicit kernel equals `greenF h` on `[-1,1]`. -/
theorem greenF_eq_integral {h : ℝ → ℝ} (hh : Continuous h) {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) :
    ∫ z in Icc (-1:ℝ) 1, (1 + min y z) * (1 - max y z) / 2 * h z = greenF h y := by
  obtain ⟨hy1, hy2⟩ := hy
  have hk : Continuous fun z => (1 + min y z) * (1 - max y z) / 2 * h z := by
    fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (a := -1) (b := y) (c := 1)
      (hk.intervalIntegrable _ _) (hk.intervalIntegrable _ _)]
  have hL : ∫ z in (-1:ℝ)..y, (1 + min y z) * (1 - max y z) / 2 * h z
      = (1 - y) / 2 * greenP h y := by
    unfold greenP
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hy1] at hz
    have hzy : z ≤ y := hz.2
    dsimp only
    rw [min_eq_right hzy, max_eq_left hzy]
    ring
  have hR : ∫ z in y..(1:ℝ), (1 + min y z) * (1 - max y z) / 2 * h z
      = -((1 + y) / 2 * greenQ h y) := by
    unfold greenQ
    have hc : ∫ z in y..(1:ℝ), (1 + min y z) * (1 - max y z) / 2 * h z
        = ∫ z in y..(1:ℝ), (1 + y) / 2 * ((1 - z) * h z) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hy2] at hz
      have hyz : y ≤ z := hz.1
      dsimp only
      rw [min_eq_left hyz, max_eq_right hyz]
      ring
    rw [hc, intervalIntegral.integral_const_mul, intervalIntegral.integral_symm 1 y]
    ring
  rw [hL, hR]
  unfold greenF
  ring

end RepulsiveChaos

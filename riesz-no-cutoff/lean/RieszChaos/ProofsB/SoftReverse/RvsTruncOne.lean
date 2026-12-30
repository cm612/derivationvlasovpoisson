module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- Smooth step `η`: `η = 1` on `(-∞, 0]`, `η = 0` on `[log 2, ∞)`, `0 ≤ η ≤ 1`. -/
noncomputable def rvsTruncEta (s : ℝ) : ℝ := 1 - Real.smoothTransition (s / Real.log 2)

/-- `g₁ x = 1 + ∫_0^x exp s · η s ds` (so `g₁ = exp` on `(-∞, 0]`). -/
noncomputable def rvsTruncG1 (x : ℝ) : ℝ := 1 + ∫ s in (0:ℝ)..x, Real.exp s * rvsTruncEta s

lemma rvsTruncLog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

lemma rvsTruncEta_cont : Continuous rvsTruncEta :=
  continuous_const.sub (Real.smoothTransition.continuous.comp (continuous_id.div_const _))

lemma rvsTruncEta_contDiff : ContDiff ℝ ∞ rvsTruncEta :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _))

lemma rvsTruncEta_one_of_le {s : ℝ} (hs : s ≤ 0) : rvsTruncEta s = 1 := by
  unfold rvsTruncEta
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs rvsTruncLog2_pos.le),
    sub_zero]

lemma rvsTruncEta_zero_of_le {s : ℝ} (hs : Real.log 2 ≤ s) : rvsTruncEta s = 0 := by
  unfold rvsTruncEta
  rw [Real.smoothTransition.one_of_one_le ((one_le_div rvsTruncLog2_pos).2 hs), sub_self]

lemma rvsTruncEta_nonneg (s : ℝ) : 0 ≤ rvsTruncEta s := by
  unfold rvsTruncEta
  linarith [Real.smoothTransition.le_one (s / Real.log 2)]

lemma rvsTruncEta_le_one (s : ℝ) : rvsTruncEta s ≤ 1 := by
  unfold rvsTruncEta
  linarith [Real.smoothTransition.nonneg (s / Real.log 2)]

lemma rvsTruncF_cont : Continuous fun s => Real.exp s * rvsTruncEta s :=
  Real.continuous_exp.mul rvsTruncEta_cont

lemma rvsTruncG1_hasDeriv (x : ℝ) :
    HasDerivAt rvsTruncG1 (Real.exp x * rvsTruncEta x) x :=
  ((rvsTruncF_cont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add 1

lemma rvsTruncG1_differentiable : Differentiable ℝ rvsTruncG1 :=
  fun x => (rvsTruncG1_hasDeriv x).differentiableAt

lemma rvsTruncG1_deriv : deriv rvsTruncG1 = fun x => Real.exp x * rvsTruncEta x :=
  funext fun x => (rvsTruncG1_hasDeriv x).deriv

lemma rvsTruncG1_contDiff : ContDiff ℝ ∞ rvsTruncG1 :=
  contDiff_infty_iff_deriv.2 ⟨rvsTruncG1_differentiable, by
    rw [rvsTruncG1_deriv]
    exact Real.contDiff_exp.mul rvsTruncEta_contDiff⟩

lemma rvsTruncG1_eq_exp {x : ℝ} (hx : x ≤ 0) : rvsTruncG1 x = Real.exp x := by
  unfold rvsTruncG1
  have h : ∫ s in (0:ℝ)..x, Real.exp s * rvsTruncEta s = ∫ s in (0:ℝ)..x, Real.exp s := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_ge hx] at hs
    simp only [rvsTruncEta_one_of_le hs.2, mul_one]
  rw [h, integral_exp]
  simp

lemma rvsTruncG1_const_of_le {x : ℝ} (hx : Real.log 2 ≤ x) :
    rvsTruncG1 x = rvsTruncG1 (Real.log 2) := by
  unfold rvsTruncG1
  congr 1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (rvsTruncF_cont.intervalIntegrable (μ := volume) (0:ℝ) (Real.log 2))
    (rvsTruncF_cont.intervalIntegrable (μ := volume) (Real.log 2) x)
  have hzero : ∫ s in Real.log 2..x, Real.exp s * rvsTruncEta s
      = ∫ s in Real.log 2..x, (0:ℝ) := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_le hx] at hs
    simp only [rvsTruncEta_zero_of_le hs.1, mul_zero]
  rw [hzero, intervalIntegral.integral_zero] at hsplit
  linarith

lemma rvsTruncG1_nonneg (x : ℝ) : 0 ≤ rvsTruncG1 x := by
  by_cases hx : x ≤ 0
  · rw [rvsTruncG1_eq_exp hx]
    exact (Real.exp_pos x).le
  · push_neg at hx
    unfold rvsTruncG1
    have h := intervalIntegral.integral_nonneg (μ := volume) hx.le
      (fun u hu => mul_nonneg (Real.exp_pos u).le (rvsTruncEta_nonneg u))
    linarith

lemma rvsTruncG1_le_exp (x : ℝ) : rvsTruncG1 x ≤ Real.exp x := by
  by_cases hx : x ≤ 0
  · rw [rvsTruncG1_eq_exp hx]
  · push_neg at hx
    unfold rvsTruncG1
    have h : ∫ s in (0:ℝ)..x, Real.exp s * rvsTruncEta s ≤ ∫ s in (0:ℝ)..x, Real.exp s :=
      intervalIntegral.integral_mono_on hx.le
        (rvsTruncF_cont.intervalIntegrable _ _) (Real.continuous_exp.intervalIntegrable _ _)
        (fun u _ => mul_le_of_le_one_right (Real.exp_pos u).le (rvsTruncEta_le_one u))
    rw [integral_exp] at h
    simp only [Real.exp_zero] at h
    linarith

lemma rvsTruncG1_mono : Monotone rvsTruncG1 :=
  monotone_of_deriv_nonneg rvsTruncG1_differentiable fun x => by
    rw [rvsTruncG1_deriv]
    exact mul_nonneg (Real.exp_pos x).le (rvsTruncEta_nonneg x)

lemma rvsTruncG1_le_two (x : ℝ) : rvsTruncG1 x ≤ 2 := by
  calc rvsTruncG1 x ≤ rvsTruncG1 (max x (Real.log 2)) := rvsTruncG1_mono (le_max_left _ _)
    _ = rvsTruncG1 (Real.log 2) := rvsTruncG1_const_of_le (le_max_right _ _)
    _ ≤ Real.exp (Real.log 2) := rvsTruncG1_le_exp _
    _ = 2 := Real.exp_log two_pos

lemma rvsTruncExp_iter (j : ℕ) : iteratedDeriv j Real.exp = Real.exp := by
  rw [iteratedDeriv_eq_iterate]
  exact Real.iter_deriv_exp j

/-- Uniform bound on the `j`-th derivative of `y ↦ exp y · η y`: it is `exp` on `(-∞, 0)`,
zero on `(log 2, ∞)`, and continuous on the compact `[0, log 2]`. -/
lemma rvsTruncH_iter_bdd (j : ℕ) : ∃ C, ∀ x,
    |iteratedDeriv j (fun y => Real.exp y * rvsTruncEta y) x| ≤ C := by
  set H : ℝ → ℝ := fun y => Real.exp y * rvsTruncEta y with hH
  have hHc : ContDiff ℝ ∞ H := Real.contDiff_exp.mul rvsTruncEta_contDiff
  have hlt : (j : WithTop ℕ∞) < ∞ := by exact_mod_cast ENat.coe_lt_top j
  have hcont : Continuous (iteratedDeriv j H) := hHc.continuous_iteratedDeriv j hlt.le
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.log 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 1, fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have hloc : iteratedDeriv j H x = iteratedDeriv j Real.exp x := by
      apply Filter.EventuallyEq.iteratedDeriv_eq j
      filter_upwards [eventually_lt_nhds hx] with y hy
      simp only [hH]
      rw [rvsTruncEta_one_of_le hy.le, mul_one]
    rw [hloc, rvsTruncExp_iter, abs_of_pos (Real.exp_pos x)]
    exact (Real.exp_le_one_iff.2 hx.le).trans (le_max_right _ _)
  rcases le_or_gt x (Real.log 2) with hx2 | hx2
  · have := hM x ⟨hx, hx2⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have hloc : iteratedDeriv j H x = iteratedDeriv j (fun _ : ℝ => (0:ℝ)) x := by
      apply Filter.EventuallyEq.iteratedDeriv_eq j
      filter_upwards [eventually_gt_nhds hx2] with y hy
      simp only [hH]
      rw [rvsTruncEta_zero_of_le hy.le, mul_zero]
    have h0 : iteratedDeriv j (fun _ : ℝ => (0:ℝ)) x = 0 := iteratedDeriv_const_zero
    rw [hloc, h0, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

/-- G4 `rvs_trunc`, the case `A = 1` (`T1`): the smooth truncation `g₁`. -/
theorem rvsTruncOne_spec :
    ContDiff ℝ ∞ rvsTruncG1 ∧
    (∀ x, HasDerivAt rvsTruncG1 (Real.exp x * rvsTruncEta x) x) ∧
    (∀ x, x ≤ 0 → rvsTruncG1 x = Real.exp x) ∧
    (∀ x, 0 ≤ rvsTruncG1 x ∧ rvsTruncG1 x ≤ Real.exp x) ∧
    Monotone rvsTruncG1 ∧
    (∀ x, rvsTruncG1 x ≤ 2) ∧
    (∀ x, Real.log 2 ≤ x → rvsTruncG1 x = rvsTruncG1 (Real.log 2)) ∧
    ∃ C, ∀ k ≤ 3, ∀ x, |iteratedDeriv k rvsTruncG1 x| ≤ C := by
  refine ⟨rvsTruncG1_contDiff, rvsTruncG1_hasDeriv, fun x hx => rvsTruncG1_eq_exp hx,
    fun x => ⟨rvsTruncG1_nonneg x, rvsTruncG1_le_exp x⟩, rvsTruncG1_mono, rvsTruncG1_le_two,
    fun x hx => rvsTruncG1_const_of_le hx, ?_⟩
  obtain ⟨C0, h0⟩ := rvsTruncH_iter_bdd 0
  obtain ⟨C1, h1⟩ := rvsTruncH_iter_bdd 1
  obtain ⟨C2, h2⟩ := rvsTruncH_iter_bdd 2
  refine ⟨2 + |C0| + |C1| + |C2|, fun k hk x => ?_⟩
  interval_cases k
  · rw [iteratedDeriv_zero, abs_of_nonneg (rvsTruncG1_nonneg x)]
    linarith [rvsTruncG1_le_two x, abs_nonneg C0, abs_nonneg C1, abs_nonneg C2]
  · rw [iteratedDeriv_one, rvsTruncG1_deriv]
    have := h0 x
    rw [iteratedDeriv_zero] at this
    beta_reduce at this ⊢
    linarith [le_abs_self C0, abs_nonneg C1, abs_nonneg C2]
  · rw [show (2:ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', rvsTruncG1_deriv]
    have := h1 x
    linarith [le_abs_self C1, abs_nonneg C0, abs_nonneg C2]
  · rw [show (3:ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', rvsTruncG1_deriv]
    have := h2 x
    linarith [le_abs_self C2, abs_nonneg C0, abs_nonneg C1]

end RieszChaos.ProofsB

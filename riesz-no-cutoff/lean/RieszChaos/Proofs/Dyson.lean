module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Dyson (Picard) series for a linear ODE in a complete normed algebra (task 1(i))

For a continuous `T : ℝ → 𝔸` with `‖T r‖ ≤ M`, the terms
`D₀ = 1`, `D_{n+1}(t) = -∫_a^t T r * D_n(r) dr` satisfy
`‖D_n(t)‖ ≤ ‖1‖ (M|t-a|)^n / n!` and their sum `W` solves `W' = -T W`, `W(a) = 1`.
-/

@[expose] public section

namespace RieszChaos.Proofs

open MeasureTheory Filter Topology
open scoped NNReal

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The Dyson terms `D_n(t)` based at `a`. -/
noncomputable def pr_dyson (T : ℝ → 𝔸) (a : ℝ) : ℕ → ℝ → 𝔸
  | 0 => fun _ => 1
  | n + 1 => fun t => -∫ r in a..t, T r * pr_dyson T a n r

/-- Continuity of the Dyson terms when `T` is continuous. -/
theorem pr_dyson_continuous {T : ℝ → 𝔸} (hT : Continuous T) (a : ℝ) (n : ℕ) :
    Continuous (pr_dyson T a n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hg : Continuous fun r => T r * pr_dyson T a n r := hT.mul ih
    have hprim : Continuous fun t => ∫ r in a..t, T r * pr_dyson T a n r :=
      intervalIntegral.continuous_primitive (fun x y => hg.intervalIntegrable x y) a
    exact hprim.neg

/-- Derivative of the `(n+1)`-st Dyson term. -/
theorem pr_dyson_hasDerivAt {T : ℝ → 𝔸} (hT : Continuous T) (a : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (pr_dyson T a (n + 1)) (-(T t * pr_dyson T a n t)) t := by
  have hg : Continuous fun r => T r * pr_dyson T a n r :=
    hT.mul (pr_dyson_continuous hT a n)
  have h := (hg.integral_hasStrictDerivAt a t).hasDerivAt
  exact h.neg

/-- `|∫_a^t C |r-a|^n dr| = C |t-a|^{n+1}/(n+1)` for `C ≥ 0`. -/
theorem pr_abs_integral_pow_eq (C a t : ℝ) (n : ℕ) (hC : 0 ≤ C) :
    |∫ r in a..t, C * |r - a| ^ n| = C * (|t - a| ^ (n + 1) / (n + 1)) := by
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hC,
    intervalIntegral.abs_integral_eq_abs_integral_uIoc, integral_pow_abs_sub_uIoc,
    abs_of_nonneg (by positivity)]

/-- Norm bound for the Dyson terms: `‖D_n(t)‖ ≤ ‖1‖ (M|t-a|)^n / n!`. -/
theorem pr_dyson_norm_le {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M)
    (a : ℝ) (n : ℕ) (t : ℝ) :
    ‖pr_dyson T a n t‖ ≤ ‖(1 : 𝔸)‖ * (M * |t - a|) ^ n / n.factorial := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a)
  induction n generalizing t with
  | zero => simp [pr_dyson]
  | succ n ih =>
    show ‖-∫ r in a..t, T r * pr_dyson T a n r‖ ≤ _
    rw [norm_neg]
    have hg : Continuous fun r : ℝ => (‖(1 : 𝔸)‖ * M ^ (n + 1) / n.factorial) * |r - a| ^ n :=
      continuous_const.mul ((continuous_id.sub continuous_const).abs.pow n)
    have key : ‖∫ r in a..t, T r * pr_dyson T a n r‖ ≤
        |∫ r in a..t, (‖(1 : 𝔸)‖ * M ^ (n + 1) / n.factorial) * |r - a| ^ n| := by
      apply intervalIntegral.norm_integral_le_abs_of_norm_le
      · refine Filter.Eventually.of_forall (fun r => ?_)
        calc ‖T r * pr_dyson T a n r‖ ≤ ‖T r‖ * ‖pr_dyson T a n r‖ := norm_mul_le _ _
          _ ≤ M * (‖(1 : 𝔸)‖ * (M * |r - a|) ^ n / n.factorial) :=
            mul_le_mul (hM r) (ih r) (norm_nonneg _) hM0
          _ = (‖(1 : 𝔸)‖ * M ^ (n + 1) / n.factorial) * |r - a| ^ n := by
            rw [mul_pow]; ring
      · exact hg.intervalIntegrable _ _
    refine key.trans (le_of_eq ?_)
    rw [pr_abs_integral_pow_eq _ a t n (by positivity)]
    rw [Nat.factorial_succ, mul_pow]
    push_cast
    field_simp

/-- The Dyson terms are summable at every point (global, from the norm bound). -/
theorem pr_dyson_summable {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M)
    (a : ℝ) (s : ℝ) : Summable fun n => pr_dyson T a n s := by
  refine Summable.of_norm_bounded
    (((Real.summable_pow_div_factorial (M * |s - a|)).mul_left ‖(1 : 𝔸)‖)) (fun n => ?_)
  have h := pr_dyson_norm_le hT hM a n s
  calc ‖pr_dyson T a n s‖ ≤ ‖(1 : 𝔸)‖ * (M * |s - a|) ^ n / n.factorial := h
    _ = ‖(1 : 𝔸)‖ * ((M * |s - a|) ^ n / n.factorial) := by ring

/-- Derivative of the shifted Dyson series `∑_n D_{n+1}`, with derivative `-∑ T D_n`. -/
theorem pr_dyson_shift_hasDerivAt {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ}
    (hM : ∀ r, ‖T r‖ ≤ M) (a : ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑' n, pr_dyson T a (n + 1) s)
      (∑' n, -(T t * pr_dyson T a n t)) t := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a)
  set R : ℝ := |t - a| + 1 with hR
  have hRpos : 0 < R := by positivity
  set u : ℕ → ℝ := fun n => (M * ‖(1 : 𝔸)‖) * ((M * R) ^ n / n.factorial) with hu_def
  have hu : Summable u :=
    (Real.summable_pow_div_factorial (M * R)).mul_left (M * ‖(1 : 𝔸)‖)
  have hbound : ∀ n, ∀ y ∈ Metric.ball a R, ‖-(T y * pr_dyson T a n y)‖ ≤ u n := by
    intro n y hy
    have hyR : |y - a| ≤ R := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      linarith
    rw [norm_neg]
    calc ‖T y * pr_dyson T a n y‖ ≤ ‖T y‖ * ‖pr_dyson T a n y‖ := norm_mul_le _ _
      _ ≤ M * (‖(1 : 𝔸)‖ * (M * |y - a|) ^ n / n.factorial) :=
        mul_le_mul (hM y) (pr_dyson_norm_le hT hM a n y) (norm_nonneg _) hM0
      _ ≤ M * (‖(1 : 𝔸)‖ * (M * R) ^ n / n.factorial) := by
        gcongr
      _ = u n := by rw [hu_def]; ring
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n => pr_dyson T a (n + 1))
    (g' := fun n y => -(T y * pr_dyson T a n y)) (u := u) hu Metric.isOpen_ball
    (convex_ball a R).isPreconnected
    (fun n y _ => pr_dyson_hasDerivAt hT a n y) hbound
    (y₀ := t) (Metric.mem_ball.2 (by rw [Real.dist_eq]; linarith))
    ((summable_nat_add_iff 1).2 (pr_dyson_summable hT hM a t))
    (Metric.mem_ball.2 (by rw [Real.dist_eq]; linarith))
  exact hd

/-- The Dyson sum `W(t) = ∑_n D_n(t)` solves `W' = -T W` with `W(a) = 1`. -/
theorem pr_W_hasDerivAt {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M)
    (a : ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑' n, pr_dyson T a n s) (-(T t * ∑' n, pr_dyson T a n t)) t := by
  have hfun : (fun s => ∑' n, pr_dyson T a n s) = fun s => 1 + ∑' n, pr_dyson T a (n + 1) s := by
    funext s
    rw [(pr_dyson_summable hT hM a s).tsum_eq_zero_add]
    rfl
  have hd := (pr_dyson_shift_hasDerivAt hT hM a t).const_add 1
  rw [hfun]
  convert hd using 1
  rw [tsum_neg, (pr_dyson_summable hT hM a t).tsum_mul_left (T t)]

/-- The Dyson sum equals `1` at the base point. -/
theorem pr_W_at_base (T : ℝ → 𝔸) (a : ℝ) : ∑' n, pr_dyson T a n a = 1 := by
  rw [tsum_eq_single 0]
  · simp [pr_dyson]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [pr_dyson]

/-- Integral form: `W t = 1 - ∫_a^t T r W r dr`, for continuous `T` with bound `M`. -/
theorem pr_W_integral_eq {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M)
    (a : ℝ) (t : ℝ) :
    ∑' n, pr_dyson T a n t = 1 - ∫ r in a..t, T r * ∑' n, pr_dyson T a n r := by
  have hW : Continuous fun s => ∑' n, pr_dyson T a n s :=
    continuous_iff_continuousAt.2 fun x => (pr_W_hasDerivAt hT hM a x).continuousAt
  have hderiv : ∀ x ∈ Set.uIcc a t,
      HasDerivAt (fun s => ∑' n, pr_dyson T a n s) (-(T x * ∑' n, pr_dyson T a n x)) x :=
    fun x _ => pr_W_hasDerivAt hT hM a x
  have hcont : Continuous fun r => T r * ∑' n, pr_dyson T a n r := hT.mul hW
  have hint : IntervalIntegrable (fun r => -(T r * ∑' n, pr_dyson T a n r)) volume a t :=
    hcont.neg.intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg, pr_W_at_base] at h
  have h' := congrArg (fun x => x + (1 : 𝔸)) h
  simp only [sub_add_cancel] at h'
  rw [← h']
  abel

end RieszChaos.Proofs

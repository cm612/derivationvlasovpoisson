module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Group G1, G2: comparison lemmas (blueprint `HIERARCHY.md`, section 6)

Pure real analysis, independent of the interaction:

* `logistic_bound`: the closed form `y(t) = y_0 e^{Ct}/(1 + y_0 - y_0 e^{Ct})` of the logistic
  solution of `y' = C y (1 + y)` stays below `2 y_0` up to the time `T_0`;
* `gronwall_int`: the integral Gronwall inequality for one-sided inequalities, proved by iterating
  the inequality (the exponential series), with only measurability and boundedness of `u`;
* `descending_comparison`: the descending induction on `k` comparing the marginal bounds `Y_k`
  with the powers `y(t)^k`, using `gronwall_int` for `Y_k - y^k`.

The logistic formula is only controlled on `[0, T]`; in `descending_comparison` it is composed with the
projection `t ↦ max 0 (min t T)`, which makes the comparison function continuous and bounded on `ℝ`.

Main declarations: `logistic_bound`, `gronwall_int`, `descending_comparison`.
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open MeasureTheory Set Filter Topology

/-- A measurable real function bounded by `B` in absolute value is interval integrable. -/
theorem intervalIntegrable_of_measurable_bdd {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine IntervalIntegrable.mono_fun (f := fun _ : ℝ => B) (g := f) intervalIntegrable_const
    hf.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  simp only [Real.norm_eq_abs]
  exact (hB x).trans (le_abs_self B)

/-- The logistic closed form `y_0 e^{Ct}/(1 + y_0 - y_0 e^{Ct})` (solution of `y' = C y (1 + y)`, `y(0) = y_0`). -/
noncomputable def logisticY (C y0 t : ℝ) : ℝ := y0 * Real.exp (C * t) / (1 + y0 - y0 * Real.exp (C * t))

/-- An algebraic identity for the logistic threshold `X = 2(1 + y_0)/(1 + 2 y_0)`. -/
theorem logistic_key (y0 : ℝ) (hy0 : 0 < y0) :
    y0 * (2 * (1 + y0) / (1 + 2 * y0)) * (1 + 2 * y0) = 2 * y0 * (1 + y0) := by
  have hne : (1 + 2 * y0) ≠ 0 := (by linarith : (0:ℝ) < 1 + 2 * y0).ne'
  field_simp

/-- On the range `0 ≤ t ≤ log(2(1+y_0)/(1+2y_0))/C`, `e^{Ct} ≤ 2(1+y_0)/(1+2y_0)`. -/
theorem logistic_exp_le (C y0 : ℝ) (hC : 0 < C) (hy0 : 0 < y0) (t : ℝ)
    (ht : t ≤ Real.log (2 * (1 + y0) / (1 + 2 * y0)) / C) :
    Real.exp (C * t) ≤ 2 * (1 + y0) / (1 + 2 * y0) := by
  have hX : 0 < 2 * (1 + y0) / (1 + 2 * y0) := by positivity
  have hCt : C * t ≤ Real.log (2 * (1 + y0) / (1 + 2 * y0)) := by
    rw [mul_comm C t]
    exact (le_div_iff₀ hC).1 ht
  calc Real.exp (C * t) ≤ Real.exp (Real.log (2 * (1 + y0) / (1 + 2 * y0))) := Real.exp_le_exp.2 hCt
    _ = 2 * (1 + y0) / (1 + 2 * y0) := Real.exp_log hX

/-- The denominator `1 + y_0 - y_0 e^{Ct}` of the logistic formula is positive on the range. -/
theorem logistic_denom_pos (C y0 : ℝ) (hC : 0 < C) (hy0 : 0 < y0) (t : ℝ)
    (ht : t ≤ Real.log (2 * (1 + y0) / (1 + 2 * y0)) / C) :
    0 < 1 + y0 - y0 * Real.exp (C * t) := by
  have hexp := logistic_exp_le C y0 hC hy0 t ht
  have key := logistic_key y0 hy0
  have h1 : y0 * Real.exp (C * t) ≤ y0 * (2 * (1 + y0) / (1 + 2 * y0)) :=
    mul_le_mul_of_nonneg_left hexp hy0.le
  have h3 : 0 < (1 + y0 - y0 * Real.exp (C * t)) * (1 + 2 * y0) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 1 + 2 * y0)]
  exact (pos_iff_pos_of_mul_pos h3).2 (by positivity)

/-- **Logistic bound** (paper L510-520, item G1). The closed form stays below `2 y_0` on `[0, T_0]`. -/
theorem logistic_bound (C y0 : ℝ) (hC : 0 < C) (hy0 : 0 < y0) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t ≤ Real.log (2 * (1 + y0) / (1 + 2 * y0)) / C) :
    y0 * Real.exp (C * t) / (1 + y0 - y0 * Real.exp (C * t)) ≤ 2 * y0 := by
  have hexp := logistic_exp_le C y0 hC hy0 t ht
  have hden := logistic_denom_pos C y0 hC hy0 t ht
  have key := logistic_key y0 hy0
  rw [div_le_iff₀ hden]
  nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : (0:ℝ) ≤ y0 * (1 + 2 * y0))]

/-- The map `s ↦ C s` has derivative `C`. -/
theorem hasDerivAt_const_mul_id (C x : ℝ) : HasDerivAt (fun s : ℝ => C * s) C x := by
  simpa using (hasDerivAt_id x).const_mul C

/-- Derivative of the logistic closed form: `y' = C y (1 + y)` wherever the denominator is positive. -/
theorem logisticY_hasDerivAt (C y0 t : ℝ) (hD : 0 < 1 + y0 - y0 * Real.exp (C * t)) :
    HasDerivAt (logisticY C y0) (C * logisticY C y0 t * (1 + logisticY C y0 t)) t := by
  have hE : HasDerivAt (fun s => y0 * Real.exp (C * s)) (y0 * (Real.exp (C * t) * C)) t :=
    ((hasDerivAt_const_mul_id C t).exp).const_mul y0
  have hDe : HasDerivAt (fun s => 1 + y0 - y0 * Real.exp (C * s))
      (-(y0 * (Real.exp (C * t) * C))) t := hE.const_sub (1 + y0)
  have h := hE.div hDe hD.ne'
  unfold logisticY
  convert h using 1
  field_simp
  ring

/-- Power of a solution of `y' = C y (1 + y)`: `(y^{m+1})' = C (m+1) (y^{m+1} + y^{m+2})`. -/
theorem hasDerivAt_pow_logistic (C : ℝ) {f : ℝ → ℝ} {x : ℝ} (hf : HasDerivAt f (C * f x * (1 + f x)) x)
    (m : ℕ) :
    HasDerivAt (fun s => f s ^ (m + 1)) (C * ((m + 1 : ℕ) : ℝ) * (f x ^ (m + 1) + f x ^ (m + 1 + 1))) x := by
  have h := hf.pow (m + 1)
  convert h using 1
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

/-- The integral form of the logistic ODE for powers: `∫_0^t C k (y^k + y^{k+1}) = y(t)^k - y(0)^k`, `k ≥ 1`. -/
theorem logisticY_pow_integral (C y0 : ℝ) (k : ℕ) (hk : 1 ≤ k) {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hD : ∀ x ∈ Icc (0:ℝ) T, 0 < 1 + y0 - y0 * Real.exp (C * x)) :
    ∫ s in (0:ℝ)..t, C * k * (logisticY C y0 s ^ k + logisticY C y0 s ^ (k + 1)) =
      logisticY C y0 t ^ k - logisticY C y0 0 ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hsub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right htT
  have hderiv : ∀ x ∈ uIcc (0:ℝ) t, HasDerivAt (fun s => logisticY C y0 s ^ (m + 1))
      (C * ((m + 1 : ℕ) : ℝ) * (logisticY C y0 x ^ (m + 1) + logisticY C y0 x ^ (m + 1 + 1))) x := by
    intro x hx
    rw [uIcc_of_le ht0] at hx
    exact hasDerivAt_pow_logistic C (logisticY_hasDerivAt C y0 x (hD x (hsub hx))) m
  have hcont : ContinuousOn (fun x => C * ((m + 1 : ℕ) : ℝ) *
      (logisticY C y0 x ^ (m + 1) + logisticY C y0 x ^ (m + 1 + 1))) (uIcc (0:ℝ) t) := by
    intro x hx
    rw [uIcc_of_le ht0] at hx
    have hc : ContinuousAt (logisticY C y0) x :=
      (logisticY_hasDerivAt C y0 x (hD x (hsub hx))).continuousAt
    exact (continuousAt_const.mul ((hc.pow (m + 1)).add (hc.pow (m + 1 + 1)))).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Derivative of one term of the exponential series integrated from `0`: `(C s)^{j+1}/(j+1)!`. -/
theorem hasDerivAt_pow_div_factorial_aux (C x : ℝ) (j : ℕ) :
    HasDerivAt (fun s => (C * s) ^ (j + 1) / ((j + 1).factorial : ℝ))
      (C * ((C * x) ^ j / (j.factorial : ℝ))) x := by
  have h := ((hasDerivAt_const_mul_id C x).pow (j + 1)).div_const ((j + 1).factorial : ℝ)
  convert h using 1
  simp only [Nat.add_sub_cancel]
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- Antiderivative of the iterated integrand: the sum of the `(C s)^{j+1}/(j+1)!` terms. -/
theorem integral_series_step (C u0 Cu : ℝ) (n : ℕ) (t : ℝ) :
    ∫ s in (0:ℝ)..t, C * (u0 * ∑ j ∈ Finset.range n, (C * s) ^ j / (j.factorial : ℝ)
        + Cu * ((C * s) ^ n / (n.factorial : ℝ))) =
      (u0 * ∑ j ∈ Finset.range n, (C * t) ^ (j + 1) / ((j + 1).factorial : ℝ)
        + Cu * ((C * t) ^ (n + 1) / ((n + 1).factorial : ℝ))) -
      (u0 * ∑ j ∈ Finset.range n, (C * 0) ^ (j + 1) / ((j + 1).factorial : ℝ)
        + Cu * ((C * 0) ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => u0 * ∑ j ∈ Finset.range n, (C * s) ^ (j + 1) / ((j + 1).factorial : ℝ)
      + Cu * ((C * s) ^ (n + 1) / ((n + 1).factorial : ℝ))) (fun x _ => ?_) ?_
  · have hS : HasDerivAt (fun s => ∑ j ∈ Finset.range n, (C * s) ^ (j + 1) / ((j + 1).factorial : ℝ))
        (∑ j ∈ Finset.range n, C * ((C * x) ^ j / (j.factorial : ℝ))) x :=
      HasDerivAt.fun_sum (fun j _ => hasDerivAt_pow_div_factorial_aux C x j)
    have hA := (hS.const_mul u0).add ((hasDerivAt_pow_div_factorial_aux C x n).const_mul Cu)
    convert hA using 1
    rw [← Finset.mul_sum]
    ring
  · exact (by fun_prop : Continuous fun s : ℝ => C * (u0 * ∑ j ∈ Finset.range n, (C * s) ^ j / (j.factorial : ℝ)
        + Cu * ((C * s) ^ n / (n.factorial : ℝ)))).intervalIntegrable 0 t

/-- **Integral Gronwall inequality** (paper, item G1). Only measurability and boundedness of `u` are used.
The iteration: `u(t) ≤ u_0 ∑_{j<n} (Ct)^j/j! + C_u (Ct)^n/n!` for all `n`, then `n → ∞`. -/
theorem gronwall_int (C : ℝ) (hC : 0 ≤ C) {u : ℝ → ℝ} (hum : Measurable u) {Cu : ℝ} (hub : ∀ t, |u t| ≤ Cu) {T : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ u 0 + ∫ s in (0 : ℝ)..t, C * u s) : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ u 0 * Real.exp (C * t) := by
  have hbdd : ∀ x, |C * u x| ≤ |C| * Cu := fun x => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hub x) (abs_nonneg C)
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) T, u t ≤ u 0 * ∑ j ∈ Finset.range n, (C * t) ^ j / (j.factorial : ℝ)
      + Cu * ((C * t) ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro t _
      simpa using (le_abs_self (u t)).trans (hub t)
    | succ n ih =>
      intro t ht
      have hle : ∫ s in (0:ℝ)..t, C * u s ≤ ∫ s in (0:ℝ)..t, C * (u 0 *
          ∑ j ∈ Finset.range n, (C * s) ^ j / (j.factorial : ℝ) + Cu * ((C * s) ^ n / (n.factorial : ℝ))) := by
        refine intervalIntegral.integral_mono_on ht.1
          (intervalIntegrable_of_measurable_bdd (hum.const_mul C) hbdd 0 t) ?_ ?_
        · exact (by fun_prop : Continuous fun s : ℝ => C * (u 0 *
            ∑ j ∈ Finset.range n, (C * s) ^ j / (j.factorial : ℝ)
            + Cu * ((C * s) ^ n / (n.factorial : ℝ)))).intervalIntegrable 0 t
        · intro x hx
          exact mul_le_mul_of_nonneg_left (ih x ⟨hx.1, hx.2.trans ht.2⟩) hC
      have hA0 : u 0 * ∑ j ∈ Finset.range n, (C * 0) ^ (j + 1) / ((j + 1).factorial : ℝ)
          + Cu * ((C * 0) ^ (n + 1) / ((n + 1).factorial : ℝ)) = 0 := by
        simp
      rw [integral_series_step, hA0, sub_zero] at hle
      have hu := h t ht
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [mul_add, mul_one]
      linarith
  intro t ht
  have hexp : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, (C * t) ^ j / (j.factorial : ℝ)) atTop
      (𝓝 (Real.exp (C * t))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (C * t)).tendsto_sum_nat
  have hlim : Tendsto (fun n : ℕ => u 0 * ∑ j ∈ Finset.range n, (C * t) ^ j / (j.factorial : ℝ)
      + Cu * ((C * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 (u 0 * Real.exp (C * t) + Cu * 0)) :=
    (hexp.const_mul (u 0)).add ((FloorSemiring.tendsto_pow_div_factorial_atTop (C * t)).const_mul Cu)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => hiter n t ht)

/-- The logistic closed form composed with the projection `s ↦ max 0 (min s T)` onto `[0, T]`: it is continuous
and bounded on `ℝ` and coincides with `logisticY` on `[0, T]`. -/
noncomputable def logisticProj (C y0 T s : ℝ) : ℝ := logisticY C y0 (max 0 (min s T))

/-- **Descending comparison** (paper L510-520, item G2). With `Y_k` bounded, measurable, `Y_k(0) ≤ y_0^k`,
`Y_{N+1} = 0` and the integrated inequality `Y_k(t) - Y_k(s) ≤ ∫_s^t C k (Y_k + Y_{k+1})` on `[0, T]`,
`Y_k(t) ≤ (2 y_0)^k` for `t ≤ T ≤ T_0`. Descending induction on `k` from `N + 1`, with `gronwall_int` applied to
`Y_k - y^k` (where `y` is the projected logistic function `logisticProj`). -/
theorem descending_comparison (N : ℕ) (C y0 : ℝ) (hC : 0 < C) (hy0 : 1 ≤ y0) (Y : ℕ → ℝ → ℝ) {CY : ℝ}
    (hYm : ∀ k, Measurable (Y k)) (hYb : ∀ k t, |Y k t| ≤ CY) (hY0 : ∀ k, 1 ≤ k → k ≤ N → Y k 0 ≤ y0 ^ k)
    (hYN : ∀ t, Y (N + 1) t = 0) (hYnn : ∀ k t, 0 ≤ Y k t) {T : ℝ}
    (hY : ∀ k, 1 ≤ k → k ≤ N → ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      Y k t - Y k s ≤ ∫ u in s..t, C * k * (Y k u + Y (k + 1) u))
    (hT : T ≤ Real.log (2 * (1 + y0) / (1 + 2 * y0)) / C) :
    ∀ k, 1 ≤ k → k ≤ N → ∀ t, 0 ≤ t → t ≤ T → Y k t ≤ (2 * y0) ^ k := by
  rcases lt_or_ge T 0 with hT0 | hT0
  · intro k _ _ t ht0 htT
    linarith
  have hy0pos : 0 < y0 := by linarith
  have hD : ∀ x ∈ Icc (0:ℝ) T, 0 < 1 + y0 - y0 * Real.exp (C * x) := fun x hx =>
    logistic_denom_pos C y0 hC hy0pos x (hx.2.trans hT)
  have hτmem : ∀ s : ℝ, max 0 (min s T) ∈ Icc (0:ℝ) T := fun s =>
    ⟨le_max_left _ _, max_le hT0 (min_le_right _ _)⟩
  have hYhc : Continuous (logisticProj C y0 T) := by
    have hcont : ContinuousOn (logisticY C y0) (Icc (0:ℝ) T) := fun x hx =>
      (logisticY_hasDerivAt C y0 x (hD x hx)).continuousAt.continuousWithinAt
    exact hcont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hτmem
  have hYh_nn : ∀ s, 0 ≤ logisticProj C y0 T s := fun s => by
    unfold logisticProj logisticY
    exact div_nonneg (by positivity) (hD _ (hτmem s)).le
  have hYh_le : ∀ s, logisticProj C y0 T s ≤ 2 * y0 := fun s => by
    unfold logisticProj
    exact logistic_bound C y0 hC hy0pos _ (hτmem s).1 ((hτmem s).2.trans hT)
  have hYh_pow_bdd : ∀ (k : ℕ) (s : ℝ), |logisticProj C y0 T s ^ k| ≤ (2 * y0) ^ k := fun k s => by
    rw [abs_of_nonneg (pow_nonneg (hYh_nn s) k)]
    exact pow_le_pow_left₀ (hYh_nn s) (hYh_le s) k
  have hYh_eq : ∀ s ∈ Icc (0:ℝ) T, logisticProj C y0 T s = logisticY C y0 s := by
    intro s hs
    unfold logisticProj
    rw [min_eq_left hs.2, max_eq_right hs.1]
  have hFTC : ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Icc (0:ℝ) T,
      ∫ s in (0:ℝ)..t, C * k * (logisticProj C y0 T s ^ k + logisticProj C y0 T s ^ (k + 1)) =
        logisticProj C y0 T t ^ k - logisticProj C y0 T 0 ^ k := by
    intro k hk t ht
    have hcongr : ∫ s in (0:ℝ)..t, C * k * (logisticProj C y0 T s ^ k + logisticProj C y0 T s ^ (k + 1)) =
        ∫ s in (0:ℝ)..t, C * k * (logisticY C y0 s ^ k + logisticY C y0 s ^ (k + 1)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      simp only [hYh_eq s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hcongr, logisticY_pow_integral C y0 k hk ht.1 ht.2 hD, hYh_eq t ht, hYh_eq 0 ⟨le_rfl, hT0⟩]
  have hmain : ∀ m k : ℕ, k + m = N + 1 → 1 ≤ k → ∀ s ∈ Icc (0:ℝ) T, Y k s ≤ logisticProj C y0 T s ^ k := by
    intro m
    induction m with
    | zero =>
      intro k hk _ s _
      have hk' : k = N + 1 := by omega
      subst hk'
      rw [hYN s]
      exact pow_nonneg (hYh_nn s) _
    | succ m ih =>
      intro k hk hk1
      have hkN : k ≤ N := by omega
      have hIH : ∀ s ∈ Icc (0:ℝ) T, Y (k + 1) s ≤ logisticProj C y0 T s ^ (k + 1) :=
        ih (k + 1) (by omega) (by omega)
      obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, ∀ s, u s = Y k s - logisticProj C y0 T s ^ k :=
        ⟨fun s => Y k s - logisticProj C y0 T s ^ k, fun s => rfl⟩
      have hum : Measurable u := by
        have hfun : u = fun s => Y k s - logisticProj C y0 T s ^ k := funext hu
        rw [hfun]
        exact (hYm k).sub (hYhc.measurable.pow_const k)
      have hub : ∀ t, |u t| ≤ CY + (2 * y0) ^ k := fun t => by
        rw [hu]
        have h1 := abs_le.1 (hYb k t)
        have h2 := abs_le.1 (hYh_pow_bdd k t)
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have hCk : 0 ≤ C * k := mul_nonneg hC.le (Nat.cast_nonneg k)
      have hG : ∀ t ∈ Icc (0:ℝ) T, u t ≤ u 0 + ∫ s in (0:ℝ)..t, C * k * u s := by
        intro t ht
        have hb1 : ∀ s, |C * k * (Y k s + Y (k + 1) s)| ≤ |C * k| * (2 * CY) := fun s => by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (abs_add_le _ _).trans (by linarith [hYb k s, hYb (k + 1) s])
        have hc1 : IntervalIntegrable (fun s => C * k * (Y k s + Y (k + 1) s)) volume 0 t :=
          intervalIntegrable_of_measurable_bdd (measurable_const.mul ((hYm k).add (hYm (k + 1)))) hb1 0 t
        have hc2 : IntervalIntegrable (fun s => C * k *
            (logisticProj C y0 T s ^ k + logisticProj C y0 T s ^ (k + 1))) volume 0 t :=
          (Continuous.mul continuous_const ((hYhc.pow k).add (hYhc.pow (k + 1)))).intervalIntegrable 0 t
        have hc3 : IntervalIntegrable (fun s => C * k * u s) volume 0 t :=
          intervalIntegrable_of_measurable_bdd (hum.const_mul (C * k)) (B := |C * k| * (CY + (2 * y0) ^ k))
            (fun s => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hub s) (abs_nonneg _)) 0 t
        have hmono : ∫ s in (0:ℝ)..t, (C * k * (Y k s + Y (k + 1) s) -
            C * k * (logisticProj C y0 T s ^ k + logisticProj C y0 T s ^ (k + 1))) ≤
            ∫ s in (0:ℝ)..t, C * k * u s := by
          refine intervalIntegral.integral_mono_on ht.1 (hc1.sub hc2) hc3 ?_
          intro s hs
          have hs' : s ∈ Icc (0:ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
          have hIHs := hIH s hs'
          rw [hu]
          nlinarith [mul_nonneg hCk (sub_nonneg.2 hIHs)]
        rw [intervalIntegral.integral_sub hc1 hc2] at hmono
        have hYt := hY k hk1 hkN 0 t le_rfl ht.1 ht.2
        have hFt := hFTC k hk1 t ht
        rw [hu t, hu 0]
        linarith
      have hG' := gronwall_int (C * k) hCk hum hub hG
      have h0 : logisticY C y0 0 = y0 := by
        unfold logisticY
        simp
      have hu0 : u 0 ≤ 0 := by
        rw [hu 0, hYh_eq 0 ⟨le_rfl, hT0⟩, h0]
        linarith [hY0 k hk1 hkN]
      intro s hs
      have hs2 := hG' s hs
      rw [hu s] at hs2
      have hneg : u 0 * Real.exp (C * k * s) ≤ 0 := by
        nlinarith [Real.exp_pos (C * k * s)]
      linarith
  intro k hk1 hkN t ht0 htT
  have h := hmain (N + 1 - k) k (by omega) hk1 t ⟨ht0, htT⟩
  rw [hYh_eq t ⟨ht0, htT⟩] at h
  have hl : 0 ≤ logisticY C y0 t := by
    have := hYh_nn t
    rw [hYh_eq t ⟨ht0, htT⟩] at this
    exact this
  exact h.trans (pow_le_pow_left₀ hl (by have := hYh_le t; rw [hYh_eq t ⟨ht0, htT⟩] at this; exact this) k)

end VPFPChaos.Hierarchy

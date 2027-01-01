module

public import VPFPChaos.Tracking.F3.Iterate
public import Mathlib.Topology.Order.Basic

/-!
# Block F3: the Volterra comparison with `cosh`

This file turns the nonnegative ENNReal Volterra inequality
`f(t) ≤ A + K ∫₀ᵗ (t-s) f(s) ds` into the finite-iteration bound
`f(t) ≤ A Σ_{i<n} K^i t^{2i}/(2i)! + K^n (T^n f)(t)`, and passes to the
limit `n → ∞` using the `cosh` series.  The result is the abstract iteration
step of `trkF3All` with the exact additive constant `A` and coefficient `K`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators

/-- Monotonicity of `trkF3_op` on a restricted interval `(0,t]`. -/
lemma trkF3_op_mono_Ioc {u v : ℝ → ℝ≥0∞} {t : ℝ}
    (h : ∀ s ∈ Set.Ioc (0 : ℝ) t, u s ≤ v s) :
    trkF3_op u t ≤ trkF3_op v t := by
  unfold trkF3_op
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  gcongr
  exact h s hs

/-- Scaling of `trkF3_op` by a finite ENNReal constant, with no measurability
hypothesis on the function. -/
lemma trkF3_op_const_mul (r : ℝ≥0∞) (hr : r ≠ ∞) (u : ℝ → ℝ≥0∞) (t : ℝ) :
    trkF3_op (fun s => r * u s) t = r * trkF3_op u t := by
  unfold trkF3_op
  have hpt : (fun s : ℝ => ENNReal.ofReal (t - s) * (r * u s)) =
      fun s : ℝ => r * (ENNReal.ofReal (t - s) * u s) := by
    funext s
    ring
  rw [hpt]
  exact lintegral_const_mul' r _ hr

/-- Additivity of `trkF3_op` when the first summand times the kernel is
a.e. measurable.  The second summand is arbitrary. -/
lemma trkF3_op_add_of_aemeasurable {u v : ℝ → ℝ≥0∞} {t : ℝ}
    (hu : AEMeasurable (fun s : ℝ => ENNReal.ofReal (t - s) * u s)
      (volume.restrict (Set.Ioc (0 : ℝ) t))) :
    trkF3_op (fun s => u s + v s) t = trkF3_op u t + trkF3_op v t := by
  unfold trkF3_op
  have hpt : (fun s : ℝ => ENNReal.ofReal (t - s) * (u s + v s)) =
      fun s : ℝ => ENNReal.ofReal (t - s) * u s + ENNReal.ofReal (t - s) * v s := by
    funext s
    ring
  rw [hpt]
  exact lintegral_add_left' hu _

/-- The explicit `n`-th iterate of `trkF3_op` on `1` is a.e. measurable on
`(0,t]`. -/
lemma trkF3_aemeasurable_op_one_iterate (n : ℕ) (t : ℝ) :
    AEMeasurable (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞)))
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
  let poly : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (s ^ (2 * n) / (Nat.factorial (2 * n) : ℝ))
  have hpoly : Measurable poly := by
    dsimp [poly]
    exact ENNReal.measurable_ofReal.comp
      ((measurable_id.pow_const (2 * n)).div_const _)
  refine hpoly.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (trkF3_op_one_iterate n (le_of_lt hs.1)).symm

/-- Closed form for iterates of a constant function. -/
lemma trkF3_op_iterate_const (c : ℝ≥0∞) (hc : c ≠ ∞) (n : ℕ) :
    ∀ t : ℝ, (trkF3_op^[n] (fun _ : ℝ => c)) t =
      c * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) t := by
  induction n with
  | zero =>
      intro t
      simp
  | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply']
      have hfun : (trkF3_op^[n] (fun _ : ℝ => c)) =
          fun s : ℝ => c * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) s := by
        funext s
        exact ih s
      rw [hfun, trkF3_op_const_mul c hc]
      rw [Function.iterate_succ_apply']

/-- Iteration of the affine relation `g = A + K · T f`: applying `T^n` keeps
the coefficient `K` and shifts the iterate of `f`. -/
lemma trkF3_op_iterate_add_const {A K : ℝ} (f : ℝ → ℝ≥0∞) (n : ℕ) :
    ∀ {t : ℝ}, 0 ≤ t →
      (trkF3_op^[n]
          (fun s : ℝ => ENNReal.ofReal A + ENNReal.ofReal K * trkF3_op f s)) t =
        ENNReal.ofReal A * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) t +
          ENNReal.ofReal K * (trkF3_op^[n + 1] f) t := by
  induction n with
  | zero =>
      intro t _ht
      simp
  | succ n ih =>
      intro t ht
      rw [Function.iterate_succ_apply']
      let g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal A + ENNReal.ofReal K * trkF3_op f s
      change trkF3_op (trkF3_op^[n] g) t = _
      have hcongr : trkF3_op (trkF3_op^[n] g) t =
          trkF3_op (fun s : ℝ =>
            ENNReal.ofReal A * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) s +
              ENNReal.ofReal K * (trkF3_op^[n + 1] f) s) t := by
        change (∫⁻ s in Set.Ioc (0 : ℝ) t,
          ENNReal.ofReal (t - s) * (trkF3_op^[n] g) s) =
          ∫⁻ s in Set.Ioc (0 : ℝ) t,
            ENNReal.ofReal (t - s) *
              (ENNReal.ofReal A * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) s +
                ENNReal.ofReal K * (trkF3_op^[n + 1] f) s)
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [show (trkF3_op^[n] g) s =
            ENNReal.ofReal A * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) s +
              ENNReal.ofReal K * (trkF3_op^[n + 1] f) s from ih (le_of_lt hs.1)]
      rw [hcongr]
      have hu : AEMeasurable (fun s : ℝ =>
          ENNReal.ofReal (t - s) *
            (ENNReal.ofReal A * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) s))
          (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
        have hkern : AEMeasurable (fun s : ℝ => ENNReal.ofReal (t - s))
            (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
          (ENNReal.measurable_ofReal.comp
            (measurable_const.sub measurable_id)).aemeasurable
        have hAconst : AEMeasurable (fun _ : ℝ => ENNReal.ofReal A)
            (volume.restrict (Set.Ioc (0 : ℝ) t)) := aemeasurable_const
        have hAu := hAconst.mul (trkF3_aemeasurable_op_one_iterate n t)
        exact hkern.mul hAu
      rw [trkF3_op_add_of_aemeasurable hu]
      have h1 : trkF3_op (fun s : ℝ =>
          ENNReal.ofReal A * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) s) t =
          ENNReal.ofReal A * (trkF3_op^[n + 1] (fun _ : ℝ => (1 : ℝ≥0∞))) t := by
        rw [trkF3_op_const_mul _ ENNReal.ofReal_ne_top]
        rw [Function.iterate_succ_apply']
      have hR : (trkF3_op^[n + 2] f) = trkF3_op (trkF3_op^[n + 1] f) := by
        rw [show n + 2 = (n + 1) + 1 by omega, Function.iterate_succ_apply']
      have hiter : trkF3_op (trkF3_op^[n + 1] f) = trkF3_op^[n + 2] f := hR.symm
      have h2 : trkF3_op (fun s : ℝ =>
          ENNReal.ofReal K * (trkF3_op^[n + 1] f) s) t =
          ENNReal.ofReal K * (trkF3_op^[n + 2] f) t := by
        rw [trkF3_op_const_mul _ ENNReal.ofReal_ne_top, hiter]
      rw [h1, h2]

/-- The real partial sum `A Σ_{i<n} K^i t^{2i}/(2i)!` of the cosine series. -/
noncomputable def trkF3_iterPartial (A K : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  A * ∑ i ∈ Finset.range n, K ^ i * t ^ (2 * i) / (Nat.factorial (2 * i) : ℝ)

/-- One-step algebraic recurrence for the partial sum. -/
lemma trkF3_iterPartial_succ (A K : ℝ) (n : ℕ) (t : ℝ) :
    trkF3_iterPartial A K (n + 1) t =
      trkF3_iterPartial A K n t +
        A * K ^ n * (t ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) := by
  unfold trkF3_iterPartial
  rw [Finset.sum_range_succ, mul_add]
  congr 1
  ring

/-- Nonnegativity of the partial sum. -/
lemma trkF3_iterPartial_nonneg {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ trkF3_iterPartial A K n t := by
  unfold trkF3_iterPartial
  refine mul_nonneg hA (Finset.sum_nonneg fun i _ => ?_)
  exact div_nonneg (mul_nonneg (pow_nonneg hK i) (pow_nonneg ht (2 * i))) (Nat.cast_nonneg _)

/-- Identifying the real partial sum with the ENNReal finite sum of iterates. -/
lemma trkF3_iterPartial_ofReal {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (trkF3_iterPartial A K n t) =
      ENNReal.ofReal A *
        ∑ i ∈ Finset.range n,
          (ENNReal.ofReal K) ^ i *
            (trkF3_op^[i] (fun _ : ℝ => (1 : ℝ≥0∞))) t := by
  unfold trkF3_iterPartial
  rw [ENNReal.ofReal_mul hA]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl ?_
    intro i _hi
    rw [trkF3_op_one_iterate i ht, ← ENNReal.ofReal_pow hK i]
    have hKi : 0 ≤ K ^ i := pow_nonneg hK i
    rw [← ENNReal.ofReal_mul hKi, mul_div_assoc]
  · intro i _hi
    exact div_nonneg (mul_nonneg (pow_nonneg hK i) (pow_nonneg ht (2 * i)))
      (Nat.cast_nonneg _)

/-- Monotonicity of iterates of `trkF3_op` on `[0,T]`. -/
lemma trkF3_op_iterate_mono_Icc {T : ℝ} {u v : ℝ → ℝ≥0∞}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) T, u s ≤ v s) (n : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, (trkF3_op^[n] u) t ≤ (trkF3_op^[n] v) t := by
  induction n with
  | zero =>
      intro t ht
      exact h t ht
  | succ n ih =>
      intro t ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine trkF3_op_mono_Ioc fun s hs => ?_
      exact ih s ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩

/-- Constant majorant for iterates of `trkF3_op`. -/
lemma trkF3_op_iterate_le_const {T M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℝ≥0∞}
    (hfin : ∀ s ∈ Set.Icc (0 : ℝ) T, f s ≤ ENNReal.ofReal M) (n : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (trkF3_op^[n] f) t ≤ ENNReal.ofReal M * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) t := by
  induction n with
  | zero =>
      intro t ht
      simpa using hfin t ht
  | succ n ih =>
      intro t ht
      rw [Function.iterate_succ_apply']
      have hstep : trkF3_op (trkF3_op^[n] f) t ≤
          trkF3_op (fun s : ℝ =>
            ENNReal.ofReal M * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) s) t := by
        refine trkF3_op_mono_Ioc fun s hs => ?_
        exact ih s ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩
      refine hstep.trans ?_
      rw [trkF3_op_const_mul _ ENNReal.ofReal_ne_top]
      rw [Function.iterate_succ_apply']

/-- Finite iteration of the Volterra inequality. -/
lemma trkF3_volterra_iterate_bound {T A K M : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hM : 0 ≤ M) {f : ℝ → ℝ≥0∞}
    (hfin : ∀ s ∈ Set.Icc (0 : ℝ) T, f s ≤ ENNReal.ofReal M)
    (hvol : ∀ s ∈ Set.Icc (0 : ℝ) T,
      f s ≤ ENNReal.ofReal A + ENNReal.ofReal K * trkF3_op f s) (n : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      f t ≤ ENNReal.ofReal (trkF3_iterPartial A K n t) +
        (ENNReal.ofReal K) ^ n * (trkF3_op^[n] f) t := by
  induction n with
  | zero =>
      intro t ht
      simp [trkF3_iterPartial]
  | succ n ih =>
      intro t ht
      let g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal A + ENNReal.ofReal K * trkF3_op f s
      have hfg : ∀ s ∈ Set.Icc (0 : ℝ) T, f s ≤ g s := hvol
      have hopn : (trkF3_op^[n] f) t ≤ (trkF3_op^[n] g) t :=
        trkF3_op_iterate_mono_Icc hfg n t ht
      have hgn : (trkF3_op^[n] g) t =
          ENNReal.ofReal A * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) t +
            ENNReal.ofReal K * (trkF3_op^[n + 1] f) t :=
        trkF3_op_iterate_add_const f n ht.1
      have h1 : f t ≤ ENNReal.ofReal (trkF3_iterPartial A K n t) +
          (ENNReal.ofReal K) ^ n *
            (ENNReal.ofReal A * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) t +
              ENNReal.ofReal K * (trkF3_op^[n + 1] f) t) := by
        refine (ih t ht).trans ?_
        gcongr
        exact hgn ▸ hopn
      have hpart : ENNReal.ofReal (trkF3_iterPartial A K (n + 1) t) =
          ENNReal.ofReal (trkF3_iterPartial A K n t) +
            ENNReal.ofReal A * (ENNReal.ofReal K) ^ n *
              (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) t := by
        rw [trkF3_iterPartial_succ]
        have hrem0 : 0 ≤ A * K ^ n * (t ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) := by
          exact mul_nonneg (mul_nonneg hA (pow_nonneg hK n))
            (div_nonneg (pow_nonneg ht.1 (2 * n)) (Nat.cast_nonneg _))
        rw [ENNReal.ofReal_add (trkF3_iterPartial_nonneg hA hK n ht.1) hrem0]
        congr 1
        rw [trkF3_op_one_iterate n ht.1]
        have hAK : 0 ≤ A * K ^ n := mul_nonneg hA (pow_nonneg hK n)
        rw [ENNReal.ofReal_mul hAK, ENNReal.ofReal_mul hA, ENNReal.ofReal_pow hK n]
      refine h1.trans ?_
      calc ENNReal.ofReal (trkF3_iterPartial A K n t) +
            (ENNReal.ofReal K) ^ n *
              (ENNReal.ofReal A * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) t +
                ENNReal.ofReal K * (trkF3_op^[n + 1] f) t)
          = (ENNReal.ofReal (trkF3_iterPartial A K n t) +
              ENNReal.ofReal A * (ENNReal.ofReal K) ^ n *
                (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) t) +
              (ENNReal.ofReal K) ^ (n + 1) * (trkF3_op^[n + 1] f) t := by
            rw [pow_succ']
            ring
        _ = ENNReal.ofReal (trkF3_iterPartial A K (n + 1) t) +
              (ENNReal.ofReal K) ^ (n + 1) * (trkF3_op^[n + 1] f) t := by
            rw [← hpart]
      rfl

/-- The partial sums converge to `A cosh(√K · t)`. -/
lemma trkF3_iterPartial_tendsto (A K t : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun n => trkF3_iterPartial A K n t) atTop
      (𝓝 (A * Real.cosh (Real.sqrt K * t))) := by
  let x : ℝ := Real.sqrt K * t
  have hterm : ∀ i : ℕ, K ^ i * t ^ (2 * i) / (Nat.factorial (2 * i) : ℝ) =
      x ^ (2 * i) / (Nat.factorial (2 * i) : ℝ) := by
    intro i
    have hxpow : (Real.sqrt K * t) ^ (2 * i) = K ^ i * t ^ (2 * i) := by
      rw [mul_pow, pow_mul, Real.sq_sqrt hK]
    rw [hxpow]
  have hsum : Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n, x ^ (2 * i) / (Nat.factorial (2 * i) : ℝ))
      atTop (𝓝 (Real.cosh x)) :=
    (Real.hasSum_cosh x).tendsto_sum_nat
  have hmul : Tendsto
      (fun n : ℕ => A * ∑ i ∈ Finset.range n, x ^ (2 * i) / (Nat.factorial (2 * i) : ℝ))
      atTop (𝓝 (A * Real.cosh x)) :=
    tendsto_const_nhds.mul hsum
  refine hmul.congr' ?_
  filter_upwards with n
  unfold trkF3_iterPartial
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _hi
  exact (hterm i).symm

/-- The cosine-series remainder tends to zero. -/
lemma trkF3_iterRemainder_tendsto_zero (M K t : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ => M * K ^ n * (t ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)))
      atTop (𝓝 0) := by
  let x : ℝ := Real.sqrt K * t
  have hterm : ∀ n : ℕ, K ^ n * (t ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) =
      x ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) := by
    intro n
    have hxpow : (Real.sqrt K * t) ^ (2 * n) = K ^ n * t ^ (2 * n) := by
      rw [mul_pow, pow_mul, Real.sq_sqrt hK]
    rw [hxpow]
    ring
  have hzero : Tendsto
      (fun n : ℕ => x ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) atTop (𝓝 0) :=
    (Real.hasSum_cosh x).summable.tendsto_atTop_zero
  have hmul : Tendsto
      (fun n : ℕ => M * (x ^ (2 * n) / (Nat.factorial (2 * n) : ℝ))) atTop (𝓝 (M * 0)) :=
    tendsto_const_nhds.mul hzero
  simpa only [mul_zero] using hmul.congr' (Filter.Eventually.of_forall fun n => by
    rw [mul_assoc, ← hterm n])

/-- **Volterra-to-cosh comparison**: a nonnegative ENNReal function bounded by
`f(t) ≤ A + K ∫₀ᵗ (t-s) f(s) ds` on `[0,T]` satisfies
`f(t) ≤ A cosh(√K t)`. -/
theorem trkF3_volterra_cosh_bound {T A K M : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hM : 0 ≤ M) {f : ℝ → ℝ≥0∞}
    (hfin : ∀ s ∈ Set.Icc (0 : ℝ) T, f s ≤ ENNReal.ofReal M)
    (hvol : ∀ s ∈ Set.Icc (0 : ℝ) T,
      f s ≤ ENNReal.ofReal A + ENNReal.ofReal K * trkF3_op f s) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      f t ≤ ENNReal.ofReal (A * Real.cosh (Real.sqrt K * t)) := by
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have hpartial := trkF3_iterPartial_tendsto A K t hK
  have hrem := trkF3_iterRemainder_tendsto_zero M K t hK
  have hlim : Tendsto (fun n : ℕ =>
      trkF3_iterPartial A K n t +
        M * K ^ n * (t ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)))
      atTop (𝓝 (A * Real.cosh (Real.sqrt K * t) + 0)) :=
    hpartial.add hrem
  have hbound : ∀ n : ℕ, f t ≤ ENNReal.ofReal
      (trkF3_iterPartial A K n t +
        M * K ^ n * (t ^ (2 * n) / (Nat.factorial (2 * n) : ℝ))) := by
    intro n
    have hiter := trkF3_volterra_iterate_bound hA hK hM hfin hvol n t ht
    have hconst := trkF3_op_iterate_le_const (T := T) hM hfin n t ht
    have hstep : f t ≤ ENNReal.ofReal (trkF3_iterPartial A K n t) +
        (ENNReal.ofReal K) ^ n *
          (ENNReal.ofReal M *
            (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) t) := by
      refine hiter.trans ?_
      gcongr
    refine hstep.trans ?_
    have hrem0 : 0 ≤ M * K ^ n *
        (t ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) :=
      mul_nonneg (mul_nonneg hM (pow_nonneg hK n))
        (div_nonneg (pow_nonneg ht0 (2 * n)) (Nat.cast_nonneg _))
    have htermEq : (ENNReal.ofReal K) ^ n *
        (ENNReal.ofReal M *
          (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) t) =
        ENNReal.ofReal (M * K ^ n *
          (t ^ (2 * n) / (Nat.factorial (2 * n) : ℝ))) := by
      rw [trkF3_op_one_iterate n ht0, ← ENNReal.ofReal_pow hK n]
      rw [← ENNReal.ofReal_mul hM]
      rw [← ENNReal.ofReal_mul (pow_nonneg hK n)]
      congr 1
      ring_nf
    rw [ENNReal.ofReal_add (trkF3_iterPartial_nonneg hA hK n ht0) hrem0,
      ← htermEq]
  refine ENNReal.le_of_forall_pos_le_add ?_
  intro ε hε _hfinfty
  have htarget_nonneg : 0 ≤ A * Real.cosh (Real.sqrt K * t) :=
    mul_nonneg hA (Real.cosh_pos _).le
  have hδpos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hlim' : Tendsto (fun n : ℕ =>
      trkF3_iterPartial A K n t +
        M * K ^ n * (t ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)))
      atTop (𝓝 (A * Real.cosh (Real.sqrt K * t))) := by
    simpa using hlim
  have hev : ∀ᶠ n : ℕ in atTop,
      trkF3_iterPartial A K n t +
        M * K ^ n * (t ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) ≤
        A * Real.cosh (Real.sqrt K * t) + (ε : ℝ) :=
    hlim'.eventually (Iic_mem_nhds (by linarith))
  obtain ⟨n, hn⟩ := hev.exists
  refine (hbound n).trans ?_
  refine ENNReal.ofReal_le_ofReal hn |>.trans ?_
  rw [ENNReal.ofReal_add htarget_nonneg (le_of_lt hδpos)]
  have hεeq : ENNReal.ofReal (ε : ℝ) = (ε : ℝ≥0∞) := by
    simp
  rw [hεeq]

end VPFPChaos.Tracking.F3

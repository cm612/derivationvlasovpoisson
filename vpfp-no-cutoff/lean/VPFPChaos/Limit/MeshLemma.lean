module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The mesh argument for the dual Duhamel formula

Two generic lemmas: Fubini for a bounded jointly measurable function on an interval times a finite measure space, and the passage
to the limit in a time mesh when the increments of `D` are given by an integrand which is evaluated at the end points of the cell. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace VPFPChaos

/-- Fubini for a bounded jointly measurable function. -/
theorem fubini_interval_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {F : ℝ → α → ℝ}
    (hF : Measurable (fun p : ℝ × α => F p.1 p.2)) {K : ℝ} (hK : ∀ s z, |F s z| ≤ K) {a b : ℝ} (hab : a ≤ b) :
    ∫ z, (∫ s in a..b, F s z) ∂μ = ∫ s in a..b, ∫ z, F s z ∂μ := by
  simp only [intervalIntegral.integral_of_le hab]
  haveI : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine (integral_integral_swap (f := F) (μ := volume.restrict (Ioc a b)) (ν := μ) ?_).symm
  exact (integrable_const K).mono' hF.aestronglyMeasurable (ae_of_all _ fun p => hK p.1 p.2)

/-- The right end of the cell of length `t / n` which contains `s` (cells `(t_i, t_{i+1}]`). -/
noncomputable def meshR (t : ℝ) (n : ℕ) (s : ℝ) : ℝ := (⌈s / (t / n)⌉₊ : ℝ) * (t / n)

theorem meshR_eq {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) (i : ℕ) {s : ℝ}
    (hs : s ∈ Ioc ((i : ℝ) * (t / n)) (((i + 1 : ℕ) : ℝ) * (t / n))) : meshR t n s = ((i + 1 : ℕ) : ℝ) * (t / n) := by
  have hd : 0 < t / n := by positivity
  have : ⌈s / (t / n)⌉₊ = i + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hd]; simpa using hs.1
    · rw [div_le_iff₀ hd]; exact hs.2
  rw [meshR, this]

theorem meshR_bounds {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ∈ Ioc 0 t) :
    s ≤ meshR t n s ∧ meshR t n s < s + t / n ∧ meshR t n s ≤ t ∧ 0 ≤ meshR t n s - t / n := by
  have hd : 0 < t / n := by positivity
  have h0 : 0 < s / (t / n) := div_pos hs.1 hd
  have h1 : s / (t / n) ≤ ⌈s / (t / n)⌉₊ := Nat.le_ceil _
  have h2 := Nat.ceil_lt_add_one h0.le
  have h3 : ⌈s / (t / n)⌉₊ ≤ n := by
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hd]
    have : (n : ℝ) * (t / n) = t := by field_simp
    rw [this]; exact hs.2
  have h4 : 1 ≤ ⌈s / (t / n)⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 h0).ne'
  have h3' : (⌈s / (t / n)⌉₊ : ℝ) ≤ n := by exact_mod_cast h3
  have h4' : (1 : ℝ) ≤ ⌈s / (t / n)⌉₊ := by exact_mod_cast h4
  have hs' : s / (t / n) * (t / n) = s := by field_simp
  have hn' : (n : ℝ) * (t / n) = t := by field_simp
  unfold meshR
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **The mesh argument.** If `D b - D a = ∫_a^b (A s b - B s a) ds` for all `a ≤ b` in `[0,t]`, with `A`, `B` bounded and continuous in the
second variable for every `s`, then `s ↦ A s s - B s s` is integrable on `[0,t]` (its measurability is part of the conclusion: it is a limit
of step functions) and `D t - D 0 = ∫_0^t (A s s - B s s) ds`. -/
theorem mesh_limit_int {t : ℝ} (ht : 0 < t) {D : ℝ → ℝ} {A B : ℝ → ℝ → ℝ} {K : ℝ}
    (hA : ∀ s ∈ Icc 0 t, ∀ b ∈ Icc 0 t, |A s b| ≤ K) (hB : ∀ s ∈ Icc 0 t, ∀ a ∈ Icc 0 t, |B s a| ≤ K)
    (hAc : ∀ s ∈ Icc 0 t, ContinuousOn (A s) (Icc 0 t)) (hBc : ∀ s ∈ Icc 0 t, ContinuousOn (B s) (Icc 0 t))
    (hint : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → IntervalIntegrable (fun s => A s b - B s a) volume a b)
    (hD : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → D b - D a = ∫ s in a..b, (A s b - B s a)) :
    IntervalIntegrable (fun s => A s s - B s s) volume 0 t ∧ D t - D 0 = ∫ s in (0 : ℝ)..t, (A s s - B s s) := by
  let F : ℕ → ℝ → ℝ := fun n s => A s (meshR t (n + 1) s) - B s (meshR t (n + 1) s - t / ((n + 1 : ℕ) : ℝ))
  -- the integral of `F n` telescopes
  have key : ∀ n : ℕ, IntervalIntegrable (F n) volume 0 t ∧ ∫ s in (0 : ℝ)..t, F n s = D t - D 0 := by
    intro n
    have hn : 0 < n + 1 := Nat.succ_pos n
    set d : ℝ := t / ((n + 1 : ℕ) : ℝ) with hd
    have hd0 : 0 < d := by positivity
    have hnd : ((n + 1 : ℕ) : ℝ) * d = t := by rw [hd]; field_simp
    have hcell : ∀ i < n + 1, 0 ≤ (i : ℝ) * d ∧ (i : ℝ) * d ≤ ((i + 1 : ℕ) : ℝ) * d ∧ ((i + 1 : ℕ) : ℝ) * d ≤ t := by
      intro i hi
      refine ⟨by positivity, by push_cast; nlinarith, ?_⟩
      rw [← hnd]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd0.le
    have heq : ∀ i < n + 1, EqOn (fun s => A s (((i + 1 : ℕ) : ℝ) * d) - B s ((i : ℝ) * d)) (F n)
        (Ioc ((i : ℝ) * d) (((i + 1 : ℕ) : ℝ) * d)) := by
      intro i _ s hs
      have h1 := meshR_eq ht hn i hs
      have h2 : ((i + 1 : ℕ) : ℝ) * d - d = i * d := by push_cast; ring
      simp only [F]
      rw [h1, ← hd, h2]
    have hI : ∀ i < n + 1, IntervalIntegrable (F n) volume ((i : ℝ) * d) (((i + 1 : ℕ) : ℝ) * d) := by
      intro i hi
      obtain ⟨c1, c2, c3⟩ := hcell i hi
      refine (hint _ _ c1 c2 c3).congr ?_
      rw [uIoc_of_le c2]
      exact heq i hi
    have htot := IntervalIntegrable.trans_iterate (a := fun i : ℕ => (i : ℝ) * d) hI
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i : ℝ) * d) hI
    simp only [Nat.cast_zero, zero_mul, hnd] at htot hsum
    refine ⟨htot, ?_⟩
    rw [← hsum]
    have : ∀ i ∈ Finset.range (n + 1), ∫ s in ((i : ℝ) * d)..(((i + 1 : ℕ) : ℝ) * d), F n s =
        D (((i + 1 : ℕ) : ℝ) * d) - D ((i : ℝ) * d) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      obtain ⟨c1, c2, c3⟩ := hcell i hi'
      rw [hD _ _ c1 c2 c3]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
      rw [uIoc_of_le c2] at hs
      exact (heq i hi' hs).symm
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun i : ℕ => D ((i : ℝ) * d))]
    simp only [Nat.cast_zero, zero_mul, hnd]
  have hpt : ∀ s ∈ Ioc (0 : ℝ) t, Tendsto (fun n => F n s) atTop (𝓝 (A s s - B s s)) := by
    intro s hs
    have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
    have hd : Tendsto (fun n : ℕ => t / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 1)
    have hR : Tendsto (fun n : ℕ => meshR t (n + 1) s) atTop (𝓝 s) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using tendsto_const_nhds.add hd)
        (fun n => (meshR_bounds ht (Nat.succ_pos n) hs).1) (fun n => (meshR_bounds ht (Nat.succ_pos n) hs).2.1.le)
    have hL : Tendsto (fun n : ℕ => meshR t (n + 1) s - t / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 s) := by simpa using hR.sub hd
    refine Tendsto.sub ?_ ?_
    · refine (hAc s hs' s hs').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hR, Eventually.of_forall fun n => ?_⟩)
      obtain ⟨b1, b2, b3, b4⟩ := meshR_bounds ht (Nat.succ_pos n) hs
      exact ⟨hs.1.le.trans b1, b3⟩
    · refine (hBc s hs' s hs').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hL, Eventually.of_forall fun n => ?_⟩)
      obtain ⟨b1, b2, b3, b4⟩ := meshR_bounds ht (Nat.succ_pos n) hs
      have hd0 : 0 < t / ((n + 1 : ℕ) : ℝ) := by positivity
      exact ⟨b4, by linarith⟩
  -- dominated convergence
  have hlim : Tendsto (fun n => ∫ s in (0 : ℝ)..t, F n s) atTop (𝓝 (∫ s in (0 : ℝ)..t, (A s s - B s s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K + K) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      have := (key n).1.aestronglyMeasurable
      rwa [uIoc_of_le ht.le]
    · refine Eventually.of_forall fun n => ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le ht.le] at hs
      have hd0 : 0 < t / ((n + 1 : ℕ) : ℝ) := by positivity
      obtain ⟨b1, b2, b3, b4⟩ := meshR_bounds ht (Nat.succ_pos n) hs
      have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add (hA s hs' _ ⟨hs.1.le.trans b1, b3⟩) (hB s hs' _ ⟨b4, by linarith⟩))
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le ht.le] at hs
      exact hpt s hs
  have hc : (fun n => ∫ s in (0 : ℝ)..t, F n s) = fun _ => D t - D 0 := funext fun n => (key n).2
  rw [hc] at hlim
  refine ⟨?_, tendsto_nhds_unique tendsto_const_nhds hlim⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  refine Integrable.mono' (g := fun _ => K + K) (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
  · refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (key n).1.aestronglyMeasurable) ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hpt)
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
    have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hA s hs' s hs') (hB s hs' s hs'))

/-- The identity of `mesh_limit_int`. -/
theorem mesh_limit {t : ℝ} (ht : 0 < t) {D : ℝ → ℝ} {A B : ℝ → ℝ → ℝ} {K : ℝ}
    (hA : ∀ s ∈ Icc 0 t, ∀ b ∈ Icc 0 t, |A s b| ≤ K) (hB : ∀ s ∈ Icc 0 t, ∀ a ∈ Icc 0 t, |B s a| ≤ K)
    (hAc : ∀ s ∈ Icc 0 t, ContinuousOn (A s) (Icc 0 t)) (hBc : ∀ s ∈ Icc 0 t, ContinuousOn (B s) (Icc 0 t))
    (hint : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → IntervalIntegrable (fun s => A s b - B s a) volume a b)
    (hD : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → D b - D a = ∫ s in a..b, (A s b - B s a)) :
    D t - D 0 = ∫ s in (0 : ℝ)..t, (A s s - B s s) := (mesh_limit_int ht hA hB hAc hBc hint hD).2

end VPFPChaos

module

public import ChaosF.Section2.ExteriorDefs

/-! # Part F, Section 2: dyadic decomposition of the time integrals (file ImpDyad)

Helper prefix `id_`.  Deterministic part of `ext:A`/`ext:max` on a step `[a, b]`: the integral from `a` to `t` of a bounded
integrable function is controlled by the integrals over the dyadic pieces `J(m,k) = [a + k 2^{-m}(b-a), a + (k+1) 2^{-m}(b-a)]`
of the levels `m = 1, ..., n` plus a remainder of length `2^{-n}|b-a|`.  The position part `∫_a^t (t-u) g(u) du` is controlled by
the integrals `∫_a^s g`, by Fubini. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
variable [CompleteSpace V] [SecondCountableTopology V]

/-- The dyadic piece of level `m` and index `k` of the oriented step from `a` to `b`. -/
noncomputable def id_int (g : ℝ → V) (a b : ℝ) (m k : ℕ) : V :=
  ∫ u in (a + k * (1 / 2 : ℝ) ^ m * (b - a))..(a + (k + 1) * (1 / 2 : ℝ) ^ m * (b - a)), g u

/-- The first half of a step is the level-`m+1` piece of the whole step, with the same index. -/
lemma id_left (g : ℝ → V) (a b : ℝ) (m k : ℕ) :
    id_int g a ((a + b) / 2) m k = id_int g a b (m + 1) k := by
  unfold id_int
  have h1 : a + k * (1 / 2 : ℝ) ^ m * ((a + b) / 2 - a) = a + k * (1 / 2 : ℝ) ^ (m + 1) * (b - a) := by
    ring
  have h2 : a + (k + 1) * (1 / 2 : ℝ) ^ m * ((a + b) / 2 - a)
      = a + (k + 1) * (1 / 2 : ℝ) ^ (m + 1) * (b - a) := by ring
  rw [h1, h2]

/-- The second half of a step: the level-`m` piece `k` is the level-`m+1` piece `k + 2^m`. -/
lemma id_right (g : ℝ → V) (a b : ℝ) (m k : ℕ) :
    id_int g ((a + b) / 2) b m k = id_int g a b (m + 1) (k + 2 ^ m) := by
  unfold id_int
  have key : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m + 1) = 1 / 2 := by
    rw [pow_succ, one_div, inv_pow]
    field_simp
  have h1 : (a + b) / 2 + k * (1 / 2 : ℝ) ^ m * (b - (a + b) / 2)
      = a + ((k + 2 ^ m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * (b - a) := by
    push_cast
    linear_combination (-(b - a)) * key
  have h2 : (a + b) / 2 + (k + 1) * (1 / 2 : ℝ) ^ m * (b - (a + b) / 2)
      = a + (((k + 2 ^ m : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + 1) * (b - a) := by
    push_cast
    linear_combination (-(b - a)) * key
  rw [h1, h2]

/-- A point of the step from `a` to `b` lies in one of its two halves. -/
lemma id_uIcc_split {a b t : ℝ} (ht : t ∈ uIcc a b) :
    t ∈ uIcc a ((a + b) / 2) ∨ t ∈ uIcc ((a + b) / 2) b := by
  rw [mem_uIcc] at ht
  simp only [mem_uIcc]
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases le_total t ((a + b) / 2) with h | h <;>
    first
    | exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- The step from `a` to `t` is a sum of dyadic pieces (one per level) and a remainder: the norm bound. -/
lemma id_prefix (g : ℝ → V) {M : ℝ} (hM : ∀ u, ‖g u‖ ≤ M)
    (hint : ∀ x y : ℝ, IntervalIntegrable g volume x y) (n : ℕ) :
    ∀ (a b : ℝ) (σ : ℕ → ℝ), (∀ m < n, ∀ k < 2 ^ (m + 1), ‖id_int g a b (m + 1) k‖ ≤ σ m) →
      ∀ t ∈ uIcc a b, ‖∫ u in a..t, g u‖ ≤ (∑ m ∈ Finset.range n, σ m) + M * (1 / 2 : ℝ) ^ n * |b - a| := by
  induction n with
  | zero =>
    intro a b σ _ t ht
    simp only [Finset.sum_range_zero, zero_add, pow_zero, mul_one]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t) (C := M)
      (fun u _ => hM u)
    have h2 : |t - a| ≤ |b - a| := abs_sub_left_of_mem_uIcc ht
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (a))
    calc ‖∫ u in a..t, g u‖ ≤ M * |t - a| := h1
      _ ≤ M * |b - a| := mul_le_mul_of_nonneg_left h2 hM0
  | succ n ih =>
    intro a b σ hσ t ht
    have hσ0 : 0 ≤ σ 0 := by
      have := hσ 0 (by omega) 0 (by norm_num)
      exact le_trans (norm_nonneg _) this
    have hsub : ∀ m < n, ∀ k < 2 ^ (m + 1), ‖id_int g a ((a + b) / 2) (m + 1) k‖ ≤ σ (m + 1) := by
      intro m hm k hk
      rw [id_left]
      exact hσ (m + 1) (by omega) k (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hsub' : ∀ m < n, ∀ k < 2 ^ (m + 1), ‖id_int g ((a + b) / 2) b (m + 1) k‖ ≤ σ (m + 1) := by
      intro m hm k hk
      rw [id_right]
      have hk' : k + 2 ^ (m + 1) < 2 ^ (m + 1 + 1) := by rw [pow_succ 2 (m + 1)]; omega
      exact hσ (m + 1) (by omega) (k + 2 ^ (m + 1)) hk'
    have hbm : |b - (a + b) / 2| = |b - a| / 2 := by
      rw [show b - (a + b) / 2 = (b - a) / 2 by ring, abs_div]
      norm_num
    have ham : |(a + b) / 2 - a| = |b - a| / 2 := by
      rw [show (a + b) / 2 - a = (b - a) / 2 by ring, abs_div]
      norm_num
    have hsum := Finset.sum_range_succ' σ n
    have hpow : M * (1 / 2 : ℝ) ^ (n + 1) * |b - a| = M * (1 / 2 : ℝ) ^ n * (|b - a| / 2) := by
      rw [pow_succ]; ring
    rcases id_uIcc_split ht with hA | hB
    · have := ih a ((a + b) / 2) (fun m => σ (m + 1)) hsub t hA
      rw [ham] at this
      linarith
    · have hI := intervalIntegral.integral_add_adjacent_intervals (hint a ((a + b) / 2)) (hint ((a + b) / 2) t)
      have h1 : ‖∫ u in a..(a + b) / 2, g u‖ ≤ σ 0 := by
        have e : id_int g a b 1 0 = ∫ u in a..(a + b) / 2, g u := by
          unfold id_int
          congr 1 <;> ring_nf
        have := hσ 0 (by omega) 0 (by norm_num)
        rw [← e]
        exact this
      have h2 := ih ((a + b) / 2) b (fun m => σ (m + 1)) hsub' t hB
      rw [hbm] at h2
      rw [← hI]
      have h3 := norm_add_le (∫ u in a..(a + b) / 2, g u) (∫ u in ((a + b) / 2)..t, g u)
      linarith

/-- Fubini for the position weight: `∫_{(α,β]} (β - u) g(u) du = ∫_{s∈(α,β]} ∫_{u∈(α,s]} g(u) du ds`. -/
lemma id_fub_left {g : ℝ → V} (hg : Measurable g) {M : ℝ} (hM : ∀ u, ‖g u‖ ≤ M) {α β : ℝ} (hαβ : α ≤ β) :
    ∫ u in Ioc α β, (β - u) • g u = ∫ s in Ioc α β, ∫ u in Ioc α s, g u := by
  haveI hfin : IsFiniteMeasure (volume.restrict (Ioc α β)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  set μ : Measure ℝ := volume.restrict (Ioc α β) with hμ
  let F : ℝ → ℝ → V := fun s u => (Ici u).indicator (fun _ => g u) s
  have hmeasF : Measurable (fun p : ℝ × ℝ => F p.1 p.2) := by
    have e : (fun p : ℝ × ℝ => F p.1 p.2) = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => g p.2) := by
      funext p
      simp only [F, Set.indicator_apply, mem_Ici, mem_setOf_eq]
    rw [e]
    exact (hg.comp measurable_snd).indicator (measurableSet_le measurable_snd measurable_fst)
  have hint : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine Integrable.mono' (integrable_const M) hmeasF.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry]
    by_cases hp : p.2 ≤ p.1
    · simp only [F, Set.indicator_apply, mem_Ici, hp, if_true]
      exact hM p.2
    · simp only [F, Set.indicator_apply, mem_Ici, hp, if_false, norm_zero]
      exact le_trans (by norm_num) ((norm_nonneg _).trans (hM 0))
  have inner_u : ∀ u ∈ Ioc α β, ∫ s, F s u ∂μ = (β - u) • g u := by
    intro u hu
    simp only [F]
    rw [integral_indicator_const _ measurableSet_Ici, hμ, Measure.real,
      Measure.restrict_apply measurableSet_Ici]
    have hset : Ici u ∩ Ioc α β = Icc u β := by
      ext x
      simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith [hu.1], h2⟩
    rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hu.2])]
  have outer_s : ∀ s ∈ Ioc α β, ∫ u, F s u ∂μ = ∫ u in Ioc α s, g u := by
    intro s hs
    have e : (fun u => F s u) = (Iic s).indicator g := by
      funext u
      simp only [F, Set.indicator_apply, mem_Ici, mem_Iic]
    simp only [F]
    rw [e, integral_indicator measurableSet_Iic, hμ, Measure.restrict_restrict measurableSet_Iic]
    have hset : Iic s ∩ Ioc α β = Ioc α s := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith [hs.2]⟩
    rw [hset]
  calc ∫ u in Ioc α β, (β - u) • g u = ∫ u, ∫ s, F s u ∂μ ∂μ := by
        refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
        exact (inner_u u hu).symm
    _ = ∫ s, ∫ u, F s u ∂μ ∂μ := (integral_integral_swap hint).symm
    _ = ∫ s in Ioc α β, ∫ u in Ioc α s, g u := by
        refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
        exact outer_s s hs

/-- Fubini for the mirrored weight: `∫_{(α,β]} (u - α) g(u) du = ∫_{s∈(α,β]} ∫_{u∈(s,β]} g(u) du ds`. -/
lemma id_fub_right {g : ℝ → V} (hg : Measurable g) {M : ℝ} (hM : ∀ u, ‖g u‖ ≤ M) {α β : ℝ} (hαβ : α ≤ β) :
    ∫ u in Ioc α β, (u - α) • g u = ∫ s in Ioc α β, ∫ u in Ioc s β, g u := by
  haveI hfin : IsFiniteMeasure (volume.restrict (Ioc α β)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  set μ : Measure ℝ := volume.restrict (Ioc α β) with hμ
  let F : ℝ → ℝ → V := fun s u => (Iio u).indicator (fun _ => g u) s
  have hmeasF : Measurable (fun p : ℝ × ℝ => F p.1 p.2) := by
    have e : (fun p : ℝ × ℝ => F p.1 p.2) = {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => g p.2) := by
      funext p
      simp only [F, Set.indicator_apply, mem_Iio, mem_setOf_eq]
    rw [e]
    exact (hg.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  have hint : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine Integrable.mono' (integrable_const M) hmeasF.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry]
    by_cases hp : p.1 < p.2
    · simp only [F, Set.indicator_apply, mem_Iio, hp, if_true]
      exact hM p.2
    · simp only [F, Set.indicator_apply, mem_Iio, hp, if_false, norm_zero]
      exact le_trans (by norm_num) ((norm_nonneg _).trans (hM 0))
  have inner_u : ∀ u ∈ Ioc α β, ∫ s, F s u ∂μ = (u - α) • g u := by
    intro u hu
    simp only [F]
    rw [integral_indicator_const _ measurableSet_Iio, hμ, Measure.real,
      Measure.restrict_apply measurableSet_Iio]
    have hset : Iio u ∩ Ioc α β = Ioo α u := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith [hu.2]⟩
    rw [hset, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hu.1])]
  have outer_s : ∀ s ∈ Ioc α β, ∫ u, F s u ∂μ = ∫ u in Ioc s β, g u := by
    intro s hs
    have e : (fun u => F s u) = (Ioi s).indicator g := by
      funext u
      simp only [F, Set.indicator_apply, mem_Iio, mem_Ioi]
    simp only [F]
    rw [e, integral_indicator measurableSet_Ioi, hμ, Measure.restrict_restrict measurableSet_Ioi]
    have hset : Ioi s ∩ Ioc α β = Ioc s β := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith [hs.1], h2⟩
    rw [hset]
  calc ∫ u in Ioc α β, (u - α) • g u = ∫ u, ∫ s, F s u ∂μ ∂μ := by
        refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
        exact (inner_u u hu).symm
    _ = ∫ s, ∫ u, F s u ∂μ ∂μ := (integral_integral_swap hint).symm
    _ = ∫ s in Ioc α β, ∫ u in Ioc s β, g u := by
        refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
        exact outer_s s hs

/-- The position part: `‖∫_a^t (t - u) g(u) du‖ ≤ |t - a| · sup_{s ∈ [a,t]} ‖∫_a^s g‖`. -/
lemma id_pos_bound {g : ℝ → V} (hg : Measurable g) {M : ℝ} (hM : ∀ u, ‖g u‖ ≤ M) (a t Bd : ℝ)
    (hΦ : ∀ s ∈ uIcc a t, ‖∫ u in a..s, g u‖ ≤ Bd) :
    ‖∫ u in a..t, (t - u) • g u‖ ≤ |t - a| * Bd := by
  have key : ∫ u in a..t, (t - u) • g u = ∫ s in a..t, ∫ u in a..s, g u := by
    rcases le_total a t with h | h
    · rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h,
        id_fub_left hg hM h]
      refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
      rw [intervalIntegral.integral_of_le hs.1.le]
    · rw [intervalIntegral.integral_symm t a, intervalIntegral.integral_symm t a,
        intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h]
      have hneg : ∀ u, -((t - u) • g u) = (u - t) • g u := fun u => by
        rw [← neg_smul, neg_sub]
      have hL : -∫ u in Ioc t a, (t - u) • g u = ∫ u in Ioc t a, (u - t) • g u := by
        rw [← integral_neg]
        exact integral_congr_ae (ae_of_all _ fun u => (hneg u))
      rw [hL, id_fub_right hg hM h, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
      rw [intervalIntegral.integral_symm s a, intervalIntegral.integral_of_le hs.2, neg_neg]
  rw [key]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t) (C := Bd)
    (fun s hs => hΦ s (uIoc_subset_uIcc hs))
  rw [mul_comm]
  exact this

/-- The geometric sum `∑_{m<n} (1/2)^(m+1) = 1 - (1/2)^n`. -/
lemma id_geom (n : ℕ) : ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- **Deterministic impulse bound** (`id_impulse`): from the level bounds of the dyadic pieces (`hlev` for each row,
`hsq` for the row squares summed over the rows) the impulse vectors on the step `[a, b]` are bounded uniformly in the
time `t`, with the bounds `s i` of the row sums and of the square sum. -/
theorem id_impulse {N : ℕ} (Y : ℝ → Fin N → Pos) (hmeas : ∀ i, Measurable (fun u => Y u i))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u i, ‖Y u i‖ ≤ M)
    (hint : ∀ i x y, IntervalIntegrable (fun u => Y u i) volume x y)
    (a b h : ℝ) (hh : 0 < h) (hab : |b - a| ≤ h) (n : ℕ) (c : Fin N → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    {S2 : ℝ} (hS2 : 0 ≤ S2)
    (hlev : ∀ m, 1 ≤ m → m ≤ n → ∀ k < 2 ^ m, ∀ i,
      ‖id_int (fun u => Y u i) a b m k‖ ≤ c i * ((1 / 2 : ℝ) ^ m * |b - a|))
    (hsq : ∀ m, 1 ≤ m → m ≤ n → ∀ k < 2 ^ m,
      ∑ i, ‖id_int (fun u => Y u i) a b m k‖ ^ 2 ≤ S2 * ((1 / 2 : ℝ) ^ m * |b - a|)) :
    ∃ s : Fin N → ℝ, (∀ i, ∀ t ∈ uIcc a b, ‖impulseVec h a t (fun u => Y u i)‖ ≤ s i) ∧
      (∀ i, s i ≤ c i * |b - a| + M * (1 / 2 : ℝ) ^ n * |b - a|) ∧
      ∑ i, s i ^ 2 ≤ 2 * (n : ℝ) ^ 2 * S2 * |b - a| + 2 * N * (M * (1 / 2 : ℝ) ^ n * |b - a|) ^ 2 := by
  classical
  let σ : ℕ → Fin N → ℝ := fun m i => (Finset.range (2 ^ m)).sup'
    ⟨0, Finset.mem_range.2 (by positivity)⟩ (fun k => ‖id_int (fun u => Y u i) a b m k‖)
  have hσ_ge : ∀ m k i, k < 2 ^ m → ‖id_int (fun u => Y u i) a b m k‖ ≤ σ m i := fun m k i hk =>
    Finset.le_sup' (fun k => ‖id_int (fun u => Y u i) a b m k‖) (Finset.mem_range.2 hk)
  have hσ_eq : ∀ m i, ∃ k < 2 ^ m, σ m i = ‖id_int (fun u => Y u i) a b m k‖ := by
    intro m i
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' (⟨0, Finset.mem_range.2 (by positivity)⟩ :
      (Finset.range (2 ^ m)).Nonempty) (fun k => ‖id_int (fun u => Y u i) a b m k‖)
    exact ⟨k, Finset.mem_range.1 hk, hkeq⟩
  have hσ_le : ∀ m, 1 ≤ m → m ≤ n → ∀ i, σ m i ≤ c i * ((1 / 2 : ℝ) ^ m * |b - a|) := by
    intro m hm1 hmn i
    exact Finset.sup'_le _ _ (fun k hk => hlev m hm1 hmn k (Finset.mem_range.1 hk) i)
  have hσ_sq : ∀ m, 1 ≤ m → m ≤ n → ∑ i, σ m i ^ 2 ≤ S2 * |b - a| := by
    intro m hm1 hmn
    have h1 : ∀ i, σ m i ^ 2 ≤ ∑ k ∈ Finset.range (2 ^ m), ‖id_int (fun u => Y u i) a b m k‖ ^ 2 := by
      intro i
      obtain ⟨k, hk, hkeq⟩ := hσ_eq m i
      rw [hkeq]
      exact Finset.single_le_sum (f := fun k => ‖id_int (fun u => Y u i) a b m k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_range.2 hk)
    calc ∑ i, σ m i ^ 2 ≤ ∑ i, ∑ k ∈ Finset.range (2 ^ m), ‖id_int (fun u => Y u i) a b m k‖ ^ 2 :=
          Finset.sum_le_sum (fun i _ => h1 i)
      _ = ∑ k ∈ Finset.range (2 ^ m), ∑ i, ‖id_int (fun u => Y u i) a b m k‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range (2 ^ m), S2 * ((1 / 2 : ℝ) ^ m * |b - a|) :=
          Finset.sum_le_sum (fun k hk => hsq m hm1 hmn k (Finset.mem_range.1 hk))
      _ = S2 * |b - a| := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have key : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
          push_cast
          linear_combination (S2 * |b - a|) * key
  set X : Fin N → ℝ := fun i => ∑ m ∈ Finset.range n, σ (m + 1) i with hX
  set R : ℝ := M * (1 / 2 : ℝ) ^ n * |b - a| with hR
  have hR0 : 0 ≤ R := by
    rw [hR]; exact mul_nonneg (mul_nonneg hM0 (pow_nonneg (by norm_num) _)) (abs_nonneg _)
  have hX0 : ∀ i, 0 ≤ X i := fun i =>
    Finset.sum_nonneg (fun m _ => by
      obtain ⟨k, _, hk⟩ := hσ_eq (m + 1) i
      rw [hk]; exact norm_nonneg _)
  have hpref : ∀ i, ∀ t ∈ uIcc a b, ‖∫ u in a..t, Y u i‖ ≤ X i + R := by
    intro i t ht
    exact id_prefix (fun u => Y u i) (fun u => hM u i) (fun x y => hint i x y) n a b
      (fun m => σ (m + 1) i) (fun m _ k hk => hσ_ge (m + 1) k i hk) t ht
  refine ⟨fun i => X i + R, ?_, ?_, ?_⟩
  · intro i t ht
    have hΦ : ∀ s ∈ uIcc a t, ‖∫ u in a..s, Y u i‖ ≤ X i + R :=
      fun s hs => hpref i s (uIcc_subset_uIcc left_mem_uIcc ht hs)
    have hta : |t - a| ≤ h := le_trans (abs_sub_left_of_mem_uIcc ht) hab
    unfold impulseVec
    rw [Prod.norm_def]
    apply max_le
    · have e : ∫ u in a..t, ((t - u) / h) • Y u i = h⁻¹ • ∫ u in a..t, (t - u) • Y u i := by
        rw [← intervalIntegral.integral_smul]
        congr 1
        funext u
        simp only [smul_smul, div_eq_inv_mul]
      have hpos := id_pos_bound (hmeas i) (fun u => hM u i) a t (X i + R) hΦ
      rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
      have hB : 0 ≤ X i + R := add_nonneg (hX0 i) hR0
      calc h⁻¹ * ‖∫ u in a..t, (t - u) • Y u i‖ ≤ h⁻¹ * (|t - a| * (X i + R)) :=
            mul_le_mul_of_nonneg_left hpos (inv_nonneg.2 hh.le)
        _ ≤ h⁻¹ * (h * (X i + R)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hta hB) (inv_nonneg.2 hh.le)
        _ = X i + R := by field_simp
    · exact hpref i t ht
  · intro i
    have hgeo : ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
      rw [id_geom]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    have hXle : X i ≤ c i * |b - a| := by
      calc X i ≤ ∑ m ∈ Finset.range n, c i * ((1 / 2 : ℝ) ^ (m + 1) * |b - a|) :=
            Finset.sum_le_sum (fun m hm => hσ_le (m + 1) (by omega) (by have := Finset.mem_range.1 hm; omega) i)
        _ = c i * |b - a| * ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun m _ => by ring)
        _ ≤ c i * |b - a| * 1 := mul_le_mul_of_nonneg_left hgeo
            (mul_nonneg (hc0 i) (abs_nonneg _))
        _ = c i * |b - a| := mul_one _
    show X i + R ≤ _
    linarith
  · have hXsq : ∑ i, X i ^ 2 ≤ (n : ℝ) ^ 2 * S2 * |b - a| := by
      calc ∑ i, X i ^ 2 ≤ ∑ i, (n : ℝ) * ∑ m ∈ Finset.range n, σ (m + 1) i ^ 2 := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ))
              (fun m => σ (m + 1) i)
            simpa [Finset.card_range] using this
        _ = (n : ℝ) * ∑ m ∈ Finset.range n, ∑ i, σ (m + 1) i ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (n : ℝ) * ∑ m ∈ Finset.range n, S2 * |b - a| := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
            exact Finset.sum_le_sum (fun m hm => hσ_sq (m + 1) (by omega) (by have := Finset.mem_range.1 hm; omega))
        _ = (n : ℝ) ^ 2 * S2 * |b - a| := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hsplit : ∀ i, (X i + R) ^ 2 ≤ 2 * X i ^ 2 + 2 * R ^ 2 := fun i => by
      nlinarith [sq_nonneg (X i - R)]
    calc ∑ i, (X i + R) ^ 2 ≤ ∑ i, (2 * X i ^ 2 + 2 * R ^ 2) := Finset.sum_le_sum (fun i _ => hsplit i)
      _ = 2 * ∑ i, X i ^ 2 + 2 * N * R ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 2 * ((n : ℝ) ^ 2 * S2 * |b - a|) + 2 * N * R ^ 2 := by linarith
      _ = 2 * (n : ℝ) ^ 2 * S2 * |b - a| + 2 * N * (M * (1 / 2 : ℝ) ^ n * |b - a|) ^ 2 := by
          rw [hR]; ring

end ChaosF.Proofs

module

public import ChaosF.Section3.SamplingDefs

/-! # Part F, Section 3: abstract hitting-set and kernel estimates (prefix `hs`, `dp_`)

`hs1`: a greedy hitting set of a family of finite sets, of size `(#X/μ) log #I + 1`.
`hs2`: the kernel integral `∫∫ (|u-u'|^3)⁻¹ 1_{|u-u'| ≥ δ/2}` over `[0,T]²` is at most `T 4/δ²`.
`hs3`: the sum of `meanSharp` over the tests of `S × range K`, slabs of length `a`, is at most
`#S² U² B⁴ (K a) 4/δ²`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter

/-! ## hs1: a greedy hitting set -/

theorem hs1_aux {α ι : Type*} [DecidableEq α] (X : Finset α) (F : ι → Finset α) (μ : ℝ) (hμ : 0 < μ) :
    ∀ n : ℕ, ∀ I : Finset ι, I.card = n → (∀ i ∈ I, F i ⊆ X) → (∀ i ∈ I, μ ≤ ((F i).card : ℝ)) →
      ∃ S ⊆ X, (∀ i ∈ I, (F i ∩ S).Nonempty) ∧
        (S.card : ℝ) ≤ ((X.card : ℝ) / μ) * Real.log (I.card : ℝ) + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I hI hFX hμF
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have hIe : I = ∅ := Finset.card_eq_zero.mp hI
    subst hIe
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    simp
  · rw [hI]
    obtain ⟨i0, hi0⟩ : I.Nonempty := Finset.card_pos.mp (hI ▸ hnpos)
    have hFne : (F i0).Nonempty := by
      apply Finset.card_pos.mp
      have h2 : (0:ℝ) < ((F i0).card : ℝ) := lt_of_lt_of_le hμ (hμF i0 hi0)
      exact_mod_cast h2
    have hXne : X.Nonempty := hFne.mono (hFX i0 hi0)
    have hXpos : (0:ℝ) < X.card := by exact_mod_cast hXne.card_pos
    have hnpos' : (0:ℝ) < n := by exact_mod_cast hnpos
    have hsum : ∑ x ∈ X, ((I.filter (fun i => x ∈ F i)).card : ℝ) = ∑ i ∈ I, ((F i).card : ℝ) := by
      have h1 : ∀ x, ((I.filter (fun i => x ∈ F i)).card : ℝ)
          = ∑ i ∈ I, (if x ∈ F i then (1:ℝ) else 0) := by
        intro x
        rw [Finset.sum_boole]
      simp only [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_boole]
      have hfilt : X.filter (fun x => x ∈ F i) = F i := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hFX i hi h, h⟩⟩
      rw [hfilt]
    have hcount : (n : ℝ) * μ ≤ ∑ x ∈ X, ((I.filter (fun i => x ∈ F i)).card : ℝ) := by
      rw [hsum]
      have h3 : ∑ i ∈ I, μ ≤ ∑ i ∈ I, ((F i).card : ℝ) := Finset.sum_le_sum hμF
      rw [Finset.sum_const, nsmul_eq_mul, hI] at h3
      exact h3
    obtain ⟨x0, hx0X, hmax⟩ :=
      Finset.exists_max_image X (fun x => (I.filter (fun i => x ∈ F i)).card) hXne
    have hcx : (n : ℝ) * μ ≤ (X.card : ℝ) * ((I.filter (fun i => x0 ∈ F i)).card : ℝ) := by
      have h4 := Finset.sum_le_card_nsmul X
        (fun x => ((I.filter (fun i => x ∈ F i)).card : ℝ))
        ((I.filter (fun i => x0 ∈ F i)).card : ℝ)
        (fun x hx => by exact_mod_cast hmax x hx)
      rw [nsmul_eq_mul] at h4
      linarith
    have hsplit := Finset.card_filter_add_card_filter_not (s := I) (fun i => x0 ∈ F i)
    rw [hI] at hsplit
    have hm0pos : (0:ℝ) < ((I.filter (fun i => x0 ∈ F i)).card : ℝ) := by
      by_contra hneg
      have hneg' : ((I.filter (fun i => x0 ∈ F i)).card : ℝ) ≤ 0 := not_lt.mp hneg
      have hp : (0:ℝ) < (n:ℝ) * μ := mul_pos hnpos' hμ
      nlinarith
    have hm0 : 0 < (I.filter (fun i => x0 ∈ F i)).card := by exact_mod_cast hm0pos
    have hnat : (I.filter (fun i => x0 ∉ F i)).card + (I.filter (fun i => x0 ∈ F i)).card = n := by
      omega
    have hreal : ((I.filter (fun i => x0 ∉ F i)).card : ℝ)
        + ((I.filter (fun i => x0 ∈ F i)).card : ℝ) = n := by
      exact_mod_cast hnat
    have hcx' : (n : ℝ) * μ / X.card ≤ ((I.filter (fun i => x0 ∈ F i)).card : ℝ) := by
      rw [div_le_iff₀ hXpos]
      linarith
    rcases Nat.eq_zero_or_pos (I.filter (fun i => x0 ∉ F i)).card with h0 | h0pos
    · refine ⟨{x0}, Finset.singleton_subset_iff.2 hx0X, ?_, ?_⟩
      · intro i hi
        by_cases hx : x0 ∈ F i
        · exact ⟨x0, Finset.mem_inter.2 ⟨hx, Finset.mem_singleton_self x0⟩⟩
        · have hmem : i ∈ I.filter (fun i => x0 ∉ F i) := Finset.mem_filter.2 ⟨hi, hx⟩
          have := Finset.card_pos.2 ⟨i, hmem⟩
          omega
      · simp only [Finset.card_singleton, Nat.cast_one]
        have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hnpos)
        have hq : 0 ≤ (X.card : ℝ) / μ := by positivity
        have := mul_nonneg hq hlog
        linarith
    · obtain ⟨S', hS'X, hS'cov, hS'card⟩ := ih _ (by omega) (I.filter (fun i => x0 ∉ F i)) rfl
        (fun i hi => hFX i (Finset.mem_filter.1 hi).1) (fun i hi => hμF i (Finset.mem_filter.1 hi).1)
      refine ⟨insert x0 S', Finset.insert_subset hx0X hS'X, ?_, ?_⟩
      · intro i hi
        by_cases hx : x0 ∈ F i
        · exact ⟨x0, Finset.mem_inter.2 ⟨hx, Finset.mem_insert_self _ _⟩⟩
        · obtain ⟨y, hy⟩ := hS'cov i (Finset.mem_filter.2 ⟨hi, hx⟩)
          exact ⟨y, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hy).1,
            Finset.mem_insert_of_mem (Finset.mem_inter.1 hy).2⟩⟩
      · have hcins : ((insert x0 S').card : ℝ) ≤ (S'.card : ℝ) + 1 := by
          exact_mod_cast Finset.card_insert_le x0 S'
        have hn'pos : (0:ℝ) < ((I.filter (fun i => x0 ∉ F i)).card : ℝ) := by
          exact_mod_cast h0pos
        have hμX : 0 < μ / X.card := div_pos hμ hXpos
        have h1 : 1 - μ / X.card ≤ Real.exp (-(μ / X.card)) := by
          have := Real.add_one_le_exp (-(μ / X.card))
          linarith
        have hle : ((I.filter (fun i => x0 ∉ F i)).card : ℝ) ≤ n * Real.exp (-(μ / X.card)) := by
          have h2 : (n:ℝ) * (1 - μ / X.card) ≤ n * Real.exp (-(μ / X.card)) :=
            mul_le_mul_of_nonneg_left h1 hnpos'.le
          have h3 : (n:ℝ) - n * μ / X.card = n * (1 - μ / X.card) := by ring
          linarith
        have hlog : Real.log ((I.filter (fun i => x0 ∉ F i)).card : ℝ)
            ≤ Real.log n - μ / X.card := by
          calc Real.log ((I.filter (fun i => x0 ∉ F i)).card : ℝ)
              ≤ Real.log (n * Real.exp (-(μ / X.card))) := Real.log_le_log hn'pos hle
            _ = Real.log n - μ / X.card := by
              rw [Real.log_mul hnpos'.ne' (Real.exp_pos _).ne', Real.log_exp]
              ring
        have hq0 : 0 ≤ (X.card : ℝ) / μ := by positivity
        have hqμ : (X.card : ℝ) / μ * (μ / X.card) = 1 := by
          field_simp
        have hmono := mul_le_mul_of_nonneg_left hlog hq0
        rw [mul_sub, hqμ] at hmono
        linarith

theorem dp_hs1 {α ι : Type*} [DecidableEq α] (X : Finset α) (I : Finset ι) (F : ι → Finset α)
    (μ : ℝ) (hμ : 0 < μ) (hF : ∀ i ∈ I, F i ⊆ X) (hc : ∀ i ∈ I, μ ≤ ((F i).card : ℝ)) :
    ∃ S ⊆ X, (∀ i ∈ I, (F i ∩ S).Nonempty) ∧
      (S.card : ℝ) ≤ ((X.card : ℝ) / μ) * Real.log (I.card : ℝ) + 1 :=
  hs1_aux X F μ hμ I.card I rfl hF hc

/-! ## hs2: the kernel integral -/

/-- The kernel `|w|^{-3}` cut off at `|w| ≥ δ/2`. -/
noncomputable def dp_kern (δ w : ℝ) : ℝ := if δ / 2 ≤ |w| then (|w| ^ 3)⁻¹ else 0

/-- The positive half of the kernel: `x^{-3}` on `[δ/2, ∞)`. -/
noncomputable def dp_G (δ x : ℝ) : ℝ := (Ici (δ / 2)).indicator (fun y : ℝ => (y ^ 3)⁻¹) x

lemma dp_kern_nonneg (δ w : ℝ) : 0 ≤ dp_kern δ w := by
  unfold dp_kern
  split_ifs <;> positivity

lemma dp_G_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ dp_G δ x := by
  unfold dp_G
  refine indicator_nonneg (fun y hy => ?_) x
  have hy' : δ / 2 ≤ y := hy
  have : 0 < y := lt_of_lt_of_le (by linarith) hy'
  positivity

lemma dp_kern_le {δ : ℝ} (hδ : 0 < δ) (w : ℝ) : dp_kern δ w ≤ dp_G δ w + dp_G δ (-w) := by
  have hpos : 0 ≤ dp_G δ w := dp_G_nonneg hδ w
  have hneg : 0 ≤ dp_G δ (-w) := dp_G_nonneg hδ (-w)
  unfold dp_kern
  split_ifs with h
  · rcases le_total 0 w with hw | hw
    · have hwa : |w| = w := abs_of_nonneg hw
      have hmem : w ∈ Ici (δ / 2) := by
        rw [mem_Ici]
        linarith
      have hG : dp_G δ w = (|w| ^ 3)⁻¹ := by
        simp only [dp_G, indicator_of_mem hmem, hwa]
      linarith
    · have hwa : |w| = -w := abs_of_nonpos hw
      have hmem : -w ∈ Ici (δ / 2) := by
        rw [mem_Ici]
        linarith
      have hG : dp_G δ (-w) = (|w| ^ 3)⁻¹ := by
        simp only [dp_G, indicator_of_mem hmem, hwa]
      linarith
  · linarith

lemma rpow_neg_three (y : ℝ) (hy : 0 ≤ y) : y ^ (-3 : ℝ) = (y ^ 3)⁻¹ := by
  rw [Real.rpow_neg hy]
  congr 1
  exact_mod_cast Real.rpow_natCast y 3

lemma dp_G_integrable {δ : ℝ} (hδ : 0 < δ) : Integrable (dp_G δ) := by
  have hc : 0 < δ / 2 := by linarith
  unfold dp_G
  rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  have h1 : IntegrableOn (fun y : ℝ => y ^ (-3 : ℝ)) (Ioi (δ / 2)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hc
  refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioi
  exact rpow_neg_three y (le_of_lt (lt_trans hc hy))

lemma dp_G_integral {δ : ℝ} (hδ : 0 < δ) : ∫ x, dp_G δ x = 2 / δ ^ 2 := by
  have hc : 0 < δ / 2 := by linarith
  unfold dp_G
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    setIntegral_congr_fun (f := fun y : ℝ => (y ^ 3)⁻¹) (g := fun y : ℝ => y ^ (-3 : ℝ))
      measurableSet_Ioi (fun y hy => (rpow_neg_three y (le_of_lt (lt_trans hc hy))).symm),
    integral_Ioi_rpow_of_lt (by norm_num) hc]
  rw [show (-3:ℝ) + 1 = -2 by norm_num, Real.rpow_neg hc.le, Real.rpow_two]
  field_simp

theorem dp_hs2 (δ T : ℝ) (hδ : 0 < δ) (hT : 0 ≤ T) :
    ∫ u in (0:ℝ)..T, ∫ u' in (0:ℝ)..T, (if δ / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0) ≤
      T * (4 / δ ^ 2) := by
  have hGi : Integrable (dp_G δ) := dp_G_integrable hδ
  have hGi' : Integrable (fun w => dp_G δ (-w)) := hGi.comp_neg
  have heq : ∫ w, (dp_G δ w + dp_G δ (-w)) = 4 / δ ^ 2 := by
    rw [integral_add hGi hGi', integral_neg_eq_self (dp_G δ) volume, dp_G_integral hδ]
    ring
  have inner : ∀ u : ℝ, ∫ u' in (0:ℝ)..T, (if δ / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0)
      ≤ 4 / δ ^ 2 := by
    intro u
    have h1 : ∫ u' in (0:ℝ)..T, (if δ / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0)
        = ∫ w in (u - T)..u, dp_kern δ w := by
      have := intervalIntegral.integral_comp_sub_left (fun w => dp_kern δ w) (a := 0) (b := T) u
      rw [sub_zero] at this
      exact this
    rw [h1, intervalIntegral.integral_of_le (by linarith : u - T ≤ u)]
    have hint : ∫ w in Ioc (u - T) u, dp_kern δ w
        ≤ ∫ w in Ioc (u - T) u, (dp_G δ w + dp_G δ (-w)) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => dp_kern_nonneg δ w)
        ((hGi.add hGi').integrableOn) (Filter.Eventually.of_forall fun w => dp_kern_le hδ w)
    have hle : ∫ w in Ioc (u - T) u, (dp_G δ w + dp_G δ (-w)) ≤ ∫ w, (dp_G δ w + dp_G δ (-w)) :=
      setIntegral_le_integral (hGi.add hGi')
        (Filter.Eventually.of_forall fun w => add_nonneg (dp_G_nonneg hδ w) (dp_G_nonneg hδ (-w)))
    linarith
  rw [intervalIntegral.integral_of_le hT]
  have hnn : ∀ u : ℝ, 0 ≤ ∫ u' in (0:ℝ)..T, (if δ / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0) :=
    fun u => intervalIntegral.integral_nonneg hT (fun u' _ => by split_ifs <;> positivity)
  calc ∫ u in Ioc 0 T, ∫ u' in (0:ℝ)..T, (if δ / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0)
      ≤ ∫ _u in Ioc 0 T, (4 / δ ^ 2) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hnn)
          (integrableOn_const (by simp)) (Filter.Eventually.of_forall inner)
    _ = T * (4 / δ ^ 2) := by
        rw [setIntegral_const]
        simp [hT]

/-! ## hs3: the sum of `meanSharp` over a family of slabs -/

lemma dp_kern_meas (δ : ℝ) : Measurable (fun p : ℝ × ℝ => dp_kern δ (p.1 - p.2)) := by
  unfold dp_kern
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const

lemma dp_kern_bdd {δ : ℝ} (hδ : 0 < δ) (w : ℝ) : ‖dp_kern δ w‖ ≤ ((δ / 2) ^ 3)⁻¹ := by
  rw [Real.norm_of_nonneg (dp_kern_nonneg δ w)]
  unfold dp_kern
  split_ifs with h
  · apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) h 3
  · positivity

lemma bdd_ii (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ x, ‖f x‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := M) (by simp) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)

lemma par_meas {F : ℝ → ℝ → ℝ} (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) {c d : ℝ} (hcd : c ≤ d) :
    Measurable fun u => ∫ u' in c..d, F u u' := by
  simp only [intervalIntegral.integral_of_le hcd]
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc c d))).measurable

lemma par_ii {F : ℝ → ℝ → ℝ} (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) {M : ℝ}
    (hb : ∀ u u', ‖F u u'‖ ≤ M) {c d : ℝ} (hcd : c ≤ d) (a b : ℝ) :
    IntervalIntegrable (fun u => ∫ u' in c..d, F u u') volume a b :=
  bdd_ii _ (par_meas hF hcd) (M * |d - c|)
    (fun u => intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hb u x)) a b

/-- Splitting a square of slabs of length `a` into `K × K` rectangles. -/
lemma dp_rect {F : ℝ → ℝ → ℝ} (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2) {M : ℝ}
    (hb : ∀ u u', ‖F u u'‖ ≤ M) {a : ℝ} (ha : 0 ≤ a) (K : ℕ) :
    ∑ l ∈ Finset.range K, ∑ l' ∈ Finset.range K,
        ∫ u in ((l : ℝ) * a)..((l : ℝ) * a + a), ∫ u' in ((l' : ℝ) * a)..((l' : ℝ) * a + a), F u u'
      = ∫ u in (0:ℝ)..((K : ℝ) * a), ∫ u' in (0:ℝ)..((K : ℝ) * a), F u u' := by
  have hFu : ∀ u : ℝ, Measurable fun u' => F u u' := fun u =>
    hF.comp (measurable_const.prodMk measurable_id)
  have hsum_in : ∀ u : ℝ, ∑ l' ∈ Finset.range K,
      ∫ u' in ((l' : ℝ) * a)..((l' : ℝ) * a + a), F u u'
        = ∫ u' in (0:ℝ)..((K : ℝ) * a), F u u' := by
    intro u
    have := intervalIntegral.sum_integral_adjacent_intervals (f := fun u' => F u u') (μ := volume)
      (a := fun k : ℕ => (k : ℝ) * a) (n := K)
      (fun k _ => bdd_ii _ (hFu u) M (fun x => hb u x) _ _)
    simp only [Nat.cast_succ, add_mul, one_mul, Nat.cast_zero, zero_mul] at this
    exact this
  have hinner : ∀ l ∈ Finset.range K, ∑ l' ∈ Finset.range K,
      ∫ u in ((l : ℝ) * a)..((l : ℝ) * a + a), ∫ u' in ((l' : ℝ) * a)..((l' : ℝ) * a + a), F u u'
        = ∫ u in ((l : ℝ) * a)..((l : ℝ) * a + a), ∫ u' in (0:ℝ)..((K : ℝ) * a), F u u' := by
    intro l _
    have key : ∫ u in ((l : ℝ) * a)..((l : ℝ) * a + a), ∑ l' ∈ Finset.range K,
        ∫ u' in ((l' : ℝ) * a)..((l' : ℝ) * a + a), F u u'
          = ∑ l' ∈ Finset.range K, ∫ u in ((l : ℝ) * a)..((l : ℝ) * a + a),
            ∫ u' in ((l' : ℝ) * a)..((l' : ℝ) * a + a), F u u' :=
      intervalIntegral.integral_finsetSum
        (fun l' _ => par_ii hF hb (show (l' : ℝ) * a ≤ (l' : ℝ) * a + a by linarith) _ _)
    rw [← key]
    exact intervalIntegral.integral_congr (fun u _ => hsum_in u)
  calc _ = ∑ l ∈ Finset.range K,
        ∫ u in ((l : ℝ) * a)..((l : ℝ) * a + a), ∫ u' in (0:ℝ)..((K : ℝ) * a), F u u' :=
        Finset.sum_congr rfl hinner
    _ = _ := by
      have := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun u => ∫ u' in (0:ℝ)..((K : ℝ) * a), F u u') (μ := volume)
        (a := fun k : ℕ => (k : ℝ) * a) (n := K)
        (fun k _ => par_ii hF hb (show (0:ℝ) ≤ (K : ℝ) * a by positivity) _ _)
      simp only [Nat.cast_succ, add_mul, one_mul, Nat.cast_zero, zero_mul] at this
      exact this

/-- The slab integral of the kernel between the slabs `l` and `l'` of length `a`. -/
noncomputable def dp_slab (δ a : ℝ) (l l' : ℕ) : ℝ :=
  ∫ u in ((l : ℝ) * a)..((l : ℝ) * a + a), ∫ u' in ((l' : ℝ) * a)..((l' : ℝ) * a + a),
    dp_kern δ (u - u')

lemma dp_ms_nonneg (D : ℝ) (τ τ' : VisitTest) (hτ : 0 ≤ τ.len) (hτ' : 0 ≤ τ'.len)
    (hU : 0 ≤ τ.U) (hU' : 0 ≤ τ'.U) : 0 ≤ VisitTest.meanSharp D τ τ' := by
  unfold VisitTest.meanSharp
  have hc : 0 ≤ τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 := by positivity
  apply mul_nonneg hc
  apply intervalIntegral.integral_nonneg (by linarith)
  intro u _
  apply intervalIntegral.integral_nonneg (by linarith)
  intro u' _
  split_ifs <;> positivity

lemma dp_double_sum {ι : Type*} (S : Finset ι) (K : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ S ×ˢ Finset.range K, ∑ q ∈ S ×ˢ Finset.range K, f p.2 q.2
      = (S.card : ℝ) ^ 2 * ∑ l ∈ Finset.range K, ∑ l' ∈ Finset.range K, f l l' := by
  simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  ring_nf

theorem dp_hs3 {ι : Type*} (δ a B U : ℝ) (K : ℕ) (S : Finset ι) (τ : ι → ℕ → VisitTest)
    (hδ : 0 < δ) (ha : 0 < a) (hU : 0 ≤ U)
    (hτ : ∀ i ∈ S, ∀ l ∈ Finset.range K,
      (τ i l).start = (l : ℝ) * a ∧ (τ i l).len = a ∧ (τ i l).B = B ∧ (τ i l).U = U) :
    ∑ x ∈ (S ×ˢ Finset.range K).image (fun p => τ p.1 p.2),
        ∑ y ∈ (S ×ˢ Finset.range K).image (fun p => τ p.1 p.2), VisitTest.meanSharp δ x y
      ≤ (S.card : ℝ) ^ 2 * (U ^ 2 * B ^ 4) * ((K : ℝ) * a) * (4 / δ ^ 2) := by
  have hnn : ∀ p ∈ S ×ˢ Finset.range K, ∀ q ∈ S ×ˢ Finset.range K,
      0 ≤ VisitTest.meanSharp δ (τ p.1 p.2) (τ q.1 q.2) := by
    intro p hp q hq
    have hp' := hτ p.1 (Finset.mem_product.1 hp).1 p.2 (Finset.mem_product.1 hp).2
    have hq' := hτ q.1 (Finset.mem_product.1 hq).1 q.2 (Finset.mem_product.1 hq).2
    exact dp_ms_nonneg δ _ _ (by rw [hp'.2.1]; exact ha.le) (by rw [hq'.2.1]; exact ha.le)
      (by rw [hp'.2.2.2]; exact hU) (by rw [hq'.2.2.2]; exact hU)
  have hnn' : ∀ x ∈ (S ×ˢ Finset.range K).image (fun p => τ p.1 p.2),
      ∀ y ∈ (S ×ˢ Finset.range K).image (fun p => τ p.1 p.2), 0 ≤ VisitTest.meanSharp δ x y := by
    intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact hnn p hp q hq
  have hms : ∀ p ∈ S ×ˢ Finset.range K, ∀ q ∈ S ×ˢ Finset.range K,
      VisitTest.meanSharp δ (τ p.1 p.2) (τ q.1 q.2) = (U * U * B ^ 2 * B ^ 2) * dp_slab δ a p.2 q.2 := by
    intro p hp q hq
    have hp' := hτ p.1 (Finset.mem_product.1 hp).1 p.2 (Finset.mem_product.1 hp).2
    have hq' := hτ q.1 (Finset.mem_product.1 hq).1 q.2 (Finset.mem_product.1 hq).2
    unfold VisitTest.meanSharp dp_slab
    rw [hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2, hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2]
    rfl
  have step1 : ∑ x ∈ (S ×ˢ Finset.range K).image (fun p => τ p.1 p.2),
      ∑ y ∈ (S ×ˢ Finset.range K).image (fun p => τ p.1 p.2), VisitTest.meanSharp δ x y
      ≤ ∑ p ∈ S ×ˢ Finset.range K, ∑ q ∈ S ×ˢ Finset.range K,
          VisitTest.meanSharp δ (τ p.1 p.2) (τ q.1 q.2) := by
    refine le_trans (Finset.sum_le_sum fun x hx => Finset.sum_image_le_of_nonneg
      (fun y hy => hnn' x hx y hy)) ?_
    refine Finset.sum_image_le_of_nonneg (fun x hx => Finset.sum_nonneg fun q hq => ?_)
    exact hnn' x hx _ (Finset.mem_image_of_mem _ hq)
  have hrect : ∑ l ∈ Finset.range K, ∑ l' ∈ Finset.range K, dp_slab δ a l l'
      = ∫ u in (0:ℝ)..((K : ℝ) * a), ∫ u' in (0:ℝ)..((K : ℝ) * a), dp_kern δ (u - u') :=
    dp_rect (F := fun u u' => dp_kern δ (u - u')) (dp_kern_meas δ) (fun u u' => dp_kern_bdd hδ _)
      ha.le K
  have hint := dp_hs2 δ ((K : ℝ) * a) hδ (by positivity)
  have hbound : ∑ l ∈ Finset.range K, ∑ l' ∈ Finset.range K, dp_slab δ a l l' ≤ (K : ℝ) * a * (4 / δ ^ 2) := by
    rw [hrect]
    exact hint
  have hc0 : 0 ≤ (S.card : ℝ) ^ 2 * (U * U * B ^ 2 * B ^ 2) := by positivity
  calc _ ≤ ∑ p ∈ S ×ˢ Finset.range K, ∑ q ∈ S ×ˢ Finset.range K,
          VisitTest.meanSharp δ (τ p.1 p.2) (τ q.1 q.2) := step1
    _ = ∑ p ∈ S ×ˢ Finset.range K, ∑ q ∈ S ×ˢ Finset.range K,
          (U * U * B ^ 2 * B ^ 2) * dp_slab δ a p.2 q.2 :=
        Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hms p hp q hq
    _ = (S.card : ℝ) ^ 2 * (U * U * B ^ 2 * B ^ 2) *
          ∑ l ∈ Finset.range K, ∑ l' ∈ Finset.range K, dp_slab δ a l l' := by
        have h := dp_double_sum S K (fun l l' => dp_slab δ a l l')
        simp only [← Finset.mul_sum]
        rw [h]
        ring
    _ ≤ (S.card : ℝ) ^ 2 * (U * U * B ^ 2 * B ^ 2) * ((K : ℝ) * a * (4 / δ ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound hc0
    _ = (S.card : ℝ) ^ 2 * (U ^ 2 * B ^ 4) * ((K : ℝ) * a) * (4 / δ ^ 2) := by ring

end ChaosF.Proofs

end

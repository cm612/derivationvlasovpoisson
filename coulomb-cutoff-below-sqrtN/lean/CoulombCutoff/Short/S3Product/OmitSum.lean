module

public import CoulombCutoff.Short.S3Product.OmitUnion
public import CoulombCutoff.Short.S3Product.OmitBase
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 4, step (4): summation over lengths and levels

Realises step (4) of the proof of Lemma 4 (rev4 L448-451; node A.S3.12; Q8: asserted): "since
`k_a ≥ √D₀`, summation over lengths and levels with `∑_a k_a ≥ p` costs at most `e^{-c p log N}`".
Lean form: the greedy removed set has at least `p` elements with probability at most
`e^{-c p log N}` (`c > 0` depends only on `C₁`), `N ≥ N₀(C₁)`. Used with `omitGreedy_spec`
(the removed set is a union of `l` disjoint groups with `∑ k_a = |R|`), `omit_union_bound`
(A.S3.10) and `omit_base_le` (A.S3.11): the sum over `(l, (m_a))` with `∑ k_a ≥ p` is
`≤ ∑ D₀^{-(1/6) ∑ k_a}` times the number `(count N)^l` of level choices, using `N^{C₀ l} ≤ D₀^{k_a/6 ·l}`.
Hence "`≥ p`" can be replaced by "`≥ A p`" for every `A`, and the failure probability is `≤ e^{-Ap}`
for `N ≥ N₀(A)`: `omit_failure_prob_le_param`.

Main declarations: `omit_failure_prob_le`, `omit_failure_prob_le_param`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Combinatorial extraction: if `∑ k ≥ p > 0` and every `k a ≥ s`, there is a subfamily `T`
with `∑_T k ≥ p` and `(|T| - 1) s < p`. -/
theorem exists_small_subfamily {l : ℕ} (k : Fin l → ℕ) {s p : ℝ} (hp : 0 < p)
    (hk : ∀ a, s ≤ k a) (hsum : p ≤ ∑ a, (k a : ℝ)) :
    ∃ T : Finset (Fin l), p ≤ ∑ a ∈ T, (k a : ℝ) ∧ 1 ≤ T.card ∧ ((T.card : ℝ) - 1) * s < p := by
  classical
  have hex : ∃ n, ∃ T : Finset (Fin l), T.card = n ∧ p ≤ ∑ a ∈ T, (k a : ℝ) :=
    ⟨_, Finset.univ, rfl, hsum⟩
  obtain ⟨T, hTc, hT⟩ := Nat.find_spec hex
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h; simp at hT; linarith
  obtain ⟨a, ha⟩ := hne
  refine ⟨T, hT, Finset.card_pos.2 ⟨a, ha⟩, ?_⟩
  have hlt : T.card - 1 < Nat.find hex := by
    rw [hTc]; have := Finset.card_pos.2 ⟨a, ha⟩; omega
  have hnot := Nat.find_min hex hlt
  push Not at hnot
  have h1 := hnot (T.erase a) (Finset.card_erase_of_mem ha)
  have h2 : (((T.erase a).card : ℕ) : ℝ) * s ≤ ∑ b ∈ T.erase a, (k b : ℝ) := by
    calc (((T.erase a).card : ℕ) : ℝ) * s = ∑ b ∈ T.erase a, s := by simp
      _ ≤ _ := Finset.sum_le_sum fun b _ => hk b
  rw [Finset.card_erase_of_mem ha] at h2
  have hc : 1 ≤ T.card := Finset.card_pos.2 ⟨a, ha⟩
  have : (((T.card - 1 : ℕ) : ℝ)) = (T.card : ℝ) - 1 := by
    rw [Nat.cast_sub hc]; simp
  rw [this] at h2
  linarith

/-- Restricting an omission configuration to a subfamily `T` of its groups. -/
theorem IsOmitConfig.restrict {N : ℕ} {H : Phase → Phase → ℝ} {D₀ : ℝ} {Z : Config N} {l : ℕ}
    {c : Fin l → Fin N} {m : Fin l → ℕ} {g : Fin l → Finset (Fin N)}
    (h : IsOmitConfig H D₀ Z l c m g) (T : Finset (Fin l)) :
    IsOmitConfig H D₀ Z T.card (fun a => c (T.orderEmbOfFin rfl a))
      (fun a => m (T.orderEmbOfFin rfl a)) (fun a => g (T.orderEmbOfFin rfl a)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun a => h1 _, fun a b hab => h2 _ _ ?_, fun a => h3 _, fun a => h4 _⟩
  intro heq
  exact hab ((T.orderEmbOfFin rfl).injective heq)

theorem sum_orderEmbOfFin {l : ℕ} (T : Finset (Fin l)) (f : Fin l → ℝ) :
    ∑ a : Fin T.card, f (T.orderEmbOfFin rfl a) = ∑ x ∈ T, f x := by
  classical
  rw [← Finset.sum_image (s := (Finset.univ : Finset (Fin T.card)))
    (g := fun a => T.orderEmbOfFin rfl a) (f := f) (fun a _ b _ h => (T.orderEmbOfFin rfl).injective h)]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩; exact Finset.orderEmbOfFin_mem T rfl a
  · intro hx
    have : x ∈ Set.range (T.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this

/-- **Step (4) (A.S3.12; Q8).** -/
theorem omit_failure_prob_le (C₁ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure Phase), IsProbabilityMeasure μ →
      ∀ (H : Phase → Phase → ℝ), Measurable (Function.uncurry H) →
      (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ Λ : ℝ, 1 ≤ Λ → Λ ≤ C₁ * Real.log N ^ C₁ →
      (∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ Λ) →
        Measure.pi (fun _ : Fin N => μ)
          {Z | pScale N ≤ ((omitGreedy H (D0Scale N) Z).card : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(c * pScale N * Real.log N))) := by
  classical
  obtain ⟨C₀, hC₀⟩ := omit_union_bound
  obtain ⟨N₁, hN₁⟩ := omit_base_le C₁
  set B0 : ℝ := max C₀ 0 with hB0
  set B : ℝ := B0 + 4 with hB
  have hB0nn : 0 ≤ B0 := le_max_right _ _
  have hBpos : 0 < B := by linarith
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop, (4800 * (1 + B)) ^ 2 ≤ D0Scale N := by
    have := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 200 by norm_num)).comp tendsto_natCast_atTop_atTop
    exact this.eventually (Filter.eventually_ge_atTop ((4800 * (1 + B)) ^ 2))
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop, 2400 * (1 + B) ≤ pScale N := by
    have := (tendsto_rpow_atTop (show (0 : ℝ) < 7 / 50 by norm_num)).comp tendsto_natCast_atTop_atTop
    exact this.eventually (Filter.eventually_ge_atTop (2400 * (1 + B)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 (hev1.and (hev2.and (Filter.eventually_ge_atTop 3)))
  refine ⟨1 / 1200, by norm_num, max N₁ N₂, fun N hN μ hμ H hH hb Λ hΛ1 hΛ hI => ?_⟩
  obtain ⟨hD1, hp1, hN3⟩ := hN₂ N (le_trans (le_max_right _ _) hN)
  have hbase := hN₁ N (le_trans (le_max_left _ _) hN) Λ hΛ1 hΛ
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1r : (1 : ℝ) ≤ N := by linarith
  set D : ℝ := D0Scale N with hDdef
  set p : ℝ := pScale N with hpdef
  set K : ℕ := omitLevelCount N with hKdef
  have hD1' : 1 ≤ D := le_trans (by nlinarith) hD1
  have hDpos : 0 < D := by linarith
  have hppos : 0 < p := by
    have : 0 < 2400 * (1 + B) := by positivity
    linarith
  have hsqD : 4800 * (1 + B) ≤ Real.sqrt D := Real.le_sqrt_of_sq_le hD1
  have hsqpos : 0 < Real.sqrt D := lt_of_lt_of_le (by positivity) hsqD
  have hlogN : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hlogD : Real.log D = Real.log N / 200 := by
    rw [hDdef]; unfold D0Scale; rw [Real.log_rpow hNpos]; ring
  -- group sizes
  have hk_lb : ∀ m : ℕ, Real.sqrt D / 2 ≤ (omitGroupSize D (omitLevel m) : ℝ) := by
    intro m
    have hu := omitLevel_pos m
    have hu2 := omitLevel_le_two m
    have h1 : Real.sqrt D / omitLevel m ≤ (omitGroupSize D (omitLevel m) : ℝ) := Nat.le_ceil _
    refine le_trans ?_ h1
    exact div_le_div_of_nonneg_left hsqpos.le hu hu2
  -- one term
  have hterm : ∀ (l : ℕ) (mm : Fin l → Fin K),
      p ≤ ∑ a, (omitGroupSize D (omitLevel (mm a)) : ℝ) →
      Measure.pi (fun _ : Fin N => μ)
        {Z | ∃ (c : Fin l → Fin N) (g : Fin l → Finset (Fin N)),
          IsOmitConfig H D Z l c (fun a => (mm a : ℕ)) g} ≤
        ENNReal.ofReal ((N : ℝ) ^ (C₀ * l) * D ^ (-(p / 3))) := by
    intro l mm hsum
    have h := hC₀ N (by omega) μ hμ H hH hb Λ hΛ1 hI D hDpos l (fun a => (mm a : ℕ))
      (fun a => (mm a).2)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbd : ∀ a : Fin l, 0 ≤ Real.exp 1 * N * min 1 (Λ / (N * omitLevel (mm a))) /
          omitGroupSize D (omitLevel (mm a)) := by
      intro a
      have hu := omitLevel_pos (mm a)
      have : 0 ≤ Λ / (N * omitLevel (mm a)) := by
        have : 0 ≤ Λ := by linarith
        positivity
      have := le_min zero_le_one this
      positivity
    calc ∏ a, (Real.exp 1 * N * min 1 (Λ / (N * omitLevel (mm a))) /
            omitGroupSize D (omitLevel (mm a))) ^ omitGroupSize D (omitLevel (mm a))
        ≤ ∏ a : Fin l, (D ^ (-(1 / 3 : ℝ))) ^ omitGroupSize D (omitLevel (mm a)) :=
          Finset.prod_le_prod₀ (fun a _ => pow_nonneg (hbd a) _) fun a _ =>
            pow_le_pow_left₀ (hbd a) (hbase _ (mm a).2) _
      _ = (D ^ (-(1 / 3 : ℝ))) ^ (∑ a : Fin l, omitGroupSize D (omitLevel (mm a))) :=
          Finset.prod_pow_eq_pow_sum _ _ _
      _ = D ^ (-(1 / 3 : ℝ) * ((∑ a : Fin l, omitGroupSize D (omitLevel (mm a)) : ℕ) : ℝ)) := by
          rw [Real.rpow_mul hDpos.le, Real.rpow_natCast]
      _ ≤ D ^ (-(p / 3)) := by
          refine Real.rpow_le_rpow_of_exponent_le hD1' ?_
          push_cast
          linarith
  set L : ℕ := ⌊2 * p / Real.sqrt D⌋₊ + 1 with hLdef
  set E : (l : ℕ) → (Fin l → Fin K) → Set (Config N) := fun l mm =>
    {Z | ∃ (c : Fin l → Fin N) (g : Fin l → Finset (Fin N)),
          IsOmitConfig H D Z l c (fun a => (mm a : ℕ)) g} with hE
  have hsub : {Z : Config N | p ≤ ((omitGreedy H D Z).card : ℝ)} ⊆
      ⋃ l ∈ Finset.range (L + 1), ⋃ mm ∈ (Finset.univ : Finset (Fin l → Fin K)).filter
        (fun mm => p ≤ ∑ a, (omitGroupSize D (omitLevel (mm a)) : ℝ)), E l mm := by
    intro Z hZ
    obtain ⟨l, c, m, g, hcfg, hR⟩ := omitGreedy_spec H hDpos Z
    have hcard : ((omitGreedy H D Z).card : ℝ) = ∑ a, (omitGroupSize D (omitLevel (m a)) : ℝ) := by
      rw [hR, Finset.card_biUnion (fun a _ b _ hab => hcfg.2.1 a b hab)]
      push_cast
      exact Finset.sum_congr rfl fun a _ => by rw [hcfg.2.2.1 a]
    have hsum : p ≤ ∑ a, (omitGroupSize D (omitLevel (m a)) : ℝ) := hcard ▸ hZ
    obtain ⟨T, hT1, hT2, hT3⟩ := exists_small_subfamily (fun a => omitGroupSize D (omitLevel (m a)))
      (s := Real.sqrt D / 2) hppos (fun a => hk_lb _) hsum
    have hcfg' := hcfg.restrict T
    have hTL : T.card ≤ L := by
      have h1 : (T.card : ℝ) - 1 < 2 * p / Real.sqrt D := by
        rw [lt_div_iff₀ hsqpos]; linarith
      have h2 : (((T.card - 1 : ℕ)) : ℝ) ≤ 2 * p / Real.sqrt D := by
        rw [Nat.cast_sub hT2]; simp only [Nat.cast_one]; exact h1.le
      have := Nat.le_floor h2
      omega
    simp only [Set.mem_iUnion]
    refine ⟨T.card, Finset.mem_range.2 (by omega),
      fun a => ⟨m (T.orderEmbOfFin rfl a), hcfg.1 _⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [sum_orderEmbOfFin T (fun x => (omitGroupSize D (omitLevel (m x)) : ℝ))]
      exact hT1
    · exact ⟨_, _, hcfg'⟩
  have hmeas_le : Measure.pi (fun _ : Fin N => μ) {Z | p ≤ ((omitGreedy H D Z).card : ℝ)} ≤
      ENNReal.ofReal (((L : ℝ) + 1) * ((N : ℝ) ^ B) ^ L * D ^ (-(p / 3))) := by
    have hKle : K ≤ N ^ 4 := by
      have h1 : Nat.log 2 (N ^ 3) ≤ N ^ 3 := Nat.log_le_self _ _
      have h2 : 8 ≤ N ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ N ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h3 : 2 * N ^ 3 ≤ N ^ 4 := by
        calc 2 * N ^ 3 ≤ N * N ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = N ^ 4 := by ring
      rw [hKdef]; unfold omitLevelCount; omega
    have hKN : ∀ l ≤ L, (K : ℝ) ^ l * (N : ℝ) ^ (C₀ * l) ≤ ((N : ℝ) ^ B) ^ L := by
      intro l hl
      have hK : (K : ℝ) ≤ (N : ℝ) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast hKle
      have hC : (N : ℝ) ^ (C₀ * l) ≤ ((N : ℝ) ^ B0) ^ l := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        refine Real.rpow_le_rpow_of_exponent_le hN1r ?_
        have : C₀ ≤ B0 := le_max_left _ _
        exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      calc (K : ℝ) ^ l * (N : ℝ) ^ (C₀ * l) ≤ ((N : ℝ) ^ (4 : ℝ)) ^ l * ((N : ℝ) ^ B0) ^ l :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hK _) hC (by positivity) (by positivity)
        _ = ((N : ℝ) ^ B) ^ l := by
            rw [← mul_pow, ← Real.rpow_add hNpos, hB]; congr 2; ring
        _ ≤ ((N : ℝ) ^ B) ^ L :=
            pow_le_pow_right₀ (Real.one_le_rpow hN1r hBpos.le) hl
    have hlbl : ∀ l ∈ Finset.range (L + 1),
        Measure.pi (fun _ : Fin N => μ) (⋃ mm ∈ (Finset.univ : Finset (Fin l → Fin K)).filter
          (fun mm => p ≤ ∑ a, (omitGroupSize D (omitLevel (mm a)) : ℝ)), E l mm) ≤
        ENNReal.ofReal (((N : ℝ) ^ B) ^ L * D ^ (-(p / 3))) := by
      intro l hl
      have hl' : l ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun mm hmm => hterm l mm (Finset.mem_filter.1 hmm).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcardle : (((Finset.univ : Finset (Fin l → Fin K)).filter
          (fun mm => p ≤ ∑ a, (omitGroupSize D (omitLevel (mm a)) : ℝ))).card : ℝ) ≤ (K : ℝ) ^ l := by
        have : ((Finset.univ : Finset (Fin l → Fin K)).filter
          (fun mm => p ≤ ∑ a, (omitGroupSize D (omitLevel (mm a)) : ℝ))).card ≤ K ^ l := by
          calc _ ≤ (Finset.univ : Finset (Fin l → Fin K)).card := Finset.card_filter_le _ _
            _ = K ^ l := by simp
        exact_mod_cast this
      have hDnn : 0 ≤ D ^ (-(p / 3)) := by positivity
      calc _ ≤ (K : ℝ) ^ l * ((N : ℝ) ^ (C₀ * l) * D ^ (-(p / 3))) :=
            mul_le_mul_of_nonneg_right hcardle (by positivity)
        _ = ((K : ℝ) ^ l * (N : ℝ) ^ (C₀ * l)) * D ^ (-(p / 3)) := by ring
        _ ≤ ((N : ℝ) ^ B) ^ L * D ^ (-(p / 3)) := mul_le_mul_of_nonneg_right (hKN l hl') hDnn
    refine (measure_mono hsub).trans ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum hlbl).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    push_cast; ring
  refine hmeas_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hLle : (L : ℝ) ≤ 2 * p / Real.sqrt D + 1 := by
    rw [hLdef]; push_cast
    have := Nat.floor_le (show 0 ≤ 2 * p / Real.sqrt D by positivity)
    linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have e1 : ((N : ℝ) ^ B) ^ L = Real.exp ((L : ℝ) * (Real.log N * B)) := by
    rw [Real.rpow_def_of_pos hNpos, ← Real.exp_natCast_mul]
  have e2 : D ^ (-(p / 3)) = Real.exp (-(p * Real.log N / 600)) := by
    rw [Real.rpow_def_of_pos hDpos, hlogD]; congr 1; ring
  have e3 : (L : ℝ) + 1 ≤ Real.exp L := by linarith [Real.add_one_le_exp (L : ℝ)]
  have h4 : (1 + B) * (2 * p / Real.sqrt D) ≤ p / 2400 := by
    rw [← mul_div_assoc, div_le_iff₀ hsqpos]
    have : (1 + B) * (2 * p) ≤ p / 2400 * (4800 * (1 + B)) := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left hsqD (by positivity))
  have h5 : (1 + B) ≤ p / 2400 := by linarith
  have h6 : (L : ℝ) + (L : ℝ) * (Real.log N * B) ≤ p * Real.log N / 1200 := by
    have hlogL : (L : ℝ) ≤ L * Real.log N := by nlinarith
    calc (L : ℝ) + (L : ℝ) * (Real.log N * B) ≤ L * Real.log N * (1 + B) := by nlinarith
      _ ≤ (2 * p / Real.sqrt D + 1) * Real.log N * (1 + B) := by
          have : 0 ≤ Real.log N * (1 + B) := by positivity
          nlinarith
      _ = ((1 + B) * (2 * p / Real.sqrt D) + (1 + B)) * Real.log N := by ring
      _ ≤ (p / 2400 + p / 2400) * Real.log N :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = p * Real.log N / 1200 := by ring
  rw [e1, e2]
  calc ((L : ℝ) + 1) * Real.exp ((L : ℝ) * (Real.log N * B)) * Real.exp (-(p * Real.log N / 600))
      ≤ Real.exp L * Real.exp ((L : ℝ) * (Real.log N * B)) * Real.exp (-(p * Real.log N / 600)) := by
        gcongr
    _ = Real.exp ((L : ℝ) + (L : ℝ) * (Real.log N * B) + -(p * Real.log N / 600)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-(1 / 1200 * p * Real.log N)) := by
        apply Real.exp_le_exp.2
        nlinarith

/-- Parameter form of step (4) (A.S3.12): for every `A ≥ 1` there is `N₀` such that the greedy
rule removes fewer than `p` labels, with parameter `A`. -/
theorem omit_failure_prob_le_param (C₁ : ℝ) :
    ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure Phase),
      IsProbabilityMeasure μ → ∀ (H : Phase → Phase → ℝ), Measurable (Function.uncurry H) →
      (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ Λ : ℝ, 1 ≤ Λ → Λ ≤ C₁ * Real.log N ^ C₁ →
      (∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ Λ) →
        ParamExceptional A N μ
          {Z | pScale N ≤ ((omitGreedy H (D0Scale N) Z).card : ℝ)} := by
  intro A hA
  obtain ⟨c, hc, N₁, hN₁⟩ := omit_failure_prob_le C₁
  refine ⟨max N₁ ⌈Real.exp (A / c)⌉₊, fun N hN μ hμ H hH hb Λ hΛ1 hΛ hI => ?_⟩
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN) μ hμ H hH hb Λ hΛ1 hΛ hI
  refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have hNe : Real.exp (A / c) ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNe
  have hlog : A / c ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hp : 0 ≤ pScale N := by unfold pScale; positivity
  rw [div_le_iff₀ hc] at hlog
  nlinarith

end CoulombCutoff

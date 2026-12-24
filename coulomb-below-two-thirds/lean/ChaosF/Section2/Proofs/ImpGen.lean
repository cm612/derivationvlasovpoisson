module

public import ChaosF.Section2.Proofs.ImpDyad

/-! # Part F, Section 2: deterministic impulse bound for two row families (file ImpGen)

Helper prefix `ig_`.  `ig_gen`: for two families `Yd`, `Yr` of bounded measurable rows, the impulse bound of
`id_impulse` for `Yd` (uniform in the time `t ∈ uIcc a b`, via the supremum `s i`), and for `i` outside `R` the
bound is transferred to `Yr` plus the `L¹` difference `∫_{uIoc a b} ‖Yd - Yr‖ ≤ Q`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- A bounded measurable row is interval integrable, with the bound needed only on `uIcc x y`. -/
lemma ig_ii {f : ℝ → Pos} (hf : Measurable f) {x y C : ℝ} (hC : ∀ u ∈ uIcc x y, ‖f u‖ ≤ C) :
    IntervalIntegrable f volume x y := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable ?_
  · simp only [Set.uIoc]
    exact measure_Ioc_lt_top.ne
  · exact (ae_restrict_mem measurableSet_uIoc).mono fun u hu => hC u (uIoc_subset_uIcc hu)

/-- Two points of `uIcc a b` are at distance at most `|b - a|`. -/
lemma ig_dist {a b t u : ℝ} (ht : t ∈ uIcc a b) (hu : u ∈ uIcc a b) : |t - u| ≤ |b - a| := by
  rcases le_total a b with hab | hab
  · rw [Set.uIcc_of_le hab] at ht hu
    have hba : 0 ≤ b - a := sub_nonneg.2 hab
    rw [abs_of_nonneg hba]
    exact abs_le.2 ⟨by linarith [ht.1, ht.2, hu.1, hu.2], by linarith [ht.1, ht.2, hu.1, hu.2]⟩
  · rw [Set.uIcc_of_ge hab] at ht hu
    have hba : b - a ≤ 0 := sub_nonpos.2 hab
    rw [abs_of_nonpos hba]
    exact abs_le.2 ⟨by linarith [ht.1, ht.2, hu.1, hu.2], by linarith [ht.1, ht.2, hu.1, hu.2]⟩

/-- The impulse of a bounded measurable row on a step of length at most `h` is at most the `L¹` norm of the row. -/
lemma ig_imp_norm {D : ℝ → Pos} (hDm : Measurable D) {a b h t : ℝ} (hh : 0 < h) (hab : |b - a| ≤ h)
    (ht : t ∈ uIcc a b) (hint : IntegrableOn (fun u => ‖D u‖) (uIoc a b)) :
    ‖impulseVec h a t D‖ ≤ ∫ u in uIoc a b, ‖D u‖ := by
  have hsubI : uIoc a t ⊆ uIcc a b := fun u hu => (uIcc_subset_uIcc left_mem_uIcc ht) (uIoc_subset_uIcc hu)
  have hsubJ : uIoc a t ⊆ uIoc a b :=
    uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc ht)
  have hpt : ∀ u ∈ uIoc a t, ‖((t - u) / h) • D u‖ ≤ ‖D u‖ := by
    intro u hu
    have hdist := ig_dist ht (hsubI hu)
    have hw : |(t - u) / h| ≤ 1 := by
      rw [abs_div, abs_of_pos hh, div_le_one hh]; linarith
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hw
  have hw_int : IntegrableOn (fun u => ‖((t - u) / h) • D u‖) (uIoc a t) := by
    refine Integrable.mono' (hint.mono_set hsubJ) ?_ ?_
    · exact (((measurable_const.sub measurable_id).div_const h).smul hDm).norm.aestronglyMeasurable
    · exact (ae_restrict_mem measurableSet_uIoc).mono fun u hu => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt u hu
  unfold impulseVec
  rw [Prod.norm_def]
  apply max_le
  · calc ‖∫ u in a..t, ((t - u) / h) • D u‖
        ≤ ∫ u in uIoc a t, ‖((t - u) / h) • D u‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ u in uIoc a t, ‖D u‖ := setIntegral_mono_on hw_int (hint.mono_set hsubJ) measurableSet_uIoc hpt
      _ ≤ ∫ u in uIoc a b, ‖D u‖ :=
          setIntegral_mono_set hint (ae_of_all _ fun u => norm_nonneg _) (ae_of_all _ fun x hx => hsubJ hx)
  · calc ‖∫ u in a..t, D u‖ ≤ ∫ u in uIoc a t, ‖D u‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ u in uIoc a b, ‖D u‖ :=
          setIntegral_mono_set hint (ae_of_all _ fun u => norm_nonneg _) (ae_of_all _ fun x hx => hsubJ hx)

/-- Additivity of the impulse vector, for two bounded measurable rows and `t ∈ uIcc a b`. -/
lemma ig_imp_add {Y Z : ℝ → Pos} (hYm : Measurable Y) (hZm : Measurable Z) {MY MZ : ℝ}
    (hY : ∀ u, ‖Y u‖ ≤ MY) (hZ : ∀ u, ‖Z u‖ ≤ MZ) {a b h t : ℝ} (hh : 0 < h) (hab : |b - a| ≤ h)
    (ht : t ∈ uIcc a b) :
    impulseVec h a t (fun u => Y u + Z u) = impulseVec h a t Y + impulseVec h a t Z := by
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc ht
  have hwb : ∀ (W : ℝ → Pos) (c : ℝ), (∀ u, ‖W u‖ ≤ c) → ∀ u ∈ uIcc a t,
      ‖((t - u) / h) • W u‖ ≤ c := by
    intro W c hW u hu
    have hdist := ig_dist ht (hsub hu)
    have hw : |(t - u) / h| ≤ 1 := by
      rw [abs_div, abs_of_pos hh, div_le_one hh]; linarith
    rw [norm_smul, Real.norm_eq_abs]
    calc |(t - u) / h| * ‖W u‖ ≤ 1 * c := mul_le_mul hw (hW u) (norm_nonneg _) (by norm_num)
      _ = c := one_mul c
  have hwY : IntervalIntegrable (fun u => ((t - u) / h) • Y u) volume a t :=
    ig_ii (((measurable_const.sub measurable_id).div_const h).smul hYm)
      (fun u hu => hwb Y MY hY u hu)
  have hwZ : IntervalIntegrable (fun u => ((t - u) / h) • Z u) volume a t :=
    ig_ii (((measurable_const.sub measurable_id).div_const h).smul hZm)
      (fun u hu => hwb Z MZ hZ u hu)
  have hY1 : IntervalIntegrable Y volume a t := ig_ii hYm (fun u _ => hY u)
  have hZ1 : IntervalIntegrable Z volume a t := ig_ii hZm (fun u _ => hZ u)
  unfold impulseVec
  simp only [smul_add]
  rw [Prod.mk_add_mk, intervalIntegral.integral_add hwY hwZ, intervalIntegral.integral_add hY1 hZ1]

/-- **Impulse bound for two row families** (`ig_gen`). -/
theorem ig_gen {N : ℕ} (Yd Yr : ℝ → Fin N → Pos)
    (hmd : ∀ i, Measurable (fun u => Yd u i)) (hmr : ∀ i, Measurable (fun u => Yr u i))
    {M : ℝ} (hM0 : 0 ≤ M) (hMd : ∀ u i, ‖Yd u i‖ ≤ M) (hMr : ∀ u i, ‖Yr u i‖ ≤ M)
    (a b h : ℝ) (hh : 0 < h) (hab : |b - a| ≤ h) (n : ℕ) {cd cr S2 S2r Q : ℝ}
    (hcd : 0 ≤ cd) (hcr : 0 ≤ cr) (hS2 : 0 ≤ S2) (hS2r : 0 ≤ S2r) (hQ0 : 0 ≤ Q)
    (hd : ∀ m, 1 ≤ m → m ≤ n → ∀ k < 2 ^ m, ∀ i,
      ‖id_int (fun u => Yd u i) a b m k‖ ≤ cd * ((1 / 2 : ℝ) ^ m * |b - a|))
    (hsd : ∀ m, 1 ≤ m → m ≤ n → ∀ k < 2 ^ m,
      ∑ i, ‖id_int (fun u => Yd u i) a b m k‖ ^ 2 ≤ S2 * ((1 / 2 : ℝ) ^ m * |b - a|))
    (hr : ∀ m, 1 ≤ m → m ≤ n → ∀ k < 2 ^ m, ∀ i,
      ‖id_int (fun u => Yr u i) a b m k‖ ≤ cr * ((1 / 2 : ℝ) ^ m * |b - a|))
    (hsr : ∀ m, 1 ≤ m → m ≤ n → ∀ k < 2 ^ m,
      ∑ i, ‖id_int (fun u => Yr u i) a b m k‖ ^ 2 ≤ S2r * ((1 / 2 : ℝ) ^ m * |b - a|))
    (R : Finset (Fin N)) (hR : ∀ i ∉ R, ∫ u in uIoc a b, ‖Yd u i - Yr u i‖ ≤ Q) :
    ∃ s : Fin N → ℝ, (∀ i, ∀ t ∈ uIcc a b, ‖impulseVec h a t (fun u => Yd u i)‖ ≤ s i) ∧
      (∀ i, s i ≤ cd * h + M * (1 / 2 : ℝ) ^ n * h) ∧
      (∑ i, s i ^ 2 ≤ 2 * (n : ℝ) ^ 2 * S2 * h + 2 * N * (M * (1 / 2 : ℝ) ^ n * h) ^ 2) ∧
      ∀ i ∉ R, s i ≤ cr * h + M * (1 / 2 : ℝ) ^ n * h + Q := by
  have hint : ∀ i x y, IntervalIntegrable (fun u => Yd u i) volume x y :=
    fun i x y => ig_ii (hmd i) (fun u _ => hMd u i)
  obtain ⟨s', hs'1, hs'2, hs'3⟩ := id_impulse Yd hmd hM0 hMd hint a b h hh hab n (fun _ => cd)
    (fun _ => hcd) hS2 (fun m h1 h2 k hk i => hd m h1 h2 k hk i) (fun m h1 h2 k hk => hsd m h1 h2 k hk)
  obtain ⟨sr, hsr1, hsr2, hsr3⟩ := id_impulse Yr hmr hM0 hMr
    (fun i x y => ig_ii (hmr i) (fun u _ => hMr u i)) a b h hh hab n (fun _ => cr)
    (fun _ => hcr) hS2r (fun m h1 h2 k hk i => hr m h1 h2 k hk i) (fun m h1 h2 k hk => hsr m h1 h2 k hk)
  obtain ⟨s, hs⟩ : ∃ s : Fin N → ℝ, ∀ i, s i =
      sSup ((fun t => ‖impulseVec h a t (fun u => Yd u i)‖) '' uIcc a b) := ⟨_, fun i => rfl⟩
  have hbdd : ∀ i, BddAbove ((fun t => ‖impulseVec h a t (fun u => Yd u i)‖) '' uIcc a b) := by
    intro i
    refine ⟨s' i, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hs'1 i t ht
  have hne : ∀ i, ((fun t => ‖impulseVec h a t (fun u => Yd u i)‖) '' uIcc a b).Nonempty :=
    fun i => (nonempty_uIcc).image _
  have hle : ∀ i, ∀ t ∈ uIcc a b, ‖impulseVec h a t (fun u => Yd u i)‖ ≤ s i := by
    intro i t ht
    rw [hs i]
    exact le_csSup (hbdd i) ⟨t, ht, rfl⟩
  have hs_le : ∀ i, s i ≤ s' i := by
    intro i
    rw [hs i]
    exact csSup_le (hne i) (by rintro _ ⟨t, ht, rfl⟩; exact hs'1 i t ht)
  have hs_nn : ∀ i, 0 ≤ s i := fun i => le_trans (norm_nonneg _) (hle i a left_mem_uIcc)
  have hw : 0 ≤ M * (1 / 2 : ℝ) ^ n := by positivity
  refine ⟨s, hle, ?_, ?_, ?_⟩
  · intro i
    have h1 := hs_le i
    have h2 := hs'2 i
    have h3 : cd * |b - a| ≤ cd * h := mul_le_mul_of_nonneg_left hab hcd
    have h4 : M * (1 / 2 : ℝ) ^ n * |b - a| ≤ M * (1 / 2 : ℝ) ^ n * h :=
      mul_le_mul_of_nonneg_left hab hw
    have e1 : (cd * h + M * (1 / 2 : ℝ) ^ n * h) = (cd * h + M * (1 / 2 : ℝ) ^ n * h) := rfl
    linarith
  · have hsq : ∑ i, s i ^ 2 ≤ ∑ i, s' i ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hs_nn i) (hs_le i) 2
    have e1 : 2 * (n : ℝ) ^ 2 * S2 * |b - a| ≤ 2 * (n : ℝ) ^ 2 * S2 * h :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    have e2 : (M * (1 / 2 : ℝ) ^ n * |b - a|) ^ 2 ≤ (M * (1 / 2 : ℝ) ^ n * h) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hab hw) 2
    have e3 : 2 * (N : ℝ) * (M * (1 / 2 : ℝ) ^ n * |b - a|) ^ 2 ≤
        2 * (N : ℝ) * (M * (1 / 2 : ℝ) ^ n * h) ^ 2 :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    linarith [hs'3]
  · intro i hi
    have hD : Measurable (fun u => Yd u i - Yr u i) := (hmd i).sub (hmr i)
    have hDint : IntervalIntegrable (fun u => Yd u i - Yr u i) volume a b :=
      ig_ii hD (fun u _ => le_trans (norm_sub_le _ _) (add_le_add (hMd u i) (hMr u i)))
    have hDn : IntegrableOn (fun u => ‖Yd u i - Yr u i‖) (uIoc a b) :=
      intervalIntegrable_iff.1 hDint.norm
    have hbound : ∀ t ∈ uIcc a b, ‖impulseVec h a t (fun u => Yd u i)‖ ≤
        sr i + ∫ u in uIoc a b, ‖Yd u i - Yr u i‖ := by
      intro t ht
      have hsplit : (fun u => Yd u i) = fun u => Yr u i + (Yd u i - Yr u i) := by
        funext u; abel
      rw [hsplit, ig_imp_add (hmr i) hD (fun u => hMr u i)
        (fun u => le_trans (norm_sub_le _ _) (add_le_add (hMd u i) (hMr u i))) hh hab ht]
      refine le_trans (norm_add_le _ _) (add_le_add ?_ (ig_imp_norm hD hh hab ht hDn))
      exact le_trans (hsr1 i t ht) le_rfl
    have hsi : s i ≤ sr i + Q := by
      rw [hs i]
      refine csSup_le (hne i) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact le_trans (hbound t ht) (add_le_add le_rfl (hR i hi))
    have hsr_bd : sr i ≤ cr * h + M * (1 / 2 : ℝ) ^ n * h := by
      have h3 : cr * |b - a| ≤ cr * h := mul_le_mul_of_nonneg_left hab hcr
      have h4 : M * (1 / 2 : ℝ) ^ n * |b - a| ≤ M * (1 / 2 : ℝ) ^ n * h :=
        mul_le_mul_of_nonneg_left hab hw
      linarith [hsr2 i]
    linarith

end ChaosF.Proofs

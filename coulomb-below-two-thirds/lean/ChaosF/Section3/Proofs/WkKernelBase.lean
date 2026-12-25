module

public import ChaosF.MathlibImports

/-! # Part F, Section 3: kernel integration, basic lemmas (LN12, item T-A; part 1 of 2)

Pure real analysis. With `C = {t | 0 < t - h t ∧ t + h t < T}`, `D t s = (h t - |s - t|)_+` and
`Φ t s = 1_C(t) (h t)^(-2) D t s`, the kernel `K s = ∫ t, Φ t s` satisfies `0 ≤ K ≤ 6`,
`K = 0` off `[0,T]` and `K ≥ 4/25` on `[2H, T-2H]`. Fubini then gives the bound.
-/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- Admissible centres: `Icc (t - h t) (t + h t) ⊆ Ioo 0 T`. -/
noncomputable def wkC (h : ℝ → ℝ) (T : ℝ) : Set ℝ := {t | 0 < t - h t ∧ t + h t < T}

/-- Tent `(h t - |s - t|)_+`. -/
noncomputable def wkD (h : ℝ → ℝ) (t s : ℝ) : ℝ := max 0 (h t - |s - t|)

/-- The kernel `Φ t s = 1_C(t) (h t)^(-2) (h t - |s - t|)_+`. -/
noncomputable def wkPhi (h : ℝ → ℝ) (T t s : ℝ) : ℝ :=
  (wkC h T).indicator (fun t => 1 / (h t) ^ 2) t * wkD h t s

/-- `K s = ∫ t, Φ t s`. -/
noncomputable def wkK (h : ℝ → ℝ) (T s : ℝ) : ℝ := ∫ t, wkPhi h T t s

/-- `u_a(x) = 1_{x > a} x^(-2)`. -/
noncomputable def wkU (a x : ℝ) : ℝ := (Ioi a).indicator (fun y => 1 / y ^ 2) x

lemma wk_cont {h : ℝ → ℝ} (hlip : ∀ s t, |h s - h t| ≤ |s - t|) : Continuous h := by
  refine LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_)
  simpa [Real.dist_eq] using hlip x y

lemma wk_meas_C {h : ℝ → ℝ} (hc : Continuous h) (T : ℝ) : MeasurableSet (wkC h T) := by
  unfold wkC
  have c1 : Continuous fun t => t - h t := by fun_prop
  have c2 : Continuous fun t => t + h t := by fun_prop
  exact ((isOpen_lt continuous_const c1).inter (isOpen_lt c2 continuous_const)).measurableSet

lemma wk_phi_meas {h : ℝ → ℝ} (hc : Continuous h) (T : ℝ) :
    Measurable (fun p : ℝ × ℝ => wkPhi h T p.1 p.2) := by
  have hm1 : Measurable (fun t => 1 / (h t) ^ 2) := measurable_const.div (hc.measurable.pow_const 2)
  have h1 : Measurable ((wkC h T).indicator (fun t => 1 / (h t) ^ 2)) :=
    Measurable.indicator hm1 (wk_meas_C hc T)
  have h2 : Measurable (fun p : ℝ × ℝ => max 0 (h p.1 - |p.2 - p.1|)) :=
    Continuous.measurable (by fun_prop)
  unfold wkPhi wkD
  exact (h1.comp measurable_fst).mul h2

lemma wk_min {h : ℝ → ℝ} (hc : Continuous h) (hpos : ∀ t, 0 < h t) {T : ℝ} (hT : 0 ≤ T) :
    ∃ m, 0 < m ∧ ∀ t ∈ Icc 0 T, m ≤ h t := by
  obtain ⟨x, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT⟩ hc.continuousOn
  exact ⟨h x, hpos x, fun t ht => isMinOn_iff.1 hmin t ht⟩

lemma wk_support {h : ℝ → ℝ} (hpos : ∀ t, 0 < h t) {T t s : ℝ} (hne : wkPhi h T t s ≠ 0) :
    (0 ≤ t ∧ t ≤ T) ∧ (0 ≤ s ∧ s ≤ T) := by
  unfold wkPhi at hne
  have hC : t ∈ wkC h T := by
    by_contra hc
    rw [Set.indicator_of_notMem hc, zero_mul] at hne
    exact hne rfl
  have hD0 : wkD h t s ≠ 0 := right_ne_zero_of_mul hne
  have hD : 0 < wkD h t s := lt_of_le_of_ne (le_max_left _ _) (Ne.symm hD0)
  have hpos' : 0 < h t - |s - t| := by
    unfold wkD at hD
    rcases lt_max_iff.1 hD with h0 | h0
    · exact absurd h0 (lt_irrefl 0)
    · exact h0
  obtain ⟨c1, c2⟩ := hC
  have hpt := hpos t
  obtain ⟨hab1, hab2⟩ := abs_sub_lt_iff.1 (by linarith : |s - t| < h t)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma wk_phi_nonneg {h : ℝ → ℝ} (hpos : ∀ t, 0 < h t) (T t s : ℝ) : 0 ≤ wkPhi h T t s := by
  unfold wkPhi
  refine mul_nonneg (Set.indicator_nonneg (fun t _ => ?_) t) (le_max_left _ _)
  have := hpos t
  positivity

lemma wk_phi_le {h : ℝ → ℝ} (hpos : ∀ t, 0 < h t) {H m T : ℝ} (hle : ∀ t, h t ≤ H)
    (hm0 : 0 < m) (hm : ∀ t ∈ Icc 0 T, m ≤ h t) (t s : ℝ) :
    wkPhi h T t s ≤ (H / m ^ 2) * (Icc 0 T).indicator (fun _ => (1:ℝ)) t := by
  unfold wkPhi
  by_cases hC : t ∈ wkC h T
  · obtain ⟨c1, c2⟩ := hC
    have hC' : t ∈ wkC h T := ⟨c1, c2⟩
    have ht : t ∈ Icc 0 T := ⟨by linarith [hpos t], by linarith [hpos t]⟩
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem hC']
    have hm' := hm t ht
    have hD : wkD h t s ≤ H := by
      unfold wkD
      exact max_le (le_trans (hpos 0).le (hle 0)) (by linarith [hle t, abs_nonneg (s - t)])
    have hDnn : 0 ≤ wkD h t s := le_max_left _ _
    have h1 : 1 / (h t) ^ 2 ≤ 1 / m ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hm0 2) (pow_le_pow_left₀ hm0.le hm' 2)
    have h2 : 1 / (h t) ^ 2 * wkD h t s ≤ 1 / m ^ 2 * H :=
      mul_le_mul h1 hD hDnn (by positivity)
    calc _ ≤ 1 / m ^ 2 * H := h2
      _ = H / m ^ 2 * 1 := by ring
  · rw [Set.indicator_of_notMem hC, zero_mul]
    exact mul_nonneg (div_nonneg (le_trans (hpos 0).le (hle 0)) (sq_nonneg m))
      (Set.indicator_nonneg (fun _ _ => zero_le_one) t)

lemma wk_phi_int_t {h : ℝ → ℝ} (hc : Continuous h) (hpos : ∀ t, 0 < h t) {H m T : ℝ}
    (hle : ∀ t, h t ≤ H) (hm0 : 0 < m) (hm : ∀ t ∈ Icc 0 T, m ≤ h t) (s : ℝ) :
    Integrable (fun t => wkPhi h T t s) := by
  have hbd : Integrable ((Icc 0 T).indicator (fun _ : ℝ => (1:ℝ))) :=
    ((continuous_const : Continuous fun _ : ℝ => (1:ℝ)).integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  refine Integrable.mono' (hbd.const_mul (H / m ^ 2)) ?_ ?_
  · exact ((wk_phi_meas hc T).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg (wk_phi_nonneg hpos T t s)]
    exact wk_phi_le hpos hle hm0 hm t s

lemma wk_prod_int {h : ℝ → ℝ} (hc : Continuous h) (hpos : ∀ t, 0 < h t) {H m T B : ℝ}
    (hle : ∀ t, h t ≤ H) (hm0 : 0 < m) (hm : ∀ t ∈ Icc 0 T, m ≤ h t)
    {f : ℝ → ℝ} (hfm : Measurable f) (hf0 : ∀ s, 0 ≤ f s) (hfB : ∀ s, f s ≤ B) :
    Integrable (fun p : ℝ × ℝ => wkPhi h T p.1 p.2 * f p.2) ((volume : Measure ℝ).prod volume) := by
  have hcomp : ((volume : Measure ℝ).prod volume) (Icc 0 T ×ˢ Icc 0 T) ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hH0 : 0 ≤ H := le_trans (hpos 0).le (hle 0)
  have hB0 : 0 ≤ B := (hf0 0).trans (hfB 0)
  have hbd : Integrable ((Icc 0 T ×ˢ Icc 0 T).indicator (fun _ : ℝ × ℝ => (1:ℝ))) :=
    ((integrableOn_const (C := (1:ℝ)) hcomp).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc))
  refine Integrable.mono' (hbd.const_mul (H / m ^ 2 * B)) ?_ ?_
  · exact ((wk_phi_meas hc T).mul (hfm.comp measurable_snd)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wk_phi_nonneg hpos T _ _) (hf0 _))]
    by_cases hne : wkPhi h T p.1 p.2 = 0
    · rw [hne, zero_mul]
      exact mul_nonneg (mul_nonneg (div_nonneg hH0 (sq_nonneg m)) hB0)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) p)
    · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := wk_support hpos hne
      have hp : p ∈ Icc 0 T ×ˢ Icc 0 T := ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      rw [Set.indicator_of_mem hp]
      have hΦ := wk_phi_le hpos hle hm0 hm p.1 p.2
      rw [Set.indicator_of_mem (⟨h1, h2⟩ : p.1 ∈ Icc 0 T)] at hΦ
      have := mul_le_mul hΦ (hfB p.2) (hf0 p.2) (mul_nonneg (div_nonneg hH0 (sq_nonneg m)) zero_le_one)
      linarith

lemma wk_ind_int {f : ℝ → ℝ} (hfm : Measurable f) (hf0 : ∀ s, 0 ≤ f s) {B : ℝ}
    (hfB : ∀ s, f s ≤ B) (a b : ℝ) : Integrable ((Icc a b).indicator f) := by
  have hB0 : 0 ≤ B := (hf0 0).trans (hfB 0)
  have hbd : Integrable ((Icc a b).indicator (fun _ : ℝ => (1:ℝ))) :=
    ((continuous_const : Continuous fun _ : ℝ => (1:ℝ)).integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  refine Integrable.mono' (hbd.const_mul B) (hfm.indicator measurableSet_Icc).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs]
  by_cases hs : s ∈ Icc a b
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, mul_one, abs_of_nonneg (hf0 s)]
    exact hfB s
  · rw [Set.indicator_of_notMem hs, abs_zero]
    exact mul_nonneg hB0 (Set.indicator_nonneg (fun _ _ => zero_le_one) s)

lemma wk_K_nonneg {h : ℝ → ℝ} (hpos : ∀ t, 0 < h t) (T s : ℝ) : 0 ≤ wkK h T s :=
  integral_nonneg fun t => wk_phi_nonneg hpos T t s

lemma wk_K_zero {h : ℝ → ℝ} (hpos : ∀ t, 0 < h t) (T s : ℝ) (hs : s ∉ Icc 0 T) :
    wkK h T s = 0 := by
  have : (fun t => wkPhi h T t s) = fun _ => 0 := by
    funext t
    by_contra hne
    exact hs ⟨(wk_support hpos hne).2.1, (wk_support hpos hne).2.2⟩
  unfold wkK
  rw [this]
  simp

lemma wk_K_aesm {h : ℝ → ℝ} (hc : Continuous h) (T : ℝ) :
    AEStronglyMeasurable (wkK h T) volume := by
  have hm : Measurable (fun p : ℝ × ℝ => wkPhi h T p.swap.1 p.swap.2) :=
    (wk_phi_meas hc T).comp measurable_swap
  exact hm.aestronglyMeasurable.integral_prod_right'

end ChaosF.Proofs

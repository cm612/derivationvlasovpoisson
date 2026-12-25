module

public import ChaosF.MathlibImports
public import ChaosF.Section3.Proofs.WkKernelBase

/-! # Part F, Section 3: kernel integration `wk_kernel` (LN12, item T-A; part 2 of 2)

Kernel bounds `0 ≤ K ≤ 6`, `K ≥ 4/25` on `[2H, T-2H]`, and the Fubini argument.
-/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

lemma wk_sub {h : ℝ → ℝ} (hpos : ∀ t, 0 < h t) {T t : ℝ} (hC : t ∈ wkC h T) :
    Icc (t - h t) (t + h t) ⊆ Ioo 0 T := by
  intro s hs
  obtain ⟨c1, c2⟩ := hC
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

lemma wk_conv {h : ℝ → ℝ} (hpos : ∀ t, 0 < h t) (t : ℝ) (f : ℝ → ℝ) :
    ∫ s in (t - h t)..(t + h t), (h t - |t - s|) * f s = ∫ s, wkD h t s * f s := by
  have hle : t - h t ≤ t + h t := by linarith [hpos t]
  rw [intervalIntegral.integral_of_le hle]
  have hz : ∀ x, x ∉ Ioc (t - h t) (t + h t) → wkD h t x * f x = 0 := by
    intro x hx
    have hx' : x ≤ t - h t ∨ t + h t < x := by
      by_contra hc
      push_neg at hc
      exact hx ⟨hc.1, hc.2⟩
    have hb : h t ≤ |x - t| := by
      rcases hx' with h1 | h1
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    have h2 : h t - |x - t| ≤ 0 := by linarith
    unfold wkD
    rw [max_eq_left h2, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => wkD h t x * f x) hz]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hxa : |x - t| ≤ h t := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp only [wkD]
  rw [abs_sub_comm t x, max_eq_right (by linarith)]

lemma wk_phi_mul_eq {h : ℝ → ℝ} (hpos : ∀ t, 0 < h t) {T t : ℝ} (hC : t ∈ wkC h T) (f : ℝ → ℝ) :
    ∫ s, wkPhi h T t s * f s = (1 / (h t) ^ 2) *
      ∫ s in (t - h t)..(t + h t), (h t - |t - s|) * f s := by
  rw [wk_conv hpos t f, ← integral_const_mul]
  congr 1
  funext s
  unfold wkPhi
  rw [Set.indicator_of_mem hC]
  ring

lemma wk_u_pair {a x : ℝ} (ha : 0 < a) (hx : a < |x|) : wkU a x + wkU a (-x) = 1 / x ^ 2 := by
  unfold wkU
  rcases lt_abs.1 hx with h1 | h1
  · rw [Set.indicator_of_mem (show x ∈ Ioi a from h1),
      Set.indicator_of_notMem (show -x ∉ Ioi a from fun hh => by linarith [mem_Ioi.1 hh])]
    ring
  · rw [Set.indicator_of_mem (show -x ∈ Ioi a from h1),
      Set.indicator_of_notMem (show x ∉ Ioi a from fun hh => by linarith [mem_Ioi.1 hh])]
    ring

/-- Upper bound `K ≤ 6`. -/
lemma wk_K_le {h : ℝ → ℝ} {T : ℝ} (hpos : ∀ t, 0 < h t) (hlip : ∀ s t, |h s - h t| ≤ |s - t|)
    (s : ℝ) : wkK h T s ≤ 6 := by
  have hs := hpos s
  have hs' : h s ≠ 0 := hs.ne'
  obtain ⟨a, ha⟩ : ∃ a, a = h s / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hu : Integrable (wkU a) := by
    have h1 : IntegrableOn (fun x : ℝ => 1 / x ^ 2) (Ioi a) := by
      refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha0).congr_fun
        (fun x hx => ?_) measurableSet_Ioi
      have hx0 : (0:ℝ) < x := ha0.trans hx
      try dsimp only
      rw [Real.rpow_neg hx0.le, Real.rpow_two, one_div]
    exact h1.integrable_indicator measurableSet_Ioi
  have hu0 : ∀ x, 0 ≤ wkU a x := fun x => Set.indicator_nonneg (fun y _ => by positivity) x
  have hUint : ∫ x, wkU a x = 1 / a := by
    unfold wkU
    rw [integral_indicator measurableSet_Ioi]
    have e : ∫ x in Ioi a, 1 / x ^ 2 = ∫ x in Ioi a, x ^ (-2:ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      have hx0 : (0:ℝ) < x := ha0.trans hx
      try dsimp only
      rw [Real.rpow_neg hx0.le, Real.rpow_two, one_div]
    rw [e, integral_Ioi_rpow_of_lt (by norm_num) ha0]
    norm_num [Real.rpow_neg_one, one_div]
  have hi1 : Integrable (fun t => (Icc (s - a) (s + a)).indicator (fun _ => 2 / h s) t) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hi2 : Integrable (fun t => h s * (wkU a (t - s) + wkU a (s - t))) :=
    (((hu.comp_sub_right s).add (hu.comp_sub_left s))).const_mul (h s)
  have hI1 : ∫ t, (Icc (s - a) (s + a)).indicator (fun _ => 2 / h s) t = 2 := by
    rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
      smul_eq_mul]
    rw [show s + a - (s - a) = h s by rw [ha]; ring]
    field_simp
  have hψI : ∫ t, ((Icc (s - a) (s + a)).indicator (fun _ => 2 / h s) t
      + h s * (wkU a (t - s) + wkU a (s - t))) = 6 := by
    rw [integral_add hi1 hi2, integral_const_mul,
      integral_add (hu.comp_sub_right s) (hu.comp_sub_left s),
      integral_sub_right_eq_self (μ := volume) (wkU a) s,
      integral_sub_left_eq_self (μ := volume) (wkU a) s, hUint, hI1]
    rw [ha]
    field_simp
    ring
  have hpt : ∀ t, wkPhi h T t s ≤ (Icc (s - a) (s + a)).indicator (fun _ => 2 / h s) t
      + h s * (wkU a (t - s) + wkU a (s - t)) := by
    intro t
    have hP2 : 0 ≤ h s * (wkU a (t - s) + wkU a (s - t)) :=
      mul_nonneg hs.le (add_nonneg (hu0 _) (hu0 _))
    have hP1 : 0 ≤ (Icc (s - a) (s + a)).indicator (fun _ => 2 / h s) t :=
      Set.indicator_nonneg (fun _ _ => div_nonneg zero_le_two hs.le) t
    by_cases hA : |t - s| ≤ a
    · have hind : (Icc (s - a) (s + a)).indicator (fun _ => 2 / h s) t = 2 / h s :=
        Set.indicator_of_mem (by obtain ⟨p1, p2⟩ := abs_le.1 hA; exact ⟨by linarith, by linarith⟩) _
      rw [hind]
      have hΦ : wkPhi h T t s ≤ 2 / h s := by
        unfold wkPhi
        by_cases hC : t ∈ wkC h T
        · rw [Set.indicator_of_mem hC]
          have hl := abs_le.1 ((hlip t s).trans hA)
          have hD : wkD h t s ≤ h t := by
            unfold wkD
            exact max_le (hpos t).le (by linarith [abs_nonneg (s - t)])
          have hht : h s / 2 ≤ h t := by linarith [hl.1]
          have hpt' := hpos t
          calc 1 / (h t) ^ 2 * wkD h t s ≤ 1 / (h t) ^ 2 * h t :=
                mul_le_mul_of_nonneg_left hD (by positivity)
            _ = 1 / h t := by field_simp
            _ ≤ 2 / h s := by rw [div_le_div_iff₀ hpt' hs]; linarith
        · rw [Set.indicator_of_notMem hC, zero_mul]
          exact div_nonneg zero_le_two hs.le
      linarith
    · have hB : a < |t - s| := lt_of_not_ge hA
      have hnotI : t ∉ Icc (s - a) (s + a) := fun hm =>
        hA (abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩)
      rw [Set.indicator_of_notMem hnotI, zero_add]
      have hpair : wkU a (t - s) + wkU a (s - t) = 1 / (t - s) ^ 2 := by
        rw [← neg_sub t s]
        exact wk_u_pair ha0 hB
      rw [hpair]
      unfold wkPhi
      by_cases hC : t ∈ wkC h T
      · rw [Set.indicator_of_mem hC]
        have hDle : wkD h t s ≤ h s := by
          unfold wkD
          have := abs_le.1 (hlip t s)
          have := abs_sub_comm s t
          exact max_le hs.le (by linarith)
        rcases le_or_gt (wkD h t s) 0 with hD0 | hD0
        · have h0 : wkD h t s = 0 := le_antisymm hD0 (le_max_left _ _)
          rw [h0, mul_zero]
          exact mul_nonneg hs.le (by positivity)
        · have hpos2 : |s - t| < h t := by
            unfold wkD at hD0
            rcases lt_max_iff.1 hD0 with h0 | h0
            · exact absurd h0 (lt_irrefl 0)
            · linarith
          have hsq : (t - s) ^ 2 ≤ (h t) ^ 2 := by
            rw [← sq_abs (t - s)]
            exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_sub_comm]; exact hpos2.le) 2
          have hts : 0 < (t - s) ^ 2 := by
            rw [← sq_abs]
            exact pow_pos (lt_trans ha0 hB) 2
          have h1 : 1 / (h t) ^ 2 ≤ 1 / (t - s) ^ 2 :=
            one_div_le_one_div_of_le hts hsq
          calc 1 / (h t) ^ 2 * wkD h t s ≤ 1 / (t - s) ^ 2 * h s :=
                mul_le_mul h1 hDle hD0.le (by positivity)
            _ = h s * (1 / (t - s) ^ 2) := mul_comm _ _
      · rw [Set.indicator_of_notMem hC, zero_mul]
        exact mul_nonneg hs.le (by positivity)
  calc wkK h T s = ∫ t, wkPhi h T t s := rfl
    _ ≤ ∫ t, ((Icc (s - a) (s + a)).indicator (fun _ => 2 / h s) t
        + h s * (wkU a (t - s) + wkU a (s - t))) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => wk_phi_nonneg hpos T t s)
            (hi1.add hi2) (Filter.Eventually.of_forall hpt)
    _ = 6 := hψI

/-- Lower bound `K ≥ 4/25` on `[2H, T-2H]`. -/
lemma wk_K_ge {h : ℝ → ℝ} {H m T : ℝ} (hc : Continuous h) (hpos : ∀ t, 0 < h t)
    (hlip : ∀ s t, |h s - h t| ≤ |s - t|) (hH : 0 < H) (hle : ∀ t, h t ≤ H)
    (hm0 : 0 < m) (hm : ∀ t ∈ Icc 0 T, m ≤ h t) {s : ℝ}
    (hs2 : 2 * H ≤ s) (hsT : s ≤ T - 2 * H) : 4 / 25 ≤ wkK h T s := by
  have hs := hpos s
  have hs' : h s ≠ 0 := hs.ne'
  have hsH := hle s
  obtain ⟨a, ha⟩ : ∃ a, a = h s / 4 := ⟨_, rfl⟩
  have hI := wk_phi_int_t hc hpos hle hm0 hm s
  have hpt : ∀ t ∈ Icc (s - a) (s + a), 8 / (25 * h s) ≤ wkPhi h T t s := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    have hab : |s - t| ≤ h s / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have hbt : |t - s| ≤ h s / 4 := by rw [abs_sub_comm]; exact hab
    obtain ⟨hL1, hL2⟩ := abs_le.1 ((hlip t s).trans hbt)
    have hC : t ∈ wkC h T := ⟨by linarith, by linarith⟩
    unfold wkPhi
    rw [Set.indicator_of_mem hC]
    have hD : wkD h t s = h t - |s - t| := max_eq_right (by linarith)
    have hD2 : h s / 2 ≤ wkD h t s := by rw [hD]; linarith
    have hpt' := hpos t
    have h1 : 1 / (5 / 4 * h s) ^ 2 ≤ 1 / (h t) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hpt' 2) (pow_le_pow_left₀ hpt'.le (by linarith) 2)
    have h3 : 8 / (25 * h s) = 1 / (5 / 4 * h s) ^ 2 * (h s / 2) := by
      field_simp
      ring
    calc 8 / (25 * h s) = 1 / (5 / 4 * h s) ^ 2 * (h s / 2) := h3
      _ ≤ 1 / (h t) ^ 2 * wkD h t s := mul_le_mul h1 hD2 (by positivity) (by positivity)
  have hcst : ∫ t in Icc (s - a) (s + a), (8 / (25 * h s) : ℝ) = 4 / 25 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    rw [show s + a - (s - a) = h s / 2 by rw [ha]; ring]
    field_simp
    ring
  calc 4 / 25 = ∫ t in Icc (s - a) (s + a), (8 / (25 * h s) : ℝ) := hcst.symm
    _ ≤ ∫ t in Icc (s - a) (s + a), wkPhi h T t s :=
        setIntegral_mono_on continuous_const.integrableOn_Icc hI.integrableOn measurableSet_Icc hpt
    _ ≤ ∫ t, wkPhi h T t s :=
        setIntegral_le_integral hI (Filter.Eventually.of_forall fun t => wk_phi_nonneg hpos T t s)

lemma wk_swap {h : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ}
    (hu : Integrable (fun p : ℝ × ℝ => wkPhi h T p.1 p.2 * u p.2) ((volume : Measure ℝ).prod volume)) :
    ∫ t, ∫ s, wkPhi h T t s * u s = ∫ s, wkK h T s * u s := by
  rw [integral_integral_swap (f := fun t s => wkPhi h T t s * u s) hu]
  congr 1
  funext s
  unfold wkK
  rw [integral_mul_const]

/-- Kernel integration bound (LN12). -/
theorem wk_kernel {T H θ B : ℝ} (h f g : ℝ → ℝ) (hH : 0 < H) (hlip : ∀ s t, |h s - h t| ≤ |s - t|)
    (hpos : ∀ t, 0 < h t) (hle : ∀ t, h t ≤ H) (hT : 0 ≤ T) (hθ : 0 ≤ θ)
    (hfm : Measurable f) (hgm : Measurable g) (hf0 : ∀ s, 0 ≤ f s) (hfB : ∀ s, f s ≤ B)
    (hg0 : ∀ s, 0 ≤ g s) (hgB : ∀ s, g s ≤ B)
    (htent : ∀ t, Set.Icc (t - h t) (t + h t) ⊆ Set.Ioo 0 T →
      ∫ s in (t - h t)..(t + h t), (h t - |t - s|) * f s ≤
        θ * ∫ s in (t - h t)..(t + h t), (h t - |t - s|) * g s) :
    ∫ s in (0:ℝ)..T, f s ≤ 5 * B * H + 38 * θ * ∫ s in (0:ℝ)..T, g s := by
  have hc := wk_cont hlip
  obtain ⟨m, hm0, hm⟩ := wk_min hc hpos hT
  have hB0 : 0 ≤ B := (hf0 0).trans (hfB 0)
  have hH0 : 0 ≤ H := hH.le
  have hA : ∀ t, ∫ s, wkPhi h T t s * f s ≤ θ * ∫ s, wkPhi h T t s * g s := by
    intro t
    by_cases hC : t ∈ wkC h T
    · rw [wk_phi_mul_eq hpos hC f, wk_phi_mul_eq hpos hC g]
      have := htent t (wk_sub hpos hC)
      have hw : (0:ℝ) ≤ 1 / (h t) ^ 2 := by positivity
      calc (1 / (h t) ^ 2) * ∫ s in (t - h t)..(t + h t), (h t - |t - s|) * f s
          ≤ (1 / (h t) ^ 2) * (θ * ∫ s in (t - h t)..(t + h t), (h t - |t - s|) * g s) :=
            mul_le_mul_of_nonneg_left this hw
        _ = θ * ((1 / (h t) ^ 2) * ∫ s in (t - h t)..(t + h t), (h t - |t - s|) * g s) := by ring
    · simp [wkPhi, Set.indicator_of_notMem hC]
  have hIf := wk_prod_int hc hpos hle hm0 hm hfm hf0 hfB
  have hIg := wk_prod_int hc hpos hle hm0 hm hgm hg0 hgB
  have key : ∫ s, wkK h T s * f s ≤ θ * ∫ s, wkK h T s * g s := by
    rw [← wk_swap hIf, ← wk_swap hIg]
    have := integral_mono hIf.integral_prod_left (hIg.integral_prod_left.const_mul θ) (fun t => hA t)
    rwa [integral_const_mul] at this
  have hKm := wk_K_aesm hc T
  have hbd1 : Integrable ((Icc 0 T).indicator (fun _ : ℝ => (1:ℝ))) :=
    ((continuous_const : Continuous fun _ : ℝ => (1:ℝ)).integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  have hKf : Integrable (fun s => wkK h T s * f s) := by
    refine Integrable.mono' (hbd1.const_mul (6 * B)) (hKm.mul hfm.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wk_K_nonneg hpos T s) (hf0 s))]
    by_cases hs : s ∈ Icc 0 T
    · rw [Set.indicator_of_mem hs, mul_one]
      exact mul_le_mul (wk_K_le hpos hlip s) (hfB s) (hf0 s) (by norm_num)
    · simp [Set.indicator_of_notMem hs, wk_K_zero hpos T s hs]
  have hLI : Integrable (fun s => (Icc 0 T).indicator f s) := wk_ind_int hfm hf0 hfB 0 T
  have hbA : Integrable ((Icc 0 (2 * H)).indicator (fun _ : ℝ => (1:ℝ))) :=
    ((continuous_const : Continuous fun _ : ℝ => (1:ℝ)).integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  have hbB : Integrable ((Icc (T - 2 * H) T).indicator (fun _ : ℝ => (1:ℝ))) :=
    ((continuous_const : Continuous fun _ : ℝ => (1:ℝ)).integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  have hpt : ∀ s, (Icc 0 T).indicator f s ≤ 25 / 4 * (wkK h T s * f s)
      + B * ((Icc (0:ℝ) (2 * H)).indicator (fun _ => (1:ℝ)) s
        + (Icc (T - 2 * H) T).indicator (fun _ => (1:ℝ)) s) := by
    intro s
    have hK0 := wk_K_nonneg hpos T s
    have hI1 : 0 ≤ (Icc (0:ℝ) (2 * H)).indicator (fun _ => (1:ℝ)) s :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) s
    have hI2 : 0 ≤ (Icc (T - 2 * H) T).indicator (fun _ => (1:ℝ)) s :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) s
    have hKf0 : 0 ≤ wkK h T s * f s := mul_nonneg hK0 (hf0 s)
    have hBS := mul_nonneg hB0 (add_nonneg hI1 hI2)
    by_cases hs : s ∈ Icc 0 T
    · rw [Set.indicator_of_mem hs]
      by_cases hm2 : s ∈ Icc (2 * H) (T - 2 * H)
      · have h4 : 4 / 25 * f s ≤ wkK h T s * f s :=
          mul_le_mul_of_nonneg_right (wk_K_ge hc hpos hlip hH hle hm0 hm hm2.1 hm2.2) (hf0 s)
        linarith
      · have hsum : 1 ≤ (Icc (0:ℝ) (2 * H)).indicator (fun _ => (1:ℝ)) s
            + (Icc (T - 2 * H) T).indicator (fun _ => (1:ℝ)) s := by
          have hor : s < 2 * H ∨ T - 2 * H < s := by
            by_contra hc'
            push_neg at hc'
            exact hm2 ⟨hc'.1, hc'.2⟩
          rcases hor with h1 | h1
          · have hm' : s ∈ Icc (0:ℝ) (2 * H) := ⟨hs.1, h1.le⟩
            rw [Set.indicator_of_mem hm']
            linarith
          · have hm' : s ∈ Icc (T - 2 * H) T := ⟨h1.le, hs.2⟩
            rw [Set.indicator_of_mem hm']
            linarith
        have h5 := mul_le_mul_of_nonneg_left hsum hB0
        linarith [hfB s]
    · rw [Set.indicator_of_notMem hs]
      linarith
  have hi1 : ∫ s, (Icc (0:ℝ) (2 * H)).indicator (fun _ => (1:ℝ)) s = 2 * H := by
    rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith)]
    simp
  have hi2 : ∫ s, (Icc (T - 2 * H) T).indicator (fun _ => (1:ℝ)) s = 2 * H := by
    rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith)]
    simp
  have hbAB : Integrable (fun s => (Icc (0:ℝ) (2 * H)).indicator (fun _ => (1:ℝ)) s
      + (Icc (T - 2 * H) T).indicator (fun _ => (1:ℝ)) s) := hbA.add hbB
  have hRHS : Integrable (fun s => 25 / 4 * (wkK h T s * f s)
      + B * ((Icc (0:ℝ) (2 * H)).indicator (fun _ => (1:ℝ)) s
        + (Icc (T - 2 * H) T).indicator (fun _ => (1:ℝ)) s)) :=
    (hKf.const_mul (25 / 4)).add (hbAB.const_mul B)
  have hmain := integral_mono hLI hRHS hpt
  rw [integral_indicator measurableSet_Icc, integral_add (hKf.const_mul (25 / 4)) (hbAB.const_mul B),
    integral_const_mul, integral_const_mul, integral_add hbA hbB, hi1, hi2] at hmain
  have hKg : ∫ s, wkK h T s * g s ≤ 6 * ∫ s in Icc 0 T, g s := by
    have hgI : Integrable (fun s => (Icc 0 T).indicator g s) := wk_ind_int hgm hg0 hgB 0 T
    have hpt2 : ∀ s, wkK h T s * g s ≤ 6 * (Icc 0 T).indicator g s := by
      intro s
      by_cases hs : s ∈ Icc 0 T
      · rw [Set.indicator_of_mem hs]
        exact mul_le_mul_of_nonneg_right (wk_K_le hpos hlip s) (hg0 s)
      · simp [Set.indicator_of_notMem hs, wk_K_zero hpos T s hs]
    have := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun s => mul_nonneg (wk_K_nonneg hpos T s) (hg0 s))
      (hgI.const_mul 6) (Filter.Eventually.of_forall hpt2)
    rw [integral_const_mul, integral_indicator measurableSet_Icc] at this
    exact this
  have hG : 0 ≤ ∫ s in Icc 0 T, g s := setIntegral_nonneg measurableSet_Icc (fun s _ => hg0 s)
  have hθK := mul_le_mul_of_nonneg_left hKg hθ
  have hf_eq : ∫ s in (0:ℝ)..T, f s = ∫ s in Icc 0 T, f s := by
    rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
  have hg_eq : ∫ s in (0:ℝ)..T, g s = ∫ s in Icc 0 T, g s := by
    rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
  rw [hf_eq, hg_eq]
  have e6 : θ * (6 * ∫ s in Icc 0 T, g s) = 6 * (θ * ∫ s in Icc 0 T, g s) := by ring
  have eB : B * (2 * H + 2 * H) = 4 * (B * H) := by ring
  have e5 : 5 * B * H = 5 * (B * H) := by ring
  have e38 : 38 * θ * ∫ s in Icc 0 T, g s = 38 * (θ * ∫ s in Icc 0 T, g s) := by ring
  have hθG : 0 ≤ θ * ∫ s in Icc 0 T, g s := mul_nonneg hθ hG
  have hBH : 0 ≤ B * H := mul_nonneg hB0 hH0
  rw [e5, e38]
  linarith [key, hθK, e6, eB, hmain, hθG, hBH]

end ChaosF.Proofs

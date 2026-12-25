module

public import ChaosF.Section3.Proofs.LnFa
public import ChaosF.Section3.Proofs.LnE2b

/-! # The line action from the integrated bound (plan LnF, item f4 and `la_line_action`)

`LineTotal` bounds the time integral of `K + Pd + Pr`; the three integrands of `LineAction` are bounded pointwise by
constant multiples of this sum (`LnFa`), and the integrals are compared (`lf_int_mono`). The sum is continuous on the
interval, hence integrable, which makes the comparison legitimate. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

lemma lf_T_contOn {ε : ℝ} (hε : 0 < ε) {S : Set ℝ} {X : ℝ → Pos} (hX : ContinuousOn X S)
    (hne : ∀ t ∈ S, X t ≠ 0) : ContinuousOn (fun t => la_T ε (X t)) S := by
  intro t ht
  have h1 : ContinuousAt (fun x : Pos => la_g ε ‖x‖ / ‖x‖) (X t) :=
    ((g_la_g_contAt hε (norm_nonneg _)).comp continuous_norm.continuousAt).div
      continuous_norm.continuousAt (norm_ne_zero_iff.2 (hne t ht))
  have h2 : ContinuousAt (fun x : Pos => (la_g ε ‖x‖ / ‖x‖) • x) (X t) := h1.smul continuousAt_id
  exact h2.comp_continuousWithinAt (hX t ht)

lemma lf_F_contOn {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {q ε : ℝ} (hε : 0 < ε) {S : Set ℝ}
    {X : ℝ → Pos} (hX : ContinuousOn X S) (hne : ∀ t ∈ S, X t ≠ 0) :
    ContinuousOn (fun t => la_F ζ q ε (X t)) S := by
  intro t ht
  have h1 : ContinuousAt (fun x : Pos => q * ‖coreForce ζ ε x‖) (X t) :=
    continuousAt_const.mul (g_coreForce_contAt hζ hε (hne t ht)).norm
  exact h1.comp_continuousWithinAt (hX t ht)

lemma lf_p_contOn {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {q ε : ℝ} (hε : 0 < ε) {S : Set ℝ}
    {X Y Z : ℝ → Pos} (hX : ContinuousOn X S) (hY : ContinuousOn Y S) (hZ : ContinuousOn Z S)
    (hXY : ∀ t ∈ S, X t - Y t ≠ 0) (hXZ : ∀ t ∈ S, X t - Z t ≠ 0) (hYZ : ∀ t ∈ S, Y t - Z t ≠ 0) :
    ContinuousOn (fun t => la_p ζ q ε (X t) (Y t) (Z t)) S := by
  unfold la_p
  have hF : ContinuousOn (fun t => la_F ζ q ε (X t - Y t)) S := lf_F_contOn hζ hε (hX.sub hY) hXY
  have hT1 : ContinuousOn (fun t => la_T ε (X t - Z t)) S := lf_T_contOn hε (hX.sub hZ) hXZ
  have hT2 : ContinuousOn (fun t => la_T ε (Y t - Z t)) S := lf_T_contOn hε (hY.sub hZ) hYZ
  have hI : ContinuousOn (fun t => inner ℝ (la_T ε (X t - Z t) - la_T ε (Y t - Z t)) (X t - Y t)) S :=
    (hT1.sub hT2).inner (hX.sub hY)
  have hN : ContinuousOn (fun t => ‖X t - Y t‖) S := (hX.sub hY).norm
  have hD : ContinuousOn (fun t => inner ℝ (la_T ε (X t - Z t) - la_T ε (Y t - Z t)) (X t - Y t) /
      ‖X t - Y t‖) S :=
    hI.div hN (fun t ht => norm_ne_zero_iff.2 (hXY t ht))
  exact hF.mul hD

lemma lf_fst_contOn {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {ζ : ℝ → ℝ} {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hs : IsSystem ζ ε A t₁ t₂ γ f) {i : Fin N} (hi : i ∈ A) :
    ContinuousOn (fun t => (γ t i).1) (Icc t₁ t₂) :=
  continuous_fst.comp_continuousOn (g_curve_contOn hs hi)

lemma lf_snd_contOn {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {ζ : ℝ → ℝ} {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hs : IsSystem ζ ε A t₁ t₂ γ f) {i : Fin N} (hi : i ∈ A) :
    ContinuousOn (fun t => (γ t i).2) (Icc t₁ t₂) :=
  continuous_snd.comp_continuousOn (g_curve_contOn hs hi)

lemma lf_chi_contOn {ε H V a t₁ t₂ : ℝ} {A : Finset (Fin N)} {ζ : ℝ → ℝ} {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hs : IsSystem ζ ε A t₁ t₂ γ f) (hH : H ≠ 0) (hV : V ≠ 0) (c : Phase)
    {i : Fin N} (hi : i ∈ A) :
    ContinuousOn (fun t => la_cw H V a c t (γ t i)) (Icc t₁ t₂) :=
  g_comp_contOn (fun p : ℝ × Phase => la_chi 1 H V a c p.1 p.2) (g_chi_cont 1 H V a c hH hV)
    (g_curve_contOn hs hi)

/-- The kinetic sum `K` is continuous on the interval. -/
lemma lf_K_contOn {ζ : ℝ → ℝ} {ε H V a t₁ t₂ : ℝ} {A : Finset (Fin N)} {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hs : IsSystem ζ ε A t₁ t₂ γ f) (hε : 0 < ε) (hH : H ≠ 0) (hV : V ≠ 0) (c : Phase) :
    ContinuousOn (fun t => la_KS H V a c t ε (γ t) A) (Icc t₁ t₂) := by
  unfold la_KS
  refine continuousOn_finsetSum A fun i hi => continuousOn_finsetSum A fun j hj => ?_
  by_cases hij : i ≠ j
  · simp only [if_pos hij]
    have hw : ContinuousOn (fun t => ‖(γ t i).2 - (γ t j).2‖) (Icc t₁ t₂) :=
      ((lf_snd_contOn hs hi).sub (lf_snd_contOn hs hj)).norm
    have hd : ContinuousOn (fun t => ε + ‖(γ t i).1 - (γ t j).1‖) (Icc t₁ t₂) :=
      continuousOn_const.add ((lf_fst_contOn hs hi).sub (lf_fst_contOn hs hj)).norm
    exact ((lf_chi_contOn hs hH hV c hi).mul (lf_chi_contOn hs hH hV c hj)).mul
      (hw.pow 2 |>.div hd fun t _ => by positivity)
  · simp only [if_neg hij]
    exact continuousOn_const

/-- The pair sum `Pd` is continuous on the interval. -/
lemma lf_Pd_contOn {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {q ε H V a t₁ t₂ : ℝ} {A : Finset (Fin N)}
    {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (hs : IsSystem ζ ε A t₁ t₂ γ f) (hε : 0 < ε) (hH : H ≠ 0)
    (hV : V ≠ 0) (c : Phase) :
    ContinuousOn (fun t => la_PdS ζ q ε H V a c t (γ t) A) (Icc t₁ t₂) := by
  unfold la_PdS
  refine continuousOn_finsetSum A fun i hi => continuousOn_finsetSum A fun j hj => ?_
  by_cases hij : i ≠ j
  · simp only [if_pos hij]
    have hX : ContinuousOn (fun t => (γ t i).1 - (γ t j).1) (Icc t₁ t₂) :=
      (lf_fst_contOn hs hi).sub (lf_fst_contOn hs hj)
    have hne : ∀ t ∈ Icc t₁ t₂, (γ t i).1 - (γ t j).1 ≠ 0 :=
      fun t ht => sub_ne_zero.2 (hs.distinct t ht i hi j hj hij)
    exact ((lf_chi_contOn hs hH hV c hi).mul (lf_chi_contOn hs hH hV c hj)).mul
      (lf_F_contOn hζ hε hX hne)
  · simp only [if_neg hij]
    exact continuousOn_const

/-- The triple sum `Pr` is continuous on the interval. -/
lemma lf_Pr_contOn {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {q ε H V a t₁ t₂ : ℝ} {A : Finset (Fin N)}
    {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (hs : IsSystem ζ ε A t₁ t₂ γ f) (hε : 0 < ε) (hH : H ≠ 0)
    (hV : V ≠ 0) (c : Phase) :
    ContinuousOn (fun t => la_PrS ζ q ε H V a c t (γ t) A) (Icc t₁ t₂) := by
  unfold la_PrS
  refine continuousOn_finsetSum A fun i hi => continuousOn_finsetSum A fun l hl =>
    continuousOn_finsetSum A fun j hj => ?_
  by_cases hc : i ≠ j ∧ i ≠ l ∧ j ≠ l
  · simp only [if_pos hc]
    have hne : ∀ x y : Fin N, x ∈ A → y ∈ A → x ≠ y → ∀ t ∈ Icc t₁ t₂, (γ t x).1 - (γ t y).1 ≠ 0 :=
      fun x y hx hy hxy t ht => sub_ne_zero.2 (hs.distinct t ht x hx y hy hxy)
    have hp := lf_p_contOn (q := q) hζ hε (lf_fst_contOn hs hi) (lf_fst_contOn hs hl) (lf_fst_contOn hs hj)
      (hne i l hi hl hc.2.1) (hne i j hi hj hc.1) (hne l j hl hj (Ne.symm hc.2.2))
    exact ((lf_chi_contOn hs hH hV c hj).mul (lf_chi_contOn hs hH hV c hi)).mul hp
  · simp only [if_neg hc]
    exact continuousOn_const

/-- Integration comparison: a pointwise bound by a multiple of an integrable function whose integral is bounded. -/
lemma lf_int_mono {X Sf : ℝ → ℝ} {t₁ t₂ c M : ℝ} (h12 : t₁ ≤ t₂) (hc : 0 ≤ c) (hM : 0 ≤ c * M)
    (hSi : IntervalIntegrable Sf volume t₁ t₂) (hX : ∀ t ∈ Icc t₁ t₂, X t ≤ c * Sf t)
    (hSM : ∫ t in t₁..t₂, Sf t ≤ M) : ∫ t in t₁..t₂, X t ≤ c * M := by
  have hYi : IntervalIntegrable (fun t => c * Sf t) volume t₁ t₂ := hSi.const_mul c
  have hY : ∫ t in t₁..t₂, c * Sf t ≤ c * M := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hSM hc
  by_cases hX' : IntervalIntegrable X volume t₁ t₂
  · exact (intervalIntegral.integral_mono_on h12 hX' hYi hX).trans hY
  · rw [intervalIntegral.integral_undef hX']
    exact hM

lemma lf_L_one (N : ℕ) (hN : 2 ≤ N) : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  linarith

/-- `1 + n₀ ≤ (6m+7) logScale N` for the exponent `n₀ = (2m+2)(⌊log₂ N⌋+1)`. -/
lemma lf_n0_le (N m : ℕ) (hN : 2 ≤ N) :
    (1 : ℝ) + (((2 * m + 2) * (Nat.log 2 N + 1) : ℕ) : ℝ) ≤ (6 * (m : ℝ) + 7) * Real.log (2 * (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (4 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hL1 : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) := lf_L_one N hN
  have hk : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) := by
    have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast h1
    have h3 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h2
    have h4 : Real.log 2 ≥ 1 / 2 := by
      have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hh
      have : Real.log 2 ≥ Real.log 2 := le_rfl
      nlinarith [Real.log_two_gt_d9]
    have h5 : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log hN0 (by linarith)
    have h6 : (0 : ℝ) ≤ Nat.log 2 N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 h6]
  push_cast
  have h7 : ((2 : ℝ) * m + 2) * ((Nat.log 2 N : ℝ) + 1) ≤ ((2 : ℝ) * m + 2) * (2 * Real.log (2 * (N : ℝ)) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  nlinarith [mul_nonneg hm0 (sub_nonneg.2 hL1)]

/-- The main estimate: the line action from the integrated bound. -/
theorem la_line_action {ζ : ℝ → ℝ} {ν C₀ : ℝ} {m : ℕ} (hζ : Cutoff ζ) (h : LineTotal ζ ν C₀ m) :
    LineAction ζ ν C₀ m := by
  obtain ⟨CT, hCT, mT, N₀, hT⟩ := h
  have hζc : ContinuousOn ζ (Ici 0) := hζ.smooth.continuousOn
  have hKc : 0 < (Real.exp (-20))⁻¹ ^ 2 := by positivity
  set Cc : ℝ := (4 + 32 + 1776 * (6 * (m : ℝ) + 7)) * (Real.exp (-20))⁻¹ ^ 2 * CT with hCc_def
  have hCc : 0 < Cc := by positivity
  have h4C : 4 * (Real.exp (-20))⁻¹ ^ 2 * CT ≤ Cc := by
    have e : Cc = 4 * (Real.exp (-20))⁻¹ ^ 2 * CT + (32 + 1776 * (6 * (m : ℝ) + 7)) * (Real.exp (-20))⁻¹ ^ 2 * CT := by
      rw [hCc_def]; ring
    have : 0 ≤ (32 + 1776 * (6 * (m : ℝ) + 7)) * (Real.exp (-20))⁻¹ ^ 2 * CT := by positivity
    linarith
  have h32C : 32 * (Real.exp (-20))⁻¹ ^ 2 * CT ≤ Cc := by
    have e : Cc = 32 * (Real.exp (-20))⁻¹ ^ 2 * CT + (4 + 1776 * (6 * (m : ℝ) + 7)) * (Real.exp (-20))⁻¹ ^ 2 * CT := by
      rw [hCc_def]; ring
    have : 0 ≤ (4 + 1776 * (6 * (m : ℝ) + 7)) * (Real.exp (-20))⁻¹ ^ 2 * CT := by positivity
    linarith
  have h1776C : 1776 * (6 * (m : ℝ) + 7) * (Real.exp (-20))⁻¹ ^ 2 * CT ≤ Cc := by
    have e : Cc = 1776 * (6 * (m : ℝ) + 7) * (Real.exp (-20))⁻¹ ^ 2 * CT + (4 + 32) * (Real.exp (-20))⁻¹ ^ 2 * CT := by
      rw [hCc_def]; ring
    have : 0 ≤ (4 + 32) * (Real.exp (-20))⁻¹ ^ 2 * CT := by positivity
    linarith
  refine ⟨1, Cc, one_pos, hCc, mT + 1, N₀, ?_⟩
  intro N hN0 hN2 ε H V a t₁ t₂ n hb hH hat h12 h3 hn A γ f hs hpos hf c hcount
  dsimp only
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hbpos : ∀ x ∈ ({ε, H, V, n} : Set ℝ), 0 < x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hb x hx).1
  have hε : 0 < ε := hbpos ε (by simp)
  have hH0 : 0 < H := hbpos H (by simp)
  have hV0 : 0 < V := hbpos V (by simp)
  have hq : 0 < charge N := by
    show (0 : ℝ) < (N : ℝ)⁻¹
    positivity
  have hq0 : 0 ≤ charge N := hq.le
  have hL : logScale N = Real.log (2 * (N : ℝ)) := rfl
  have hL1 : 1 ≤ logScale N := by
    rw [hL]; exact lf_L_one N hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hLp : logScale N ^ mT ≤ logScale N ^ (mT + 1) := pow_le_pow_right₀ hL1 (Nat.le_succ mT)
  have hT' := hT N hN0 hN2 ε H V a t₁ t₂ n hb hH hat h12 h3 hn A γ f hs hpos hf c hcount
  have hHne : H ≠ 0 := hH0.ne'
  have hVne : V ≠ 0 := hV0.ne'
  have hSc : ContinuousOn (fun t => la_KS H V a c t ε (γ t) A + la_PdS ζ (charge N) ε H V a c t (γ t) A
      + la_PrS ζ (charge N) ε H V a c t (γ t) A) (Icc t₁ t₂) :=
    ((lf_K_contOn hs hε hHne hVne c).add (lf_Pd_contOn hζc hs hε hHne hVne c)).add
      (lf_Pr_contOn hζc hs hε hHne hVne c)
  have hSi : IntervalIntegrable (fun t => la_KS H V a c t ε (γ t) A + la_PdS ζ (charge N) ε H V a c t (γ t) A
      + la_PrS ζ (charge N) ε H V a c t (γ t) A) volume t₁ t₂ := hSc.intervalIntegrable_of_Icc h12.le
  set Sf : ℝ → ℝ := fun t => la_KS H V a c t ε (γ t) A + la_PdS ζ (charge N) ε H V a c t (γ t) A
      + la_PrS ζ (charge N) ε H V a c t (γ t) A with hSf
  set bb := budget 1 ζ ε A H a V c γ f t₁ t₂ with hbb
  have hSM : ∫ t in t₁..t₂, Sf t ≤ CT * logScale N ^ mT * V * bb ^ 2 := hT'
  have hbb0 : 0 ≤ bb ^ 2 := sq_nonneg _
  have hMnn : 0 ≤ CT * logScale N ^ mT * V * bb ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hCT.le (pow_nonneg hL0 mT)) hV0.le) hbb0
  have hsq : √(charge N / ε) ^ 2 = charge N / ε := Real.sq_sqrt (div_nonneg hq0 hε.le)
  have hs0 : 0 ≤ √(charge N / ε) := Real.sqrt_nonneg _
  have hκ : (0 : ℝ) < Real.exp (-20) := Real.exp_pos _
  have hχ : ∀ t ∈ Icc t₁ t₂, ∀ i ∈ near A H a t (10 * V) c (γ t),
      Real.exp (-20) ≤ la_cw H V a c t (γ t i) :=
    fun t _ i hi => lf_cw_ge hV0 c (γ t i) (Finset.mem_filter.1 hi).2
  have hIA : ∀ t : ℝ, near A H a t (10 * V) c (γ t) ⊆ A := fun t => Finset.filter_subset _ _
  have hK0 : ∀ t, 0 ≤ la_KS H V a c t ε (γ t) A := fun t =>
    la_KS_nonneg (H := H) (V := V) (a := a) (t := t) (ε := ε) hε c (γ t) A
  have hPd0 : ∀ t, 0 ≤ la_PdS ζ (charge N) ε H V a c t (γ t) A := fun t =>
    la_PdS_nonneg (ζ := ζ) (q := charge N) (ε := ε) (H := H) (V := V) (a := a) (t := t) hq0 c (γ t) A
  have hPr0 : ∀ t, 0 ≤ la_PrS ζ (charge N) ε H V a c t (γ t) A := fun t =>
    la_PrS_nonneg (ζ := ζ) (q := charge N) (ε := ε) (H := H) (V := V) (a := a) (t := t) hq0 hε c (γ t) A
  -- claim 1
  have hpt1 : ∀ t ∈ Icc t₁ t₂, (∑ i ∈ near A H a t (10 * V) c (γ t),
      ∑ j ∈ (near A H a t (10 * V) c (γ t)).filter (fun j => i < j),
        pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖)
      ≤ (Real.exp (-20))⁻¹ ^ 2 * (√(charge N / ε) * 4) * Sf t := by
    intro t ht
    have h := lf_claim1 hζ hq0 hε c (hIA t) (γ t) hκ (hχ t ht)
    have hK := hK0 t
    have hPd := hPd0 t
    have hPr := hPr0 t
    have h5 : √(charge N / ε) * (4 * la_PdS ζ (charge N) ε H V a c t (γ t) A + la_KS H V a c t ε (γ t) A)
        ≤ √(charge N / ε) * 4 * Sf t := by
      have h6 : 4 * la_PdS ζ (charge N) ε H V a c t (γ t) A + la_KS H V a c t ε (γ t) A ≤ 4 * Sf t := by
        simp only [hSf]; linarith
      have := mul_le_mul_of_nonneg_left h6 hs0
      linarith
    calc _ ≤ (Real.exp (-20))⁻¹ ^ 2 * (√(charge N / ε) * (4 * la_PdS ζ (charge N) ε H V a c t (γ t) A
            + la_KS H V a c t ε (γ t) A)) := h
      _ ≤ (Real.exp (-20))⁻¹ ^ 2 * (√(charge N / ε) * 4 * Sf t) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (Real.exp (-20))⁻¹ ^ 2 * (√(charge N / ε) * 4) * Sf t := by ring
  have hc1 : 0 ≤ (Real.exp (-20))⁻¹ ^ 2 * (√(charge N / ε) * 4) := by positivity
  have hI1 := lf_int_mono h12.le hc1 (mul_nonneg hc1 hMnn) hSi hpt1 hSM
  have key1 : (Real.exp (-20))⁻¹ ^ 2 * (√(charge N / ε) * 4) * (CT * logScale N ^ mT * V * bb ^ 2)
      ≤ Cc * logScale N ^ (mT + 1) * √(charge N / ε) * V * bb ^ 2 := by
    have hLp' : logScale N ^ mT * V * bb ^ 2 ≤ logScale N ^ (mT + 1) * V * bb ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLp hV0.le) hbb0
    calc (Real.exp (-20))⁻¹ ^ 2 * (√(charge N / ε) * 4) * (CT * logScale N ^ mT * V * bb ^ 2)
        = (4 * (Real.exp (-20))⁻¹ ^ 2 * CT) * (√(charge N / ε) * (logScale N ^ mT * V * bb ^ 2)) := by ring
      _ ≤ Cc * (√(charge N / ε) * (logScale N ^ (mT + 1) * V * bb ^ 2)) :=
          mul_le_mul h4C (mul_le_mul_of_nonneg_left hLp' hs0)
            (mul_nonneg hs0 (mul_nonneg (mul_nonneg (pow_nonneg hL0 mT) hV0.le) hbb0)) hCc.le
      _ = Cc * logScale N ^ (mT + 1) * √(charge N / ε) * V * bb ^ 2 := by ring
  -- claim 2
  have hpt2 : ∀ t ∈ Icc t₁ t₂, (∑ i ∈ near A H a t (10 * V) c (γ t),
      ∑ j ∈ (near A H a t (10 * V) c (γ t)).filter (fun j => i < j ∧ V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖),
        pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖)
      ≤ (Real.exp (-20))⁻¹ ^ 2 * (32 * (charge N / ε) / V) * Sf t := by
    intro t ht
    have h := lf_claim2 hζ hq0 hε hV0 c (hIA t) (γ t) hκ (hχ t ht)
    have hK := hK0 t
    have hPd := hPd0 t
    have hPr := hPr0 t
    have hc' : 0 ≤ 32 * (charge N / ε) / V := div_nonneg (mul_nonneg (by norm_num) (div_nonneg hq0 hε.le)) hV0.le
    have hKS : la_KS H V a c t ε (γ t) A ≤ Sf t := by
      simp only [hSf]; linarith
    have h2 : (Real.exp (-20))⁻¹ ^ 2 * (32 * (charge N / ε) / V * la_KS H V a c t ε (γ t) A)
        ≤ (Real.exp (-20))⁻¹ ^ 2 * (32 * (charge N / ε) / V) * Sf t := by
      calc (Real.exp (-20))⁻¹ ^ 2 * (32 * (charge N / ε) / V * la_KS H V a c t ε (γ t) A)
          ≤ (Real.exp (-20))⁻¹ ^ 2 * (32 * (charge N / ε) / V * Sf t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKS hc') (by positivity)
        _ = _ := by ring
    exact h.trans h2
  have hc2 : 0 ≤ (Real.exp (-20))⁻¹ ^ 2 * (32 * (charge N / ε) / V) :=
    mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num) (div_nonneg hq0 hε.le)) hV0.le)
  have hI2 := lf_int_mono h12.le hc2 (mul_nonneg hc2 hMnn) hSi hpt2 hSM
  have key2 : (Real.exp (-20))⁻¹ ^ 2 * (32 * (charge N / ε) / V) * (CT * logScale N ^ mT * V * bb ^ 2)
      ≤ Cc * logScale N ^ (mT + 1) * √(charge N / ε) ^ 2 * bb ^ 2 := by
    rw [hsq]
    have hqe : 0 ≤ charge N / ε := div_nonneg hq0 hε.le
    calc (Real.exp (-20))⁻¹ ^ 2 * (32 * (charge N / ε) / V) * (CT * logScale N ^ mT * V * bb ^ 2)
        = (32 * (Real.exp (-20))⁻¹ ^ 2 * CT) * ((charge N / ε) * (logScale N ^ mT * bb ^ 2)) := by
          field_simp
      _ ≤ Cc * ((charge N / ε) * (logScale N ^ (mT + 1) * bb ^ 2)) :=
          mul_le_mul h32C (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLp (sq_nonneg _)) hqe)
            (mul_nonneg hqe (mul_nonneg (pow_nonneg hL0 mT) hbb0)) hCc.le
      _ = Cc * logScale N ^ (mT + 1) * (charge N / ε) * bb ^ 2 := by ring
  -- claim 3
  have hpt3 : ∀ t ∈ Icc t₁ t₂, (∑ i ∈ near A H a t (10 * V) c (γ t),
      ∑ j ∈ (near A H a t (10 * V) c (γ t)).erase i,
        ∑ l ∈ (near A H a t (10 * V) c (γ t)).erase i,
          mu (‖(γ t i).1 - (γ t j).1‖ / ε) * pairF ζ ε (γ t) i l)
      ≤ (Real.exp (-20))⁻¹ ^ 2 * (1776 * (6 * (m : ℝ) + 7) * logScale N) * Sf t := by
    intro t ht
    have hinjt : ∀ i ∈ A, ∀ j ∈ A, (γ t i).1 = (γ t j).1 → i = j := fun i hi j hj e => by
      by_contra hne
      exact hs.distinct t ht i hi j hj hne e
    have hd : ∀ i ∈ near A H a t (10 * V) c (γ t), ∀ j ∈ near A H a t (10 * V) c (γ t),
        ‖(γ t i).1 - (γ t j).1‖ ≤ 2 ^ ((2 * m + 2) * (Nat.log 2 N + 1)) * ε := fun i hi j hj =>
      lf_dist hN2 (hb ε (by simp)).1 ((norm_fst_le _).trans (hpos i (hIA t hi) t ht))
        ((norm_fst_le _).trans (hpos j (hIA t hj) t ht))
    have h := lf_claim3 hζ hq hε c (hIA t) (γ t) hκ (hχ t ht) hinjt ((2 * m + 2) * (Nat.log 2 N + 1)) hd
    have hn := lf_n0_le N m hN2
    rw [← hL] at hn
    have hK := hK0 t
    have hPd := hPd0 t
    have hPr := hPr0 t
    have hPP : la_PdS ζ (charge N) ε H V a c t (γ t) A + la_PrS ζ (charge N) ε H V a c t (γ t) A ≤ Sf t := by
      simp only [hSf]; linarith
    have hm7 : (0 : ℝ) ≤ 6 * (m : ℝ) + 7 := by positivity
    have h2 : 1776 * (1 + (((2 * m + 2) * (Nat.log 2 N + 1) : ℕ) : ℝ)) *
        (la_PdS ζ (charge N) ε H V a c t (γ t) A + la_PrS ζ (charge N) ε H V a c t (γ t) A)
        ≤ 1776 * (6 * (m : ℝ) + 7) * logScale N * Sf t := by
      calc 1776 * (1 + (((2 * m + 2) * (Nat.log 2 N + 1) : ℕ) : ℝ)) *
            (la_PdS ζ (charge N) ε H V a c t (γ t) A + la_PrS ζ (charge N) ε H V a c t (γ t) A)
          ≤ 1776 * ((6 * (m : ℝ) + 7) * logScale N) *
            (la_PdS ζ (charge N) ε H V a c t (γ t) A + la_PrS ζ (charge N) ε H V a c t (γ t) A) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num))
              (add_nonneg (hPd0 t) (hPr0 t))
        _ ≤ 1776 * ((6 * (m : ℝ) + 7) * logScale N) * Sf t :=
            mul_le_mul_of_nonneg_left hPP (mul_nonneg (by norm_num) (mul_nonneg hm7 hL0))
        _ = 1776 * (6 * (m : ℝ) + 7) * logScale N * Sf t := by ring
    calc _ ≤ (Real.exp (-20))⁻¹ ^ 2 * (1776 * (1 + (((2 * m + 2) * (Nat.log 2 N + 1) : ℕ) : ℝ)) *
            (la_PdS ζ (charge N) ε H V a c t (γ t) A + la_PrS ζ (charge N) ε H V a c t (γ t) A)) := h
      _ ≤ (Real.exp (-20))⁻¹ ^ 2 * (1776 * (6 * (m : ℝ) + 7) * logScale N * Sf t) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (Real.exp (-20))⁻¹ ^ 2 * (1776 * (6 * (m : ℝ) + 7) * logScale N) * Sf t := by ring
  have hc3 : 0 ≤ (Real.exp (-20))⁻¹ ^ 2 * (1776 * (6 * (m : ℝ) + 7) * logScale N) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hL0)
  have hI3 := lf_int_mono h12.le hc3 (mul_nonneg hc3 hMnn) hSi hpt3 hSM
  have key3 : (Real.exp (-20))⁻¹ ^ 2 * (1776 * (6 * (m : ℝ) + 7) * logScale N) * (CT * logScale N ^ mT * V * bb ^ 2)
      ≤ Cc * logScale N ^ (mT + 1) * V * bb ^ 2 := by
    calc (Real.exp (-20))⁻¹ ^ 2 * (1776 * (6 * (m : ℝ) + 7) * logScale N) * (CT * logScale N ^ mT * V * bb ^ 2)
        = (1776 * (6 * (m : ℝ) + 7) * (Real.exp (-20))⁻¹ ^ 2 * CT) * (logScale N ^ (mT + 1) * V * bb ^ 2) := by
          rw [pow_succ]; ring
      _ ≤ Cc * (logScale N ^ (mT + 1) * V * bb ^ 2) :=
          mul_le_mul h1776C le_rfl (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) hV0.le) hbb0) hCc.le
      _ = Cc * logScale N ^ (mT + 1) * V * bb ^ 2 := by ring
  exact ⟨hI1.trans key1, hI2.trans key2, hI3.trans key3⟩

end ChaosF.Proofs

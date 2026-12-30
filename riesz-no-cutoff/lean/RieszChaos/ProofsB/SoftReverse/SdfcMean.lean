module

public import RieszChaos.ProofsB.SoftReverse.SdfcHsMain

/-! # C2: the mean `m(A_t)` (prefix `sdfc_`)

`sdfc_mean`: `|m(A_t) - ℓβ_t| ≤ ε(1 + t√ℓ)` eventually in `N`, uniformly on `[0,T]`. -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.Proofs

/-- `x² ≤ c t ℓ` gives `x ≤ √c √t √ℓ`. -/
lemma sdfc_sqrt_bound {x c t ℓ : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (ht : 0 ≤ t) (hℓ : 0 ≤ ℓ)
    (h : x ^ 2 ≤ c * t * ℓ) : x ≤ Real.sqrt c * Real.sqrt t * Real.sqrt ℓ := by
  have hy : (Real.sqrt c * Real.sqrt t * Real.sqrt ℓ) ^ 2 = c * t * ℓ := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hc, Real.sq_sqrt ht, Real.sq_sqrt hℓ]
  have hy0 : 0 ≤ Real.sqrt c * Real.sqrt t * Real.sqrt ℓ := by positivity
  exact (pow_le_pow_iff_left₀ hx hy0 two_ne_zero).mp (by rw [hy]; exact h)

/-- Pure-real core of C2. -/
lemma sdfc_core_mean {ε G K' w D Kb t ℓ m a J B : ℝ} (hε : 0 < ε) (hG : 0 ≤ G) (hK' : 0 ≤ K')
    (hw : 0 ≤ w) (hD : 0 ≤ D) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hℓ1 : 1 ≤ ℓ) (ha : 0 ≤ a)
    (hJ : 0 ≤ J) (hKb : 0 ≤ Kb)
    (haJ : a + J ≤ D * (Real.sqrt t * Real.sqrt ℓ))
    (hm : |m - J ^ 2 / 4| ≤ G * (K' * t ^ 3 + w * t ^ 2 * (a + J) + t ^ 4))
    (hQ : |J ^ 2 - B| ≤ 3 * Kb * Real.sqrt t)
    (hGwD : G * w * D ≤ ε / 8)
    (hP1 : 8 * (G * K') ≤ ε * Real.sqrt ℓ) (hP3 : 8 * G ≤ ε * Real.sqrt ℓ)
    (hr : 3 * Kb ≤ ε * Real.sqrt (Real.sqrt ℓ)) :
    |m - B / 4| ≤ ε * (1 + t * Real.sqrt ℓ) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt t := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = Real.sqrt ℓ := ⟨_, rfl⟩
  obtain ⟨r, hr'⟩ : ∃ r, r = Real.sqrt p := ⟨_, rfl⟩
  rw [← hs] at hQ
  rw [← hp]
  rw [← hp] at hP1 hP3
  rw [← hp] at hr
  rw [← hr'] at hr
  rw [← hs, ← hp] at haJ
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg t
  have hp0 : 0 ≤ p := hp ▸ Real.sqrt_nonneg ℓ
  have hr0 : 0 ≤ r := hr' ▸ Real.sqrt_nonneg p
  have hs2 : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt ht0
  have hp2 : p ^ 2 = ℓ := by rw [hp]; exact Real.sq_sqrt (by linarith)
  have hr2 : r ^ 2 = p := by rw [hr']; exact Real.sq_sqrt hp0
  have hs1 : s ≤ 1 := by
    have : s * s ≤ 1 * 1 := by
      have : s * s = t := by nlinarith
      linarith
    nlinarith
  have htp : 0 ≤ t * p := mul_nonneg ht0 hp0
  -- AM-GM: 2 s r ≤ 1 + t p
  have hamgm : 2 * (s * r) ≤ 1 + t * p := by
    have hx : (s * r) ^ 2 = t * p := by rw [mul_pow, hs2, hr2]
    have hq := sq_nonneg (s * r - 1)
    have e : (s * r - 1) ^ 2 = (s * r) ^ 2 - 2 * (s * r) + 1 := by ring
    linarith
  -- the mass term: `|m - B/4|` splits as `|m - J²/4| + |J²/4 - B/4|`
  have hsr : ε * (s * r) ≤ ε / 2 * (1 + t * p) := by
    calc ε * (s * r) = ε / 2 * (2 * (s * r)) := by ring
      _ ≤ ε / 2 * (1 + t * p) := mul_le_mul_of_nonneg_left hamgm (by linarith)
  have hmass : |J ^ 2 / 4 - B / 4| ≤ ε / 8 * (1 + t * p) := by
    have e : J ^ 2 / 4 - B / 4 = (J ^ 2 - B) / 4 := by ring
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 : 3 * Kb * s ≤ ε * (s * r) := by
      calc 3 * Kb * s ≤ ε * r * s := mul_le_mul_of_nonneg_right hr hs0
        _ = ε * (s * r) := by ring
    have h3 : |J ^ 2 - B| / 4 ≤ 3 * Kb * s / 4 := by
      have := hQ
      linarith
    have h4 : ε * (s * r) / 4 ≤ ε / 8 * (1 + t * p) := by
      calc ε * (s * r) / 4 ≤ ε / 2 * (1 + t * p) / 4 := by
            apply div_le_div_of_nonneg_right hsr (by norm_num)
        _ = ε / 8 * (1 + t * p) := by ring
    have h5 : 3 * Kb * s / 4 ≤ ε * (s * r) / 4 := by
      apply div_le_div_of_nonneg_right h2 (by norm_num)
    linarith
  -- the cubic and quartic terms, and the `w`-term
  have ht3 : t ^ 3 ≤ t := by
    have : t ^ 3 = t * (t * t) := by ring
    have h1 : t * t ≤ 1 := by nlinarith
    rw [this]
    nlinarith
  have ht4 : t ^ 4 ≤ t := by
    have : t ^ 4 = t * t ^ 3 := by ring
    rw [this]
    have h1 : t ^ 3 ≤ 1 := by
      have := pow_le_one₀ ht0 ht1 (n := 3)
      exact this
    nlinarith
  have hst : t ^ 2 * s ≤ t := by
    have : t ^ 2 * s = t * (t * s) := by ring
    rw [this]
    have h1 : t * s ≤ 1 := by nlinarith
    nlinarith
  have hG1 : G * K' * t ^ 3 ≤ ε / 8 * (t * p) := by
    have h1 : G * K' * t ^ 3 ≤ G * K' * t :=
      mul_le_mul_of_nonneg_left ht3 (mul_nonneg hG hK')
    have h2 : G * K' * t ≤ ε * p / 8 * t := mul_le_mul_of_nonneg_right (by linarith) ht0
    have h3 : ε * p / 8 * t = ε / 8 * (t * p) := by ring
    linarith
  have hG4 : G * t ^ 4 ≤ ε / 8 * (t * p) := by
    have h1 : G * t ^ 4 ≤ G * t := mul_le_mul_of_nonneg_left ht4 hG
    have h2 : G * t ≤ ε * p / 8 * t := mul_le_mul_of_nonneg_right (by linarith) ht0
    have h3 : ε * p / 8 * t = ε / 8 * (t * p) := by ring
    linarith
  have hG2 : G * w * t ^ 2 * (a + J) ≤ ε / 8 * (t * p) := by
    have h1 : G * w * t ^ 2 * (a + J) ≤ G * w * t ^ 2 * (D * (s * p)) :=
      mul_le_mul_of_nonneg_left haJ (mul_nonneg (mul_nonneg hG hw) (sq_nonneg t))
    have h2 : G * w * t ^ 2 * (D * (s * p)) = (G * w * D) * (t ^ 2 * s) * p := by ring
    have hGD : 0 ≤ G * w * D := mul_nonneg (mul_nonneg hG hw) hD
    have h3 : (G * w * D) * (t ^ 2 * s) ≤ ε / 8 * t :=
      le_trans (mul_le_mul_of_nonneg_left hst hGD) (mul_le_mul_of_nonneg_right hGwD ht0)
    have h4 : (G * w * D) * (t ^ 2 * s) * p ≤ ε / 8 * t * p :=
      mul_le_mul_of_nonneg_right h3 hp0
    have h5 : ε / 8 * t * p = ε / 8 * (t * p) := by ring
    linarith
  -- the limit estimate for `m`
  have hmain : |m - J ^ 2 / 4| ≤ 3 * (ε / 8 * (t * p)) := by
    have h2 : G * (K' * t ^ 3 + w * t ^ 2 * (a + J) + t ^ 4) =
        G * K' * t ^ 3 + G * w * t ^ 2 * (a + J) + G * t ^ 4 := by ring
    rw [h2] at hm
    linarith
  have htri : |m - B / 4| ≤ |m - J ^ 2 / 4| + |J ^ 2 / 4 - B / 4| := abs_sub_le _ _ _
  have hfin : 3 * (ε / 8 * (t * p)) + ε / 8 * (1 + t * p) ≤ ε * (1 + t * p) := by
    have e : ε * (1 + t * p) - (3 * (ε / 8 * (t * p)) + ε / 8 * (1 + t * p)) =
        ε / 8 * (7 + 4 * (t * p)) := by ring
    have : 0 ≤ ε / 8 * (7 + 4 * (t * p)) := by
      apply mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

/-- Per-point estimate for the mean: `m(A_t)` with the `L²` norms of `A_t` and `J_t`. -/
lemma sdfc_pt2 {C₁ T : ℝ} {μ : Measure Phase} {N₀ : ℕ} {d ℓ : ℕ → ℝ}
    {W : ℕ → ℝ → Phase → Phase → ℝ} {β : ℝ → ℝ} {Cβ C₂ K : ℝ}
    {O : ∀ N : ℕ, N₀ ≤ N → SdyOps C₁ (d N) T μ (W N)}
    (h : SdfcHyp C₁ T μ N₀ d ℓ W β Cβ C₂ K O) (M : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (N : ℕ) (hN : N₀ ≤ N) (K' w t : ℝ),
      LeadFamily (O N hN).Tt (fun s => (O N hN).U s 0) T M K' w → 0 ≤ t → t ≤ T →
      ∃ J a : ℝ, 0 ≤ J ∧ 0 ≤ a ∧ J ^ 2 = ∫ p, (sdfcF (W N) t p) ^ 2 ∂(μ.prod μ) ∧
        a ^ 2 = ∫ p, (sdfcAk (O N hN) t p.1 p.2) ^ 2 ∂(μ.prod μ) ∧
        |RieszChaos.m (famA (fun s => (O N hN).U s 0) t) - J ^ 2 / 4| ≤
          G * (K' * t ^ 3 + w * t ^ 2 * (a + J) + t ^ 4) := by
  haveI := h.prob
  obtain ⟨G, hG0, hG⟩ := limA_pointwise (H := Lp ℝ 2 μ) M
  refine ⟨G, hG0, ?_⟩
  intro N hN K' w t hLF ht0 htT
  obtain ⟨BN, hBN⟩ := h.W_bdd N hN
  obtain ⟨hJ, hJsq⟩ := sdfc_hsJ_sq (O N hN) (h.W_cont N hN) hBN ht0 htT
  obtain ⟨hA, hAsq⟩ := sdfc_hsA_sq (O N hN) ht0 htT
  obtain ⟨hA', h1, -⟩ := hG (O N hN).Tt (fun s => (O N hN).U s 0) T K' w t hLF ⟨ht0, htT⟩ hJ
  exact ⟨hsNorm (famJ (O N hN).Tt t) hJ, hsNorm (famA (fun s => (O N hN).U s 0) t) hA,
    hsNorm_nonneg _ _, hsNorm_nonneg _ _, hJsq, hAsq, h1⟩

/-- **C2.** `|m(A_t) - ℓβ_t| ≤ ε(1 + t√ℓ)` eventually in `N`, uniformly for `t ∈ [0,T]`. -/
theorem sdfc_mean {C₁ T : ℝ} {μ : Measure Phase} {N₀ : ℕ} {d ℓ : ℕ → ℝ}
    {W : ℕ → ℝ → Phase → Phase → ℝ} {β : ℝ → ℝ} {Cβ C₂ K : ℝ}
    {O : ∀ N : ℕ, N₀ ≤ N → SdyOps C₁ (d N) T μ (W N)}
    (h : SdfcHyp C₁ T μ N₀ d ℓ W β Cβ C₂ K O) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ hN : N₀ ≤ N, ∀ t ∈ softTimeInterval T,
      |RieszChaos.m (famA (fun s => (O N hN).U s 0) t) - ℓ N * β t| ≤
        ε * (1 + t * Real.sqrt (ℓ N)) := by
  haveI := h.prob
  obtain ⟨M, hM1, C₄, hC₄, hfam⟩ := h.fam
  obtain ⟨C₅, hC5⟩ := (sdfc_hs h).2
  obtain ⟨G, hG0, hpt⟩ := sdfc_pt2 h M
  have hT1 : T ≤ 1 := h.T_le
  have hTpos : 0 ≤ T := h.T_pos.le
  -- the mass identity on `[0,T]`
  have hmass : ∀ N (hN : N₀ ≤ N) (t : ℝ), 0 ≤ t → t ≤ T →
      |∫ p, (sdfcF (W N) t p) ^ 2 ∂(μ.prod μ) - 4 * ℓ N * β t| ≤ 3 * |K| * Real.sqrt t := by
    intro N hN t ht0 htT
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · subst h0
      have hF0 : ∀ p, sdfcF (W N) 0 p = 0 := fun p => by simp [sdfcF]
      have hβ0 : β 0 = 0 := by
        have h1 := h.β_le 0 ⟨le_rfl, hTpos⟩
        have h2 := h.β_nonneg 0 ⟨le_rfl, hTpos⟩
        simp only [mul_zero] at h1
        exact le_antisymm h1 h2
      simp [hF0, hβ0]
    · have hJm := h.J_mass N hN t t hpos le_rfl htT
      have e : ∫ p, sdfcF (W N) t p * sdfcF (W N) t p ∂(μ.prod μ) =
          ∫ p, (sdfcF (W N) t p) ^ 2 ∂(μ.prod μ) := by simp only [sq]
      rw [e] at hJm
      have ht1 : t ≤ 1 := htT.trans hT1
      have hlog := sdfc_tlog hpos ht1
      have hnn : 0 ≤ t * (1 + |Real.log t|) := by positivity
      calc _ ≤ K * t * (1 + |Real.log t|) := hJm
        _ ≤ |K| * (t * (1 + |Real.log t|)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_abs_self K) hnn
        _ ≤ |K| * (3 * Real.sqrt t) := mul_le_mul_of_nonneg_left hlog (abs_nonneg K)
        _ = 3 * |K| * Real.sqrt t := by ring
  -- constants
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Real.sqrt |C₅| + Real.sqrt (2 * |C₂|) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hc2 : 0 ≤ |C₂| := abs_nonneg C₂
  have hKabs : 0 ≤ |K| := abs_nonneg K
  intro ε hε
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ε / (8 * (G + 1) * (D + 1)) := ⟨_, rfl⟩
  have hXpos : 0 < X := by
    rw [hX]
    apply div_pos hε
    apply mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = min 1 (X / (C₄ + 1)) := ⟨_, rfl⟩
  have hy0 : 0 < y := by
    rw [hy]; exact lt_min one_pos (div_pos hXpos (by linarith))
  have hy1 : y ≤ 1 := by rw [hy]; exact min_le_left _ _
  have hyX : C₄ * y ≤ X := by
    have h1 : y ≤ X / (C₄ + 1) := by rw [hy]; exact min_le_right _ _
    have h2 : y * (C₄ + 1) ≤ X := (le_div_iff₀ (by linarith)).mp h1
    nlinarith
  have hδ0 : 0 < y ^ 4 := pow_pos hy0 4
  have hδ1 : y ^ 4 ≤ 1 := pow_le_one₀ hy0.le hy1
  obtain ⟨K', hK'0, N₁, hfamN⟩ := hfam (y ^ 4) hδ0 hδ1
  have hδr : (y ^ 4) ^ ((1 : ℝ) / 4) = y := sdfc_rpow4 hy0.le
  have hwX : ∀ N (hN : N₀ ≤ N), N₁ ≤ N → ∃ w : ℝ, 0 ≤ w ∧ w ≤ X ∧
      LeadFamily (O N hN).Tt (fun s => (O N hN).U s 0) T M K' w := by
    intro N hN hNN
    obtain ⟨w, hw0, hwle, hLF⟩ := hfamN N hN hNN
    rw [hδr] at hwle
    exact ⟨w, hw0, by linarith, hLF⟩
  have hGwD : ∀ w : ℝ, 0 ≤ w → w ≤ X → G * w * D ≤ ε / 8 := by
    intro w hw0 hwX
    have hXd : (G + 1) * (D + 1) * X = ε / 8 := by
      rw [hX]; field_simp
    have h1 : G * w * D ≤ (G + 1) * (D + 1) * X := by
      have hG' : 0 ≤ G := hG0
      have : G * w * D ≤ G * X * D := by
        apply mul_le_mul_of_nonneg_right _ hD0
        exact mul_le_mul_of_nonneg_left hwX hG'
      nlinarith
    linarith
  -- thresholds for `ℓ`
  set L₀ : ℝ := 1 + (8 * (G * K') / ε) ^ 2 + (8 * G / ε) ^ 2 + ((3 * |K| / ε) ^ 2) ^ 2 with hL₀
  have hℓev : ∀ᶠ N in atTop, L₀ ≤ ℓ N := h.ℓ_top.eventually_ge_atTop L₀
  have hNev : ∀ᶠ N in atTop, N₀ ≤ N ∧ N₁ ≤ N := (eventually_ge_atTop N₀).and (eventually_ge_atTop N₁)
  filter_upwards [hℓev, hNev, hC5] with N hℓN hNN hC5N
  intro hN t ht
  have hℓ1 : 1 ≤ ℓ N := by
    have := sq_nonneg (8 * (G * K') / ε)
    have := sq_nonneg (8 * G / ε)
    have := sq_nonneg ((3 * |K| / ε) ^ 2)
    rw [hL₀] at hℓN
    linarith
  have hℓ0 : 0 ≤ ℓ N := by linarith
  obtain ⟨w, hw0, hwX, hLF⟩ := hwX N hN hNN.2
  obtain ⟨J, a, hJ0, ha0, hJsq, haSq, hm⟩ := hpt N hN K' w t hLF ht.1 ht.2
  have ht1 : t ≤ 1 := ht.2.trans hT1
  have hJ2 : J ^ 2 ≤ |C₂| * t * (1 + ℓ N) := by
    rw [hJsq]
    have := h.J_sq N hN t ⟨ht.1, ht.2⟩
    have e : C₂ * t * (1 + ℓ N) ≤ |C₂| * t * (1 + ℓ N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) ht.1)
        (by linarith)
    linarith
  have hA2 : a ^ 2 ≤ |C₅| * t * ℓ N := by
    rw [haSq]
    have := hC5N hN t ⟨ht.1, ht.2⟩
    have e : C₅ * t * ℓ N ≤ |C₅| * t * ℓ N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₅) ht.1) hℓ0
    linarith
  have haD : a ≤ Real.sqrt |C₅| * Real.sqrt t * Real.sqrt (ℓ N) :=
    sdfc_sqrt_bound ha0 (abs_nonneg _) ht.1 hℓ0 hA2
  have hJ2' : J ^ 2 ≤ 2 * |C₂| * t * ℓ N := by
    have e : |C₂| * t * (1 + ℓ N) ≤ |C₂| * t * (2 * ℓ N) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc2 ht.1)
    nlinarith
  have hJD : J ≤ Real.sqrt (2 * |C₂|) * Real.sqrt t * Real.sqrt (ℓ N) :=
    sdfc_sqrt_bound hJ0 (by positivity) ht.1 hℓ0 hJ2'
  have haJ : a + J ≤ D * (Real.sqrt t * Real.sqrt (ℓ N)) := by
    have h1 := add_le_add haD hJD
    rw [hD]
    nlinarith
  have hQ : |J ^ 2 - 4 * ℓ N * β t| ≤ 3 * |K| * Real.sqrt t := by
    rw [hJsq]
    exact hmass N hN t ht.1 ht.2
  -- the thresholds give the four side conditions
  have hLℓ : (8 * (G * K') / ε) ^ 2 + (8 * G / ε) ^ 2 + ((3 * |K| / ε) ^ 2) ^ 2 ≤ ℓ N := by
    rw [hL₀] at hℓN
    linarith
  have hsq1 : |8 * (G * K') / ε| ≤ Real.sqrt (ℓ N) := by
    apply Real.abs_le_sqrt
    linarith [sq_nonneg (8 * G / ε), sq_nonneg ((3 * |K| / ε) ^ 2)]
  have hsq3 : |8 * G / ε| ≤ Real.sqrt (ℓ N) := by
    apply Real.abs_le_sqrt
    linarith [sq_nonneg (8 * (G * K') / ε), sq_nonneg ((3 * |K| / ε) ^ 2)]
  have hP1 : 8 * (G * K') ≤ ε * Real.sqrt (ℓ N) := by
    have := (div_le_iff₀ hε).mp (le_trans (le_abs_self _) hsq1)
    linarith
  have hP3 : 8 * G ≤ ε * Real.sqrt (ℓ N) := by
    have := (div_le_iff₀ hε).mp (le_trans (le_abs_self _) hsq3)
    linarith
  have hsq4 : |(3 * |K| / ε) ^ 2| ≤ Real.sqrt (ℓ N) := by
    apply Real.abs_le_sqrt
    linarith [sq_nonneg (8 * (G * K') / ε), sq_nonneg (8 * G / ε)]
  have hr : 3 * |K| ≤ ε * Real.sqrt (Real.sqrt (ℓ N)) := by
    have h1 : |3 * |K| / ε| ≤ Real.sqrt (Real.sqrt (ℓ N)) :=
      Real.abs_le_sqrt (le_trans (le_abs_self _) hsq4)
    have := (div_le_iff₀ hε).mp (le_trans (le_abs_self _) h1)
    linarith
  have hcore := sdfc_core_mean hε hG0 hK'0 hw0 hD0 ht.1 ht1 hℓ1 ha0 hJ0 hKabs haJ hm hQ
    (hGwD w hw0 hwX) hP1 hP3 hr
  have e4 : 4 * ℓ N * β t / 4 = ℓ N * β t := by ring
  rw [e4] at hcore
  exact hcore

end RieszChaos.ProofsB

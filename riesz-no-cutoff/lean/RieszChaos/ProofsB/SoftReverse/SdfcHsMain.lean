module

public import RieszChaos.ProofsB.SoftReverse.SdfcHs

/-! # C1 assembly: `sdfc_hs` (prefix `sdfc_`)

Kernel bridge for a single `SdyOps`, then the `ε`-argument over `N` (uses `limA_pointwise`). -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.Proofs

/-- The Hilbert-Schmidt norm of `famJ` as the kernel integral `∫ F_t²`. -/
lemma sdfc_hsJ_sq {C' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} (ops : SdyOps C' d T μ W)
    (hcont : ContinuousOn (fun q : ℝ × (Phase × Phase) => W q.1 q.2.1 q.2.2)
      (softTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase))))
    {B : ℝ} (hB : ∀ s ∈ softTimeInterval T, ∀ z z' : Phase, |W s z z'| ≤ B)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∃ hJ : IsHilbertSchmidt (famJ ops.Tt t),
      hsNorm (famJ ops.Tt t) hJ ^ 2 = ∫ p, (sdfcF W t p) ^ 2 ∂(μ.prod μ) := by
  obtain ⟨hrep, hmem, hHS⟩ := sdfc_famJ_rep ops hcont hB ht0 htT
  exact ⟨hHS, krn_hsNorm_sq_eq hmem hrep hHS⟩

/-- The kernel `A_t = -P_{0,t}` is in `L²(μ × μ)`. -/
lemma sdfc_A_mem {C' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} (ops : SdyOps C' d T μ W) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    MemLp (Function.uncurry (sdfcAk ops t)) 2 (μ.prod μ) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, ht0.trans htT⟩
  have ht : t ∈ softTimeInterval T := ⟨ht0, htT⟩
  have hkm : Measurable (Function.uncurry (sdfcAk ops t)) :=
    (ops.P_C1 0 h0 t ht).continuous.neg.measurable
  have hkb : ∀ z z' : Phase, ‖sdfcAk ops t z z'‖ ≤ C' / d := by
    intro z z'
    show ‖-ops.P 0 t z z'‖ ≤ C' / d
    rw [norm_neg, Real.norm_eq_abs]
    exact ops.P_sup 0 h0 t ht z z'
  exact hk_isHilbertSchmidtKernel hkm hkb

/-- The Hilbert-Schmidt norm of `famA` as the kernel integral `∫ A_t²`. -/
lemma sdfc_hsA_sq {C' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} (ops : SdyOps C' d T μ W) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∃ hA : IsHilbertSchmidt (famA (fun s => ops.U s 0) t),
      hsNorm (famA (fun s => ops.U s 0) t) hA ^ 2 = ∫ p, (sdfcAk ops t p.1 p.2) ^ 2 ∂(μ.prod μ) := by
  obtain ⟨hrep, hHS⟩ := sdfc_famA_rep ops ht0 htT
  exact ⟨hHS, krn_hsNorm_sq_eq (sdfc_A_mem ops ht0 htT) hrep hHS⟩

/-- **C1.** For every `ε > 0`, eventually in `N`, `|∫ A_t² - 4ℓβ_t| ≤ ε(1+tℓ)` on `[0,T]`; and
`∫ A_t² ≤ C₅ t ℓ` eventually, with `C₅` independent of `N` and `t`. -/
theorem sdfc_hs {C₁ T : ℝ} {μ : Measure Phase} {N₀ : ℕ} {d ℓ : ℕ → ℝ}
    {W : ℕ → ℝ → Phase → Phase → ℝ} {β : ℝ → ℝ} {Cβ C₂ K : ℝ}
    {O : ∀ N : ℕ, N₀ ≤ N → SdyOps C₁ (d N) T μ (W N)}
    (h : SdfcHyp C₁ T μ N₀ d ℓ W β Cβ C₂ K O) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ hN : N₀ ≤ N, ∀ t ∈ softTimeInterval T,
      |∫ p, (sdfcAk (O N hN) t p.1 p.2) ^ 2 ∂(μ.prod μ) - 4 * ℓ N * β t| ≤
        ε * (1 + t * ℓ N)) ∧
    (∃ C₅ : ℝ, ∀ᶠ N in atTop, ∀ hN : N₀ ≤ N, ∀ t ∈ softTimeInterval T,
      ∫ p, (sdfcAk (O N hN) t p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ C₅ * t * ℓ N) := by
  haveI := h.prob
  obtain ⟨M, hM1, C₄, hC₄, hfam⟩ := h.fam
  obtain ⟨G, hG0, hG⟩ := limA_pointwise (H := Lp ℝ 2 μ) M
  have hT1 : T ≤ 1 := h.T_le
  have hTpos : 0 ≤ T := h.T_pos.le
  -- the per-point estimate from `limA_pointwise` and the kernel bridge
  have hpt : ∀ N (hN : N₀ ≤ N) (K' w t : ℝ),
      LeadFamily (O N hN).Tt (fun s => (O N hN).U s 0) T M K' w → 0 < t → t ≤ T →
      ∃ J : ℝ, 0 ≤ J ∧ J ^ 2 = ∫ p, (sdfcF (W N) t p) ^ 2 ∂(μ.prod μ) ∧
        |∫ p, (sdfcAk (O N hN) t p.1 p.2) ^ 2 ∂(μ.prod μ) - J ^ 2| ≤
          G * (K' * t ^ 3 + w * t ^ 2 * J + t ^ 4) := by
    intro N hN K' w t hLF ht0 htT
    obtain ⟨BN, hBN⟩ := h.W_bdd N hN
    obtain ⟨hJ, hJsq⟩ := sdfc_hsJ_sq (O N hN) (h.W_cont N hN) hBN ht0.le htT
    obtain ⟨hA, hAsq⟩ := sdfc_hsA_sq (O N hN) ht0.le htT
    obtain ⟨hA', -, h2⟩ := hG (O N hN).Tt (fun s => (O N hN).U s 0) T K' w t hLF ⟨ht0.le, htT⟩ hJ
    refine ⟨hsNorm (famJ (O N hN).Tt t) hJ, hsNorm_nonneg _ _, hJsq, ?_⟩
    rw [← hAsq]
    exact h2
  -- the mass identity at `u = t`, with the constant `|K|`
  have hmass : ∀ N (hN : N₀ ≤ N) (t : ℝ), 0 < t → t ≤ T →
      |∫ p, (sdfcF (W N) t p) ^ 2 ∂(μ.prod μ) - 4 * ℓ N * β t| ≤ 3 * |K| * Real.sqrt t := by
    intro N hN t ht0 htT
    have hJm := h.J_mass N hN t t ht0 le_rfl htT
    have e : ∫ p, sdfcF (W N) t p * sdfcF (W N) t p ∂(μ.prod μ) =
        ∫ p, (sdfcF (W N) t p) ^ 2 ∂(μ.prod μ) := by simp only [sq]
    rw [e] at hJm
    have ht1 : t ≤ 1 := htT.trans hT1
    have hlog := sdfc_tlog ht0 ht1
    have hnn : 0 ≤ t * (1 + |Real.log t|) := by positivity
    calc _ ≤ K * t * (1 + |Real.log t|) := hJm
      _ ≤ |K| * (t * (1 + |Real.log t|)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self K) hnn
      _ ≤ |K| * (3 * Real.sqrt t) := mul_le_mul_of_nonneg_left hlog (abs_nonneg K)
      _ = 3 * |K| * Real.sqrt t := by ring
  -- constants of the `ε`-argument (all `N`-independent)
  have hc2 : 0 ≤ |C₂| := abs_nonneg C₂
  have hKabs : 0 ≤ |K| := abs_nonneg K
  -- part 1
  have part1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ hN : N₀ ≤ N, ∀ t ∈ softTimeInterval T,
      |∫ p, (sdfcAk (O N hN) t p.1 p.2) ^ 2 ∂(μ.prod μ) - 4 * ℓ N * β t| ≤
        ε * (1 + t * ℓ N) := by
    intro ε hε
    set X : ℝ := ε / (16 * (G + 1) * (|C₂| + 1)) with hX
    have hXpos : 0 < X := by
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
    have hGw : G * (1 + |C₂|) * X ≤ ε / 16 := by
      have hXd : (G + 1) * (|C₂| + 1) * X = ε / 16 := by
        rw [hX]; field_simp
      have h1 : G * (1 + |C₂|) * X ≤ (G + 1) * (|C₂| + 1) * X := by
        apply mul_le_mul_of_nonneg_right _ hXpos.le
        nlinarith
      linarith
    -- thresholds for `ℓ`
    set L₀ : ℝ := 1 + |8 * (G * K') / ε| + |8 * G / ε| + (12 * |K| / ε) ^ 2 with hL₀
    have hℓev : ∀ᶠ N in atTop, L₀ ≤ ℓ N := h.ℓ_top.eventually_ge_atTop L₀
    have hNev : ∀ᶠ N in atTop, N₀ ≤ N ∧ N₁ ≤ N :=
      (eventually_ge_atTop N₀).and (eventually_ge_atTop N₁)
    filter_upwards [hℓev, hNev] with N hℓN hNN
    intro hN t ht
    have hℓ1 : 1 ≤ ℓ N := by
      have := abs_nonneg (8 * (G * K') / ε)
      have := abs_nonneg (8 * G / ε)
      have := sq_nonneg (12 * |K| / ε)
      rw [hL₀] at hℓN
      linarith
    have hA1 : 8 * (G * K') / ε ≤ ℓ N := by
      have := le_abs_self (8 * (G * K') / ε)
      have := abs_nonneg (8 * G / ε)
      have := sq_nonneg (12 * |K| / ε)
      rw [hL₀] at hℓN
      linarith
    have hA2 : 8 * G / ε ≤ ℓ N := by
      have := le_abs_self (8 * G / ε)
      have := abs_nonneg (8 * (G * K') / ε)
      have := sq_nonneg (12 * |K| / ε)
      rw [hL₀] at hℓN
      linarith
    have hA3 : (12 * |K| / ε) ^ 2 ≤ ℓ N := by
      have := abs_nonneg (8 * (G * K') / ε)
      have := abs_nonneg (8 * G / ε)
      rw [hL₀] at hℓN
      linarith
    have hℓa : 8 * (G * K') ≤ ε * ℓ N := by
      have := (div_le_iff₀ hε).mp hA1
      linarith
    have hℓb : 8 * G ≤ ε * ℓ N := by
      have := (div_le_iff₀ hε).mp hA2
      linarith
    have hq : 12 * |K| ≤ ε * Real.sqrt (ℓ N) := by
      have hsq : 12 * |K| / ε ≤ Real.sqrt (ℓ N) := by
        rw [show 12 * |K| / ε = Real.sqrt ((12 * |K| / ε) ^ 2) from
          (Real.sqrt_sq (div_nonneg (by linarith) hε.le)).symm]
        exact Real.sqrt_le_sqrt hA3
      have := (div_le_iff₀ hε).mp hsq
      linarith
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · -- `t = 0`: the kernel vanishes and `β 0 = 0`
      subst h0
      have hz : ∀ z z' : Phase, sdfcAk (O N hN) 0 z z' = 0 := fun z z' => by
        unfold sdfcAk
        rw [(O N hN).P_diag 0 ⟨le_rfl, hTpos⟩ z z']
        simp
      have hβ0 : β 0 = 0 := by
        have h1 := h.β_le 0 ⟨le_rfl, hTpos⟩
        have h2 := h.β_nonneg 0 ⟨le_rfl, hTpos⟩
        simp only [mul_zero] at h1
        exact le_antisymm h1 h2
      have hI : ∫ p, (sdfcAk (O N hN) 0 p.1 p.2) ^ 2 ∂(μ.prod μ) = 0 := by
        simp [hz]
      rw [hI, hβ0]
      simpa using hε.le
    · -- `t > 0`
      have htT : t ≤ T := ht.2
      obtain ⟨w, hw0, hwX', hLF⟩ := hwX N hN hNN.2
      obtain ⟨J, hJ0, hJsq, hA⟩ := hpt N hN K' w t hLF hpos htT
      have ht1 : t ≤ 1 := htT.trans hT1
      have hJ2 : J ^ 2 ≤ |C₂| * t * (1 + ℓ N) := by
        rw [hJsq]
        have := h.J_sq N hN t ⟨hpos.le, htT⟩
        have e : C₂ * t * (1 + ℓ N) ≤ |C₂| * t * (1 + ℓ N) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) hpos.le)
            (by linarith)
        linarith
      have hJb : J ≤ 1 + |C₂| * t * (1 + ℓ N) := by
        nlinarith [sq_nonneg (J - 1 / 2)]
      have hQ : |J ^ 2 - 4 * ℓ N * β t| ≤ 3 * |K| * Real.sqrt t := by
        rw [hJsq]
        exact hmass N hN t hpos htT
      have hw' : G * w * (1 + |C₂|) ≤ ε / 16 := by
        have h1 : G * w * (1 + |C₂|) ≤ G * X * (1 + |C₂|) := by
          have : 0 ≤ G * (1 + |C₂|) := mul_nonneg hG0 (by linarith)
          nlinarith
        nlinarith
      exact sdfc_core hε hG0 hK'0 hw0 hc2 hKabs hpos ht1 hℓ1 hJ0 hJb hA hQ hw' hℓa hℓb hq
  -- part 2
  have part2 : ∃ C₅ : ℝ, ∀ᶠ N in atTop, ∀ hN : N₀ ≤ N, ∀ t ∈ softTimeInterval T,
      ∫ p, (sdfcAk (O N hN) t p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ C₅ * t * ℓ N := by
    obtain ⟨K₂, hK₂0, N₂, hfam1⟩ := hfam 1 one_pos le_rfl
    refine ⟨2 * |C₂| + G * (K₂ + C₄ * (1 + 2 * |C₂|) + 1), ?_⟩
    have hℓev : ∀ᶠ N in atTop, 1 ≤ ℓ N := h.ℓ_top.eventually_ge_atTop 1
    have hNev : ∀ᶠ N in atTop, N₀ ≤ N ∧ N₂ ≤ N :=
      (eventually_ge_atTop N₀).and (eventually_ge_atTop N₂)
    filter_upwards [hℓev, hNev] with N hℓN hNN
    intro hN t ht
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · subst h0
      have hz : ∀ z z' : Phase, sdfcAk (O N hN) 0 z z' = 0 := fun z z' => by
        unfold sdfcAk
        rw [(O N hN).P_diag 0 ⟨le_rfl, hTpos⟩ z z']
        simp
      have hI : ∫ p, (sdfcAk (O N hN) 0 p.1 p.2) ^ 2 ∂(μ.prod μ) = 0 := by
        simp [hz]
      rw [hI]
      simp
    · have htT : t ≤ T := ht.2
      have ht1 : t ≤ 1 := htT.trans hT1
      obtain ⟨w, hw0, hwle, hLF⟩ := hfam1 N hN hNN.2
      rw [Real.one_rpow, mul_one] at hwle
      obtain ⟨J, hJ0, hJsq, hA⟩ := hpt N hN K₂ w t hLF hpos htT
      have hJ2 : J ^ 2 ≤ |C₂| * t * (1 + ℓ N) := by
        rw [hJsq]
        have := h.J_sq N hN t ⟨hpos.le, htT⟩
        have e : C₂ * t * (1 + ℓ N) ≤ |C₂| * t * (1 + ℓ N) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) hpos.le)
            (by linarith)
        linarith
      have hJb : J ≤ 1 + |C₂| * t * (1 + ℓ N) := by
        nlinarith [sq_nonneg (J - 1 / 2)]
      exact sdfc_second hG0 hK₂0 hw0 hwle hC₄ hc2 hpos ht1 hℓN hJ0 hJb hJ2 hA
  exact ⟨part1, part2⟩

end RieszChaos.ProofsB

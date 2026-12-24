module

public import ChaosF.Section3.Proofs.SparseCellInt
public import ChaosF.Section3.Proofs.SparseCellPart

/-! # Part F, Section 3: the cell estimate `sc_cell`

`LineAction` is the conclusion of `local_line_action` (Sparse.lean), taken as a hypothesis. `sc_cell` cuts `[t₁,t₂]`
into pieces on which the budget increases by `n`, applies `LineAction` on each piece and adds up. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The local line action, as a hypothesis (word for word the conclusion of `local_line_action`). -/
def LineAction (ζ : ℝ → ℝ) (ν C₀ : ℝ) (m : ℕ) : Prop :=
  ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ ε H V a t₁ t₂ n : ℝ,
      (∀ x ∈ ({ε, H, V, n} : Set ℝ), (N : ℝ) ^ (-(m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ (m : ℝ)) → H ≤ 1 →
      a ≤ t₁ → t₁ < t₂ → t₂ ≤ a + 3 * H → charge N / ε * n / V ^ 2 ≤ (N : ℝ) ^ (-ν) →
      ∀ (A : Finset (Fin N)) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos), IsSystem ζ ε A t₁ t₂ γ f →
        (∀ i ∈ A, ∀ t ∈ Icc t₁ t₂, ‖γ t i‖ ≤ (N : ℝ) ^ (m : ℝ)) →
        (∫ t in t₁..t₂, ∑ i ∈ A, ‖f t i‖) ≤ (N : ℝ) ^ (m : ℝ) →
        ∀ c : Phase, (∀ t ∈ Ico t₁ t₂, ((near A H a t (bigRadius N V) c (γ t)).card : ℝ) ≤ C₀ * logScale N ^ m * n) →
          let b := budget c₀ ζ ε A H a V c γ f t₁ t₂
          let I := fun t => near A H a t (10 * V) c (γ t)
          let s := Real.sqrt (charge N / ε)
          (∫ t in t₁..t₂, ∑ i ∈ I t, ∑ j ∈ (I t).filter (fun j => i < j), pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) ≤
            C * logScale N ^ m' * s * V * b ^ 2 ∧
          (∫ t in t₁..t₂, ∑ i ∈ I t, ∑ j ∈ (I t).filter (fun j => i < j ∧ V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖),
              pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) ≤ C * logScale N ^ m' * s ^ 2 * b ^ 2 ∧
          (∫ t in t₁..t₂, ∑ i ∈ I t, ∑ j ∈ (I t).erase i, ∑ l ∈ (I t).erase i,
              mu (‖(γ t i).1 - (γ t j).1‖ / ε) * pairF ζ ε (γ t) i l) ≤ C * logScale N ^ m' * V * b ^ 2

lemma sc_isSystem_sub {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ τ τ' : ℝ} {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hs : IsSystem ζ ε A t₁ t₂ γ f) (h : Icc τ τ' ⊆ Icc t₁ t₂) :
    IsSystem ζ ε A τ τ' γ f :=
  ⟨fun t ht => hs.distinct t (h ht), fun i hi t ht => (hs.position i hi t (h ht)).mono h,
    fun i hi t ht => (hs.velocity i hi t (h ht)).mono h, fun i hi => (hs.exterior i hi).mono h⟩

/-- Adding up the piece bounds of a partition `σ 0 = t₁ < … < σ M = t₂`. -/
lemma sc_total {X : ℝ → ℝ} {t₁ t₂ K Q S : ℝ} {M : ℕ} {σ B : ℕ → ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (h12 : t₁ ≤ t₂) (hσ0 : σ 0 = t₁) (hσM : σ M = t₂) (hmem : ∀ k ≤ M, σ k ∈ Icc t₁ t₂)
    (hpiece : ∀ k < M, ∫ s in σ k..σ (k + 1), X s ≤ K * B k ^ 2)
    (hB0 : ∀ k < M, 0 ≤ B k) (hBQ : ∀ k < M, B k ≤ Q) (hsum : ∑ k ∈ Finset.range M, B k ≤ S) :
    ∫ s in t₁..t₂, X s ≤ K * (Q * S) := by
  by_cases hint : IntervalIntegrable X volume t₁ t₂
  · have hsplit : ∫ s in t₁..t₂, X s = ∑ k ∈ Finset.range M, ∫ s in σ k..σ (k + 1), X s := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (a := σ) (f := X) (μ := volume) ?_, hσ0, hσM]
      intro k hk
      have hk' : k + 1 ≤ M := hk
      exact hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le h12]; exact hmem k (by omega))
        (by rw [uIcc_of_le h12]; exact hmem (k + 1) hk'))
    rw [hsplit]
    calc ∑ k ∈ Finset.range M, ∫ s in σ k..σ (k + 1), X s ≤ ∑ k ∈ Finset.range M, K * (Q * B k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_range.1 hk
          refine (hpiece k hk').trans (mul_le_mul_of_nonneg_left ?_ hK)
          nlinarith [mul_nonneg (hB0 k hk') (sub_nonneg.2 (hBQ k hk'))]
      _ = K * (Q * ∑ k ∈ Finset.range M, B k) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ K * (Q * S) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hQ) hK
  · rw [intervalIntegral.integral_undef hint]
    exact mul_nonneg hK (mul_nonneg hQ hS)

/-- The arithmetic of a partition: the piece budgets `cnt k + d k + e` add up to at most `(C+2)(cnt 0 + D + e)`. -/
lemma sc_seq {M : ℕ} (hM : 1 ≤ M) (cnt d : ℕ → ℝ) (C n e D : ℝ) (hC : 0 ≤ C) (he0 : 0 ≤ e) (hen : e ≤ n)
    (hcnt0 : ∀ k < M, 0 ≤ cnt k) (hcnt : ∀ k < M, cnt k ≤ C * n) (hMD : ((M : ℝ) - 1) * n ≤ D)
    (hsumd : ∑ k ∈ Finset.range M, d k = D) :
    ∑ k ∈ Finset.range M, (cnt k + d k + e) ≤ (C + 2) * (cnt 0 + D + e) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hc0 : 0 ≤ cnt 0 := hcnt0 0 (by omega)
  have hm : (m : ℝ) * n ≤ D := by
    have h2 : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
    rw [h2] at hMD
    exact hMD
  have hsc : ∑ k ∈ Finset.range m, cnt (k + 1) ≤ C * D := by
    have h1 : ∑ k ∈ Finset.range m, cnt (k + 1) ≤ ∑ k ∈ Finset.range m, C * n :=
      Finset.sum_le_sum fun k hk => hcnt (k + 1) (by have := Finset.mem_range.1 hk; omega)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h3 := mul_le_mul_of_nonneg_left hm hC
    calc ∑ k ∈ Finset.range m, cnt (k + 1) ≤ (m : ℝ) * (C * n) := h1
      _ = C * ((m : ℝ) * n) := by ring
      _ ≤ C * D := h3
  have hme : (m : ℝ) * e ≤ D := by
    have := mul_le_mul_of_nonneg_left hen (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have hs : ∑ k ∈ Finset.range (m + 1), (cnt k + d k + e) =
      (∑ k ∈ Finset.range m, cnt (k + 1)) + cnt 0 + D + ((m : ℝ) + 1) * e := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumd, Finset.sum_range_succ', Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  rw [hs]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C + 1) (add_nonneg hc0 he0)]

lemma sc_final_bound {K n Φ C₀ Lm : ℝ} (hK : 0 ≤ K) (hn : 0 ≤ n) (hΦ : 0 ≤ Φ) (hC₀ : 0 ≤ C₀) (hL : 1 ≤ Lm) :
    K * (((C₀ * Lm + 2) * n) * ((C₀ * Lm + 2) * Φ)) ≤ K * ((C₀ + 2) ^ 2 * Lm ^ 2 * (n * Φ)) := by
  refine mul_le_mul_of_nonneg_left ?_ hK
  have hLm0 : 0 ≤ Lm := by linarith
  have hq : C₀ * Lm + 2 ≤ (C₀ + 2) * Lm := by nlinarith
  have hA : 0 ≤ C₀ * Lm + 2 := by nlinarith
  have hB : 0 ≤ (C₀ + 2) * Lm := by nlinarith
  have h2 := mul_le_mul hq hq hA hB
  have h3 : 0 ≤ n * Φ := mul_nonneg hn hΦ
  calc ((C₀ * Lm + 2) * n) * ((C₀ * Lm + 2) * Φ) = ((C₀ * Lm + 2) * (C₀ * Lm + 2)) * (n * Φ) := by ring
    _ ≤ (((C₀ + 2) * Lm) * ((C₀ + 2) * Lm)) * (n * Φ) := mul_le_mul_of_nonneg_right h2 h3
    _ = (C₀ + 2) ^ 2 * Lm ^ 2 * (n * Φ) := by ring

/-- **The cell estimate.** Same hypotheses as `local_line_action`; the bounds have `b ^ 2` replaced by `n * b`,
where `b` is the budget `Φ` of the interval. -/
theorem sc_cell (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν C₀ : ℝ) (hν : 0 < ν) (hC₀ : 0 < C₀) (m : ℕ)
    (hLA : LineAction ζ ν C₀ m) :
  ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ ε H V a t₁ t₂ n : ℝ,
      (∀ x ∈ ({ε, H, V, n} : Set ℝ), (N : ℝ) ^ (-(m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ (m : ℝ)) → H ≤ 1 →
      a ≤ t₁ → t₁ < t₂ → t₂ ≤ a + 3 * H → charge N / ε * n / V ^ 2 ≤ (N : ℝ) ^ (-ν) →
      ∀ (A : Finset (Fin N)) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos), IsSystem ζ ε A t₁ t₂ γ f →
        (∀ i ∈ A, ∀ t ∈ Icc t₁ t₂, ‖γ t i‖ ≤ (N : ℝ) ^ (m : ℝ)) →
        (∫ t in t₁..t₂, ∑ i ∈ A, ‖f t i‖) ≤ (N : ℝ) ^ (m : ℝ) →
        ∀ c : Phase, (∀ t ∈ Ico t₁ t₂, ((near A H a t (bigRadius N V) c (γ t)).card : ℝ) ≤ C₀ * logScale N ^ m * n) →
          let b := budget c₀ ζ ε A H a V c γ f t₁ t₂
          let I := fun t => near A H a t (10 * V) c (γ t)
          let s := Real.sqrt (charge N / ε)
          (∫ t in t₁..t₂, ∑ i ∈ I t, ∑ j ∈ (I t).filter (fun j => i < j), pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) ≤
            C * logScale N ^ m' * s * V * (n * b) ∧
          (∫ t in t₁..t₂, ∑ i ∈ I t, ∑ j ∈ (I t).filter (fun j => i < j ∧ V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖),
              pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) ≤ C * logScale N ^ m' * s ^ 2 * (n * b) ∧
          (∫ t in t₁..t₂, ∑ i ∈ I t, ∑ j ∈ (I t).erase i, ∑ l ∈ (I t).erase i,
              mu (‖(γ t i).1 - (γ t j).1‖ / ε) * pairF ζ ε (γ t) i l) ≤ C * logScale N ^ m' * V * (n * b) := by
  obtain ⟨c₀, C₁, hc₀, hC₁, m₁, N₁, hL⟩ := hLA
  refine ⟨c₀, C₁ * (C₀ + 2) ^ 2, hc₀, by positivity, m₁ + 2 * m,
    max N₁ (⌈Real.exp (max 1 (m / c₀))⌉₊ + 2), ?_⟩
  intro N hN hN2 ε H V a t₁ t₂ n hr hH ha ht12 ht2 hcharge A γ f hsys hpoly hexf c hcnt
  have hNN : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNc : ⌈Real.exp (max 1 (m / c₀))⌉₊ + 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hexpN : Real.exp (max 1 (m / c₀)) ≤ (N : ℝ) := by
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast (by omega : ⌈Real.exp (max 1 (m / c₀))⌉₊ ≤ N)
  have hXL : max 1 (m / c₀) ≤ logScale N := by
    have h := Real.log_le_log (Real.exp_pos (max 1 (m / c₀)))
      (show Real.exp (max 1 (m / c₀)) ≤ 2 * (N : ℝ) by linarith)
    rw [Real.log_exp] at h
    exact h
  have hL1 : 1 ≤ logScale N := le_trans (le_max_left _ _) hXL
  have hL0 : 0 ≤ logScale N := by linarith
  have hLm : (m : ℝ) ≤ logScale N * c₀ := by
    have h := le_trans (le_max_right _ _) hXL
    rwa [div_le_iff₀ hc₀] at h
  have hNm : (0 : ℝ) < (N : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hN0 _
  have hεr := hr ε (by simp)
  have hHr := hr H (by simp)
  have hVr := hr V (by simp)
  have hnr := hr n (by simp)
  have hε0 : 0 < ε := lt_of_lt_of_le hNm hεr.1
  have hH0 : 0 < H := lt_of_lt_of_le hNm hHr.1
  have hV0 : 0 < V := lt_of_lt_of_le hNm hVr.1
  have hn0 : 0 < n := lt_of_lt_of_le hNm hnr.1
  have hlogN : Real.log N ≤ logScale N := by
    show Real.log N ≤ Real.log (2 * (N : ℝ))
    exact Real.log_le_log hN0 (by linarith)
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have he_le : Real.exp (-c₀ * logScale N ^ 2) ≤ (N : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_def_of_pos hN0]
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
      mul_le_mul_of_nonneg_right hLm hL0]
  have he0 : 0 ≤ Real.exp (-c₀ * logScale N ^ 2) := (Real.exp_pos _).le
  have hen : Real.exp (-c₀ * logScale N ^ 2) ≤ n := le_trans he_le hnr.1
  have hζc : ContinuousOn ζ (Ici 0) := hζ.smooth.continuousOn
  obtain ⟨hGc, hGm, hG0, hGinc⟩ := sci_G_props hζc hε0 hsys H a V c hH0 hV0.le ht12.le
  obtain ⟨M, σ, hM1, hσ0, hσM, hσmem, hσlt, hσinc, hstep, hMlow, -, -⟩ :=
    part_seq (G := sciG ζ ε A H a V c γ f t₁) ht12 hn0 hGc hGm hG0
  have hσI : ∀ k < M, σ k ∈ Icc t₁ t₂ ∧ σ (k + 1) ∈ Icc t₁ t₂ :=
    fun k hk => ⟨hσmem k (by omega), hσmem (k + 1) (by omega)⟩
  have hsub : ∀ k < M, Icc (σ k) (σ (k + 1)) ⊆ Icc t₁ t₂ :=
    fun k hk => Icc_subset_Icc (hσI k hk).1.1 (hσI k hk).2.2
  have hincr : ∀ k < M, budget c₀ ζ ε A H a V c γ f (σ k) (σ (k + 1)) =
      ((near A H a (σ k) (bigRadius N V) c (γ (σ k))).card : ℝ) +
        (sciG ζ ε A H a V c γ f t₁ (σ (k + 1)) - sciG ζ ε A H a V c γ f t₁ (σ k)) +
        Real.exp (-c₀ * logScale N ^ 2) := by
    intro k hk
    have h := hGinc (σ k) (hσI k hk).1 (σ (k + 1)) (hσI k hk).2 (hσinc k hk).le
    unfold budget
    linarith
  have hd0 : ∀ k < M, 0 ≤ sciG ζ ε A H a V c γ f t₁ (σ (k + 1)) - sciG ζ ε A H a V c γ f t₁ (σ k) :=
    fun k hk => sub_nonneg.2 (hGm (hσI k hk).1 (hσI k hk).2 (hσinc k hk).le)
  have hcntle : ∀ k < M, ((near A H a (σ k) (bigRadius N V) c (γ (σ k))).card : ℝ) ≤
      C₀ * logScale N ^ m * n :=
    fun k hk => hcnt (σ k) ⟨(hσI k hk).1.1, hσlt k hk⟩
  have hsumd : ∑ k ∈ Finset.range M, (sciG ζ ε A H a V c γ f t₁ (σ (k + 1)) - sciG ζ ε A H a V c γ f t₁ (σ k)) =
      sciG ζ ε A H a V c γ f t₁ t₂ := by
    have h := Finset.sum_range_sub (fun k => sciG ζ ε A H a V c γ f t₁ (σ k)) M
    rw [h, hσM, hσ0, hG0]
    ring
  have hΦ : budget c₀ ζ ε A H a V c γ f t₁ t₂ = ((near A H a (σ 0) (bigRadius N V) c (γ (σ 0))).card : ℝ) +
      sciG ζ ε A H a V c γ f t₁ t₂ + Real.exp (-c₀ * logScale N ^ 2) := by
    rw [hσ0]
    have h := hGinc t₁ (left_mem_Icc.2 ht12.le) t₂ (right_mem_Icc.2 ht12.le) ht12.le
    unfold budget
    linarith [hG0]
  have hGt : 0 ≤ sciG ζ ε A H a V c γ f t₁ t₂ := by
    have := hGm (left_mem_Icc.2 ht12.le) (right_mem_Icc.2 ht12.le) ht12.le
    linarith [hG0]
  have hΦnn : 0 ≤ budget c₀ ζ ε A H a V c γ f t₁ t₂ := by
    rw [hΦ]
    exact add_nonneg (add_nonneg (Nat.cast_nonneg _) hGt) he0
  have hCL : 0 ≤ C₀ * logScale N ^ m := mul_nonneg hC₀.le (pow_nonneg hL0 m)
  have hLm1 : (1 : ℝ) ≤ logScale N ^ m := one_le_pow₀ hL1
  have hsum : ∑ k ∈ Finset.range M, budget c₀ ζ ε A H a V c γ f (σ k) (σ (k + 1)) ≤
      (C₀ * logScale N ^ m + 2) * budget c₀ ζ ε A H a V c γ f t₁ t₂ := by
    rw [Finset.sum_congr rfl (fun k hk => hincr k (Finset.mem_range.1 hk)), hΦ]
    have h := sc_seq hM1 (fun k => ((near A H a (σ k) (bigRadius N V) c (γ (σ k))).card : ℝ))
      (fun k => sciG ζ ε A H a V c γ f t₁ (σ (k + 1)) - sciG ζ ε A H a V c γ f t₁ (σ k))
      (C₀ * logScale N ^ m) n (Real.exp (-c₀ * logScale N ^ 2)) (sciG ζ ε A H a V c γ f t₁ t₂)
      hCL he0 hen (fun k hk => Nat.cast_nonneg _) hcntle hMlow hsumd
    exact h
  have hBQ : ∀ k < M, budget c₀ ζ ε A H a V c γ f (σ k) (σ (k + 1)) ≤ (C₀ * logScale N ^ m + 2) * n := by
    intro k hk
    have h1 := hcntle k hk
    have h2 := hstep k hk
    calc budget c₀ ζ ε A H a V c γ f (σ k) (σ (k + 1)) ≤ C₀ * logScale N ^ m * n + n + n := by
          rw [hincr k hk]; linarith
      _ = (C₀ * logScale N ^ m + 2) * n := by ring
  have hB0 : ∀ k < M, 0 ≤ budget c₀ ζ ε A H a V c γ f (σ k) (σ (k + 1)) := by
    intro k hk
    rw [hincr k hk]
    exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (hd0 k hk)) he0
  have key : ∀ (X : ℝ → ℝ) (K : ℝ), 0 ≤ K →
      (∀ k < M, ∫ s in σ k..σ (k + 1), X s ≤ K * budget c₀ ζ ε A H a V c γ f (σ k) (σ (k + 1)) ^ 2) →
      ∫ s in t₁..t₂, X s ≤ K * (((C₀ * logScale N ^ m + 2) * n) *
        ((C₀ * logScale N ^ m + 2) * budget c₀ ζ ε A H a V c γ f t₁ t₂)) := fun X K hK hp =>
    sc_total (B := fun k => budget c₀ ζ ε A H a V c γ f (σ k) (σ (k + 1))) (X := X) hK
      (mul_nonneg (by linarith) hn0.le) (mul_nonneg (by linarith) hΦnn) ht12.le hσ0 hσM
      (fun k hk => hσmem k hk) hp hB0 hBQ hsum
  have piece := fun k (hk : k < M) => hL N hNN hN2 ε H V a (σ k) (σ (k + 1)) n hr hH
    (le_trans ha (hσI k hk).1.1) (hσinc k hk) (le_trans (hσI k hk).2.2 ht2) hcharge A γ f
    (sc_isSystem_sub hsys (hsub k hk))
    (fun i hi t ht => hpoly i hi t (hsub k hk ht))
    (le_trans (intervalIntegral.integral_mono_interval (hσI k hk).1.1 (hσinc k hk).le (hσI k hk).2.2
      (Filter.Eventually.of_forall fun t => Finset.sum_nonneg fun i _ => norm_nonneg _)
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht12.le]
        exact continuousOn_finsetSum _ fun i hi => (hsys.exterior i hi).norm))) hexf)
    c (fun t ht => hcnt t ⟨le_trans (hσI k hk).1.1 ht.1, lt_of_lt_of_le ht.2 (hσI k hk).2.2⟩)
  have hK1 : 0 ≤ C₁ * logScale N ^ m₁ * Real.sqrt (charge N / ε) * V :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₁.le (pow_nonneg hL0 _)) (Real.sqrt_nonneg _)) hV0.le
  have hK2 : 0 ≤ C₁ * logScale N ^ m₁ * Real.sqrt (charge N / ε) ^ 2 :=
    mul_nonneg (mul_nonneg hC₁.le (pow_nonneg hL0 _)) (sq_nonneg _)
  have hK3 : 0 ≤ C₁ * logScale N ^ m₁ * V := mul_nonneg (mul_nonneg hC₁.le (pow_nonneg hL0 _)) hV0.le
  have hfin := fun K (hK : 0 ≤ K) => sc_final_bound hK hn0.le hΦnn hC₀.le hLm1
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (key _ _ hK1 (fun k hk => (piece k hk).1)) ?_
    refine le_trans (hfin _ hK1) (le_of_eq ?_)
    ring
  · refine le_trans (key _ _ hK2 (fun k hk => (piece k hk).2.1)) ?_
    refine le_trans (hfin _ hK2) (le_of_eq ?_)
    ring
  · refine le_trans (key _ _ hK3 (fun k hk => (piece k hk).2.2)) ?_
    refine le_trans (hfin _ hK3) (le_of_eq ?_)
    ring



end ChaosF.Proofs

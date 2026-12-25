module

public import RieszChaos.ProofsB.I1KC

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology ENNReal

namespace RieszChaos.I1

open RieszChaos.ProofsB

/-- Arithmetic for the `p = 4, q = 2` Kolmogorov–Chentsov modulus:
`(2^{-n})² / cR n⁴ = (n+1)⁸ 4^{-n}`. -/
lemma arith_cR_pow_sq (n : ℕ) :
    ((1 : ℝ) / 2 ^ n) ^ 2 / (Wiener.cR n) ^ 4 =
      ((n : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ n := by
  unfold Wiener.cR
  have h2 : ((2 : ℝ) ^ n) ^ 2 ≠ 0 := by positivity
  have hn : (((n : ℝ) + 1) ^ 2) ^ 4 ≠ 0 := by positivity
  have h4 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hL : ((1 : ℝ) / 2 ^ n) ^ 2 / (1 / ((n : ℝ) + 1) ^ 2) ^ 4 =
      (((n : ℝ) + 1) ^ 2) ^ 4 / ((2 : ℝ) ^ n) ^ 2 := by
    field_simp [h2, hn]
  rw [hL, h4]
  have h8 : (((n : ℝ) + 1) ^ 2) ^ 4 = ((n : ℝ) + 1) ^ 8 := by ring
  rw [h8, div_eq_mul_inv, ← inv_pow]
  congr 2
  norm_num

/-- Almost-sure dyadic growth bound (with the `|s-t|²` moment hypothesis). -/
lemma ae_goodPath_clamped_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ s t : ℝ, Integrable (fun ω => |X s ω - X t ω| ^ 4) μ)
    (h4 : ∀ s t : ℝ, ∫ ω, |X s ω - X t ω| ^ 4 ∂μ ≤ C * |s - t| ^ 2) :
    ∀ᵐ ω ∂μ, Wiener.GoodPath (fun t => X (clamp0T hT t) ω) := by
  let Xe : ℝ → Ω → ℝ := fun t ω => X (clamp0T hT t) ω
  have hint_e : ∀ s t : ℝ, Integrable (fun ω => |Xe s ω - Xe t ω| ^ 4) μ :=
    fun s t => hint (clamp0T hT s) (clamp0T hT t)
  have h4_e : ∀ s t : ℝ, ∫ ω, |Xe s ω - Xe t ω| ^ 4 ∂μ ≤ C * |s - t| ^ 2 := by
    intro s t
    have hcl := clamp0T_lipschitz hT s t
    have hpow : |clamp0T hT s - clamp0T hT t| ^ 2 ≤ |s - t| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcl 2
    exact (h4 (clamp0T hT s) (clamp0T hT t)).trans
      (mul_le_mul_of_nonneg_left hpow hC)
  -- Markov bound for a single dyadic increment
  have hsingle : ∀ (n k : ℕ),
      μ.real {ω | Wiener.cR n ≤
        |Wiener.inc (fun t => Xe t ω) n (k : ℤ)|} ≤
        C * (((n : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ n) := by
    intro n k
    have hinc : (fun ω => Wiener.inc (fun t => Xe t ω) n (k : ℤ)) =
        fun ω => Xe (((k : ℝ) + 1) / 2 ^ n) ω - Xe ((k : ℝ) / 2 ^ n) ω := by
      funext ω
      unfold Wiener.inc Wiener.gridVal
      have hcast : ((((k : ℤ) + 1 : ℤ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      norm_num
    have hset : {ω | Wiener.cR n ≤
        |Wiener.inc (fun t => Xe t ω) n (k : ℤ)|} =
        {ω | Wiener.cR n ≤ |Xe (((k : ℝ) + 1) / 2 ^ n) ω - Xe ((k : ℝ) / 2 ^ n) ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [show Wiener.inc (fun t => Xe t ω) n (k : ℤ) =
          Xe (((k : ℝ) + 1) / 2 ^ n) ω - Xe ((k : ℝ) / 2 ^ n) ω from congrFun hinc ω]
    rw [hset]
    have hcR : 0 < Wiener.cR n := by unfold Wiener.cR; positivity
    have hmark := markov_fourth (hint_e (((k : ℝ) + 1) / 2 ^ n) ((k : ℝ) / 2 ^ n))
      (h4_e (((k : ℝ) + 1) / 2 ^ n) ((k : ℝ) / 2 ^ n)) hcR
    refine hmark.trans ?_
    have hdiff : ((k : ℝ) + 1) / 2 ^ n - (k : ℝ) / 2 ^ n = (1 : ℝ) / 2 ^ n := by
      field_simp
      ring
    rw [hdiff, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ n),
      mul_div_assoc, arith_cR_pow_sq n]
  -- union bound over the grid
  have hbad : ∀ (m n : ℕ),
      μ.real {ω | ∃ k : ℕ, k < m * 2 ^ n ∧
        Wiener.cR n ≤ |Wiener.inc (fun t => Xe t ω) n (k : ℤ)|} ≤
        (m : ℝ) * C * (((n : ℝ) + 1) ^ 8 * (1 / 2 : ℝ) ^ n) := by
    intro m n
    set S : ℕ → Set Ω := fun k => {ω | Wiener.cR n ≤
      |Wiener.inc (fun t => Xe t ω) n (k : ℤ)|} with hS
    have hsub : {ω | ∃ k : ℕ, k < m * 2 ^ n ∧
        Wiener.cR n ≤ |Wiener.inc (fun t => Xe t ω) n (k : ℤ)|} ⊆
        ⋃ k ∈ Finset.range (m * 2 ^ n), S k := by
      intro ω hω
      obtain ⟨k, hk, h⟩ := hω
      exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, h⟩
    have hmono := measureReal_mono hsub (measure_ne_top μ _)
    refine hmono.trans ?_
    refine (measureReal_biUnion_finset_le (Finset.range (m * 2 ^ n)) S).trans ?_
    have hsum : ∑ k ∈ Finset.range (m * 2 ^ n), μ.real (S k) ≤
        ∑ k ∈ Finset.range (m * 2 ^ n),
          C * (((n : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ n) :=
      Finset.sum_le_sum fun k _ => hsingle n k
    refine hsum.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    have hpow : ((2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow]
      norm_num
    linear_combination ((m : ℝ) * C * ((n : ℝ) + 1) ^ 8) * hpow
  -- Borel-Cantelli over n, then over m
  have hm : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉
      {ω | ∃ k : ℕ, k < m * 2 ^ n ∧
        Wiener.cR n ≤ |Wiener.inc (fun t => Xe t ω) n (k : ℤ)|} := by
    intro m
    have hsum : Summable (fun n : ℕ =>
        (m : ℝ) * C * (((n : ℝ) + 1) ^ 8 * (1 / 2 : ℝ) ^ n)) :=
      (Wiener.summable_poly_mul_geom 8 (by norm_num) (by norm_num)).mul_left _
    have hb0 : ∀ n : ℕ, 0 ≤ (m : ℝ) * C * (((n : ℝ) + 1) ^ 8 * (1 / 2 : ℝ) ^ n) := by
      intro n; positivity
    refine Wiener.ae_eventually_notMem_of_summable μ _ _ hsum hb0 (fun n => ?_)
    have hnn : 0 ≤ (m : ℝ) * C * (((n : ℝ) + 1) ^ 8 * (1 / 2 : ℝ) ^ n) := hb0 n
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hnn).2 (hbad m n)
  filter_upwards [MeasureTheory.ae_all_iff.2 hm] with ω hω
  rw [goodPath_iff]
  intro m
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω m)
  refine ⟨N, fun n hn k hk => ?_⟩
  have hnot := hN n hn
  have hk' : k < m * 2 ^ n := by exact_mod_cast hk
  have hnotlt : ¬ (Wiener.cR n ≤
      |Wiener.inc (fun t => Xe t ω) n (k : ℤ)|) :=
    fun hle => hnot ⟨k, hk', hle⟩
  exact le_of_lt (lt_of_not_ge hnotlt)

/-- Almost-sure convergence of the dyadic interpolants from below, with the
`|s - t|²` moment hypothesis. -/
lemma ae_tendsto_sdy_clamped_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ) {T : ℝ} (hT : 0 ≤ T) {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ s t : ℝ, Integrable (fun ω => |X s ω - X t ω| ^ 4) μ)
    (h4 : ∀ s t : ℝ, ∫ ω, |X s ω - X t ω| ^ 4 ∂μ ≤ C * |s - t| ^ 2)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∀ᵐ ω ∂μ, Tendsto (fun j : ℕ =>
        X (clamp0T hT (Wiener.sdy t j)) ω) atTop
      (𝓝 (X (clamp0T hT t) ω)) := by
  let Xe : ℝ → Ω → ℝ := fun s ω => X (clamp0T hT s) ω
  have hint_e : ∀ s t : ℝ, Integrable (fun ω => |Xe s ω - Xe t ω| ^ 4) μ :=
    fun s t => hint (clamp0T hT s) (clamp0T hT t)
  have h4_e : ∀ s t : ℝ, ∫ ω, |Xe s ω - Xe t ω| ^ 4 ∂μ ≤ C * |s - t| ^ 2 := by
    intro s t
    have hcl := clamp0T_lipschitz hT s t
    have hpow : |clamp0T hT s - clamp0T hT t| ^ 2 ≤ |s - t| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcl 2
    exact (h4 (clamp0T hT s) (clamp0T hT t)).trans
      (mul_le_mul_of_nonneg_left hpow hC)
  have hsingle : ∀ j : ℕ,
      μ.real {ω | Wiener.cR j ≤ |Xe (Wiener.sdy t j) ω - Xe t ω|} ≤
        C * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j) := by
    intro j
    have hcR : 0 < Wiener.cR j := by unfold Wiener.cR; positivity
    have hmark := markov_fourth (hint_e (Wiener.sdy t j) t) (h4_e (Wiener.sdy t j) t) hcR
    refine hmark.trans ?_
    have hb := Wiener.sdy_bounds t ht.1 j
    have hd : 0 ≤ t - Wiener.sdy t j := by linarith [hb.2.1]
    have habs : |Wiener.sdy t j - t| = t - Wiener.sdy t j := by
      rw [abs_sub_comm, abs_of_nonneg hd]
    have hpow : (t - Wiener.sdy t j) ^ 2 ≤ ((1 / 2 : ℝ) ^ j) ^ 2 :=
      pow_le_pow_left₀ hd hb.2.2 2
    have hhalf : ((1 / 2 : ℝ) ^ j) ^ 2 = ((1 : ℝ) / 2 ^ j) ^ 2 := by
      rw [one_div_pow]
    rw [habs, mul_div_assoc]
    calc C * ((t - Wiener.sdy t j) ^ 2 / (Wiener.cR j) ^ 4)
        ≤ C * (((1 / 2 : ℝ) ^ j) ^ 2 / (Wiener.cR j) ^ 4) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hpow (by positivity)) hC
      _ = C * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j) := by
          rw [hhalf, arith_cR_pow_sq j]
  have hsum : Summable (fun j : ℕ => C * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j)) :=
    (Wiener.summable_poly_mul_geom 8 (by norm_num) (by norm_num)).mul_left _
  have hb0 : ∀ j : ℕ, 0 ≤ C * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j) := by
    intro j; positivity
  have hbc := Wiener.ae_eventually_notMem_of_summable μ
    (fun j => {ω | Wiener.cR j ≤ |Xe (Wiener.sdy t j) ω - Xe t ω|})
    (fun j => C * (((j : ℝ) + 1) ^ 8 * (1 / 4 : ℝ) ^ j)) hsum hb0 (fun j => ?_)
  · filter_upwards [hbc] with ω hω
    have hcR0 : Tendsto (fun j : ℕ => Wiener.cR j) atTop (𝓝 0) := by
      refine squeeze_zero (fun j => ?_) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      · unfold Wiener.cR; positivity
      · unfold Wiener.cR
        apply one_div_le_one_div_of_le (by positivity)
        have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        nlinarith
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ hcR0
    have hω' : ∀ᶠ j in atTop, ω ∉
        {ω | Wiener.cR j ≤ |Xe (Wiener.sdy t j) ω - Xe t ω|} := hω
    filter_upwards [hω'] with j hj
    have hle := le_of_lt (lt_of_not_ge hj)
    simpa [Xe, Real.norm_eq_abs, abs_sub_comm] using hle
  · have hnn := hb0 j
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hnn).2 (hsingle j)

/-- **Kolmogorov–Chentsov (scalar, fourth moment controlled by `C |s - t|²`,
interval `[0,T]`).** A real process with a uniform `L⁴` increment bound
`E |X_s - X_t|⁴ ≤ C |s - t|²` has a measurable continuous modification on
`[0,T]`. -/
theorem exists_continuous_modification_scalar_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ) (hmeas : ∀ t : ℝ, Measurable (X t)) {T : ℝ} (hT : 0 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ s t : ℝ, Integrable (fun ω => |X s ω - X t ω| ^ 4) μ)
    (h4 : ∀ s t : ℝ, ∫ ω, |X s ω - X t ω| ^ 4 ∂μ ≤ C * |s - t| ^ 2) :
    ∃ Y : Ω → C(Set.Icc (0 : ℝ) T, ℝ),
      Measurable Y ∧
        ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T), ∀ᵐ ω ∂μ, Y ω ⟨t, ht⟩ = X t ω := by
  classical
  let Xe : ℝ → Ω → ℝ := fun s ω => X (clamp0T hT s) ω
  let goodSet : Set Ω := {ω | Wiener.GoodPath (fun s => Xe s ω)}
  have hgood_meas : MeasurableSet goodSet :=
    measurable_goodSet_clamped X hmeas hT
  let pathFun : Ω → C(Set.Icc (0 : ℝ) T, ℝ) := fun ω =>
    if h : ω ∈ goodSet then
      ⟨fun t : Set.Icc (0 : ℝ) T => Wiener.Yb (fun s => Xe s ω) t.1, by
        have hG : Wiener.GoodPath (fun s => Xe s ω) := h
        have hcontOn : ContinuousOn (fun t : ℝ => Wiener.Yb (fun s => Xe s ω) t)
            (Set.Icc (0 : ℝ) T) := by
          refine (Wiener.continuousOn_Yb (fun s => Xe s ω) hG (⌈T⌉₊ + 1)).mono ?_
          intro t ht
          refine ⟨ht.1, ?_⟩
          have hTle : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
          have hsucc : (⌈T⌉₊ : ℝ) ≤ ((⌈T⌉₊ + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_succ ⌈T⌉₊
          exact ht.2.trans (hTle.trans hsucc)
        exact continuousOn_iff_continuous_domRestrict.mp hcontOn⟩
    else 0
  have hpath_meas : Measurable pathFun := by
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    have hlim : ∀ ω : Ω, Tendsto (fun n : ℕ =>
        goodSet.indicator (fun ω =>
          Wiener.approx (fun s => Xe s ω) n t.1) ω) atTop (𝓝 (pathFun ω t)) := by
      intro ω
      by_cases h : ω ∈ goodSet
      · simp only [Set.indicator_of_mem h]
        have hG : Wiener.GoodPath (fun s => Xe s ω) := h
        have hpv : pathFun ω t = Wiener.Yb (fun s => Xe s ω) t.1 := by
          dsimp [pathFun]
          rw [dite_eq_left h]
          rfl
        rw [hpv]
        exact Wiener.tendsto_approx_Yb (fun s => Xe s ω) hG t.1 t.2.1
      · simp only [Set.indicator_of_notMem h]
        have hpv : pathFun ω t = 0 := by
          dsimp [pathFun]
          rw [dite_eq_right h]
          rfl
        rw [hpv]
        exact tendsto_const_nhds
    refine measurable_of_tendsto_metrizable (f := fun n ω =>
      goodSet.indicator (fun ω =>
        Wiener.approx (fun s => Xe s ω) n t.1) ω) (fun n => ?_) ?_
    · exact (measurable_approx_clamped X hmeas hT n t.1).indicator hgood_meas
    · exact tendsto_pi_nhds.2 hlim
  refine ⟨pathFun, hpath_meas, fun t ht => ?_⟩
  have hgood_ae := ae_goodPath_clamped_sq X hT hC hint h4
  have hsdy_ae := ae_tendsto_sdy_clamped_sq X hT hC hint h4 ht
  filter_upwards [hgood_ae, hsdy_ae] with ω hgood hsdy
  have hG : Wiener.GoodPath (fun s => Xe s ω) := hgood
  have hmem : ω ∈ goodSet := hgood
  have hpv : pathFun ω ⟨t, ht⟩ = Wiener.Yb (fun s => Xe s ω) t := by
    dsimp [pathFun]
    rw [dite_eq_left hmem]
    rfl
  rw [hpv]
  have hcont := Wiener.tendsto_Yb_sdy (fun s => Xe s ω) hG t ht.1
  have hdy : (fun j : ℕ => Wiener.Yb (fun s => Xe s ω) (Wiener.sdy t j)) =
      fun j : ℕ => Xe (Wiener.sdy t j) ω := by
    funext j
    exact Wiener.Yb_dyadic (fun s => Xe s ω) j ⌊t * 2 ^ j⌋
  rw [hdy] at hcont
  have heq := tendsto_nhds_unique hcont hsdy
  rw [heq]
  simp [clamp0T_of_mem hT ht]

/-- **Almost-everywhere-measurable form of the scalar `p = 4, q = 2`
Kolmogorov–Chentsov lemma.** Only `AEMeasurable` at each fixed time is
required; each coordinate is replaced by a measurable representative, which
does not change the a.e. `L⁴` increment bound. This is the form directly
applicable to a `secondChaos` process, which is known to be `MemLp 2` (hence
`AEMeasurable`) rather than pointwise measurable. -/
theorem exists_continuous_modification_scalar_sq_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ) (hmeas : ∀ t : ℝ, AEMeasurable (X t) μ) {T : ℝ} (hT : 0 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ s t : ℝ, Integrable (fun ω => |X s ω - X t ω| ^ 4) μ)
    (h4 : ∀ s t : ℝ, ∫ ω, |X s ω - X t ω| ^ 4 ∂μ ≤ C * |s - t| ^ 2) :
    ∃ Y : Ω → C(Set.Icc (0 : ℝ) T, ℝ),
      Measurable Y ∧
        ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T), ∀ᵐ ω ∂μ, Y ω ⟨t, ht⟩ = X t ω := by
  classical
  let g : ℝ → Ω → ℝ := fun t => Classical.choose (hmeas t)
  have hgmeas : ∀ t : ℝ, Measurable (g t) :=
    fun t => (Classical.choose_spec (hmeas t)).1
  have hgae : ∀ t : ℝ, X t =ᵐ[μ] g t :=
    fun t => (Classical.choose_spec (hmeas t)).2
  have hint_g : ∀ s t : ℝ, Integrable (fun ω => |g s ω - g t ω| ^ 4) μ := by
    intro s t
    have hEq : (fun ω => |X s ω - X t ω| ^ 4) =ᵐ[μ]
        (fun ω => |g s ω - g t ω| ^ 4) := by
      filter_upwards [hgae s, hgae t] with ω hs ht
      rw [hs, ht]
    exact (hint s t).congr hEq
  have h4_g : ∀ s t : ℝ,
      ∫ ω, |g s ω - g t ω| ^ 4 ∂μ ≤ C * |s - t| ^ 2 := by
    intro s t
    have hEq : (fun ω => |g s ω - g t ω| ^ 4) =ᵐ[μ]
        (fun ω => |X s ω - X t ω| ^ 4) := by
      filter_upwards [hgae s, hgae t] with ω hs ht
      rw [hs, ht]
    rw [integral_congr_ae hEq]
    exact h4 s t
  obtain ⟨Y, hYmeas, hYae⟩ :=
    exists_continuous_modification_scalar_sq g hgmeas hT hC hint_g h4_g
  refine ⟨Y, hYmeas, fun t ht => ?_⟩
  filter_upwards [hYae t ht, hgae t] with ω hY hg
  exact hY.trans hg.symm

end RieszChaos.I1

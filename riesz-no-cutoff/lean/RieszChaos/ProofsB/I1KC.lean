module

public import RieszChaos.ProofsB.BrownianExistence

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology ENNReal

namespace RieszChaos.I1

open RieszChaos.ProofsB

/-- Clamping to `[0,T]` via `Set.projIcc`. -/
noncomputable def clamp0T {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : ℝ :=
  ((Set.projIcc (0 : ℝ) T hT t : Set.Icc (0 : ℝ) T) : ℝ)

lemma clamp0T_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    clamp0T hT t ∈ Set.Icc (0 : ℝ) T :=
  (Set.projIcc (0 : ℝ) T hT t).2

lemma clamp0T_of_mem {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    clamp0T hT t = t := by
  unfold clamp0T
  rw [Set.projIcc_of_mem hT ht]

lemma clamp0T_lipschitz {T : ℝ} (hT : 0 ≤ T) (s t : ℝ) :
    |clamp0T hT s - clamp0T hT t| ≤ |s - t| := by
  rw [← Real.dist_eq]
  have h1 : dist (Set.projIcc (0 : ℝ) T hT s) (Set.projIcc (0 : ℝ) T hT t) ≤
      1 * dist s t :=
    (LipschitzWith.projIcc hT).dist_le_mul s t
  have h2 : dist (clamp0T hT s) (clamp0T hT t) =
      dist (Set.projIcc (0 : ℝ) T hT s) (Set.projIcc (0 : ℝ) T hT t) := by
    simpa [clamp0T] using
      (Subtype.dist_eq (Set.projIcc (0 : ℝ) T hT s) (Set.projIcc (0 : ℝ) T hT t)).symm
  rw [h2]
  simpa [Real.dist_eq] using h1

/-- Markov bound for a fourth moment bound. -/
lemma markov_fourth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable (fun ω => |f ω| ^ 4) μ)
    {C : ℝ} (hC : ∫ ω, |f ω| ^ 4 ∂μ ≤ C) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | c ≤ |f ω|} ≤ C / c ^ 4 := by
  have hnn : 0 ≤ᵐ[μ] fun ω => |f ω| ^ 4 :=
    Filter.Eventually.of_forall fun ω => by positivity
  have hmark := mul_meas_ge_le_integral_of_nonneg hnn hf (c ^ 4)
  have hcp : 0 < c ^ 4 := by positivity
  have hset : {ω | c ^ 4 ≤ |f ω| ^ 4} = {ω | c ≤ |f ω|} := by
    ext ω
    have h : (c ≤ |f ω|) ↔ (c ^ 4 ≤ |f ω| ^ 4) := by
      constructor
      · intro hle
        exact pow_le_pow_left₀ hc.le hle 4
      · intro hle
        by_contra hlt
        push Not at hlt
        have : |f ω| ^ 4 < c ^ 4 := pow_lt_pow_left₀ hlt (abs_nonneg _) (by norm_num)
        linarith
    exact h.symm
  rw [hset] at hmark
  have hle : c ^ 4 * μ.real {ω | c ≤ |f ω|} ≤ C := hmark.trans hC
  calc μ.real {ω | c ≤ |f ω|} = (c ^ 4 * μ.real {ω | c ≤ |f ω|}) / c ^ 4 := by
        field_simp [hcp.ne']
    _ ≤ C / c ^ 4 := div_le_div_of_nonneg_right hle hcp.le

/-- `GoodPath` in eventually-atTop form over natural indices. -/
lemma goodPath_iff {G : ℝ → ℝ} :
    Wiener.GoodPath G ↔
      ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ,
        (k : ℝ) < (m : ℝ) * 2 ^ n → |Wiener.inc G n (k : ℤ)| ≤ Wiener.cR n := by
  unfold Wiener.GoodPath
  constructor
  · intro h m
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h m)
    refine ⟨N, fun n hn k hk => ?_⟩
    have h1 := hN n hn (k : ℤ) (by omega) (by simpa using hk)
    simpa using h1
  · intro h m
    obtain ⟨N, hN⟩ := h m
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn i hi0 hi => ?_⟩
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have hk : (k : ℝ) < (m : ℝ) * 2 ^ n := by simpa using hi
    simpa using hN n hn k hk

/-- The clamped process is measurable at every fixed time. -/
lemma measurable_clamped_process {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (hmeas : ∀ t : ℝ, Measurable (X t)) {T : ℝ} (hT : 0 ≤ T)
    (t : ℝ) : Measurable (fun ω => X (clamp0T hT t) ω) :=
  hmeas (clamp0T hT t)

/-- Measurability of the interpolating approximant of the clamped process. -/
lemma measurable_approx_clamped {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (hmeas : ∀ t : ℝ, Measurable (X t)) {T : ℝ} (hT : 0 ≤ T)
    (n : ℕ) (t : ℝ) :
    Measurable (fun ω => Wiener.approx (fun s => X (clamp0T hT s) ω) n t) := by
  set j : ℤ := ⌊t * 2 ^ n⌋ with hj
  have h1 : Measurable (fun ω : Ω => X (clamp0T hT ((j : ℝ) / 2 ^ n)) ω) := hmeas _
  have h2 : Measurable (fun ω : Ω =>
      X (clamp0T hT (((j + 1 : ℤ) : ℝ) / 2 ^ n)) ω) := hmeas _
  have hgoal : (fun ω : Ω => Wiener.approx (fun s => X (clamp0T hT s) ω) n t) =
      fun ω => X (clamp0T hT ((j : ℝ) / 2 ^ n)) ω +
        (t * 2 ^ n - (j : ℝ)) *
          (X (clamp0T hT (((j + 1 : ℤ) : ℝ) / 2 ^ n)) ω -
            X (clamp0T hT ((j : ℝ) / 2 ^ n)) ω) := by
    funext ω
    simp [Wiener.approx, Wiener.piLin, Wiener.gridVal, j]
  rw [hgoal]
  exact h1.add ((h2.sub h1).const_mul _)

lemma arith_cR_pow (n : ℕ) :
    ((1 : ℝ) / 2 ^ n) ^ 4 / (Wiener.cR n) ^ 4 =
      ((n : ℝ) + 1) ^ 8 * (1 / 16 : ℝ) ^ n := by
  unfold Wiener.cR
  have h2 : ((2 : ℝ) ^ n) ^ 4 ≠ 0 := by positivity
  have hn : (((n : ℝ) + 1) ^ 2) ^ 4 ≠ 0 := by positivity
  have h16 : ((2 : ℝ) ^ n) ^ 4 = (16 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hL : ((1 : ℝ) / 2 ^ n) ^ 4 / (1 / ((n : ℝ) + 1) ^ 2) ^ 4 =
      (((n : ℝ) + 1) ^ 2) ^ 4 / ((2 : ℝ) ^ n) ^ 4 := by
    field_simp [h2, hn]
  rw [hL, h16]
  have h8 : (((n : ℝ) + 1) ^ 2) ^ 4 = ((n : ℝ) + 1) ^ 8 := by ring
  rw [h8, div_eq_mul_inv, ← inv_pow]
  congr 2
  norm_num

lemma ae_goodPath_clamped {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ) (hmeas : ∀ t : ℝ, Measurable (X t)) {T : ℝ} (hT : 0 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ s t : ℝ, Integrable (fun ω => |X s ω - X t ω| ^ 4) μ)
    (h4 : ∀ s t : ℝ, ∫ ω, |X s ω - X t ω| ^ 4 ∂μ ≤ C * |s - t| ^ 4) :
    ∀ᵐ ω ∂μ, Wiener.GoodPath (fun t => X (clamp0T hT t) ω) := by
  let Xe : ℝ → Ω → ℝ := fun t ω => X (clamp0T hT t) ω
  have hint_e : ∀ s t : ℝ, Integrable (fun ω => |Xe s ω - Xe t ω| ^ 4) μ :=
    fun s t => hint (clamp0T hT s) (clamp0T hT t)
  have h4_e : ∀ s t : ℝ, ∫ ω, |Xe s ω - Xe t ω| ^ 4 ∂μ ≤ C * |s - t| ^ 4 := by
    intro s t
    have hcl := clamp0T_lipschitz hT s t
    have hpow : |clamp0T hT s - clamp0T hT t| ^ 4 ≤ |s - t| ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) hcl 4
    exact (h4 (clamp0T hT s) (clamp0T hT t)).trans
      (mul_le_mul_of_nonneg_left hpow hC)
  -- Markov bound for a single dyadic increment
  have hsingle : ∀ (n k : ℕ),
      μ.real {ω | Wiener.cR n ≤
        |Wiener.inc (fun t => Xe t ω) n (k : ℤ)|} ≤
        C * (((n : ℝ) + 1) ^ 8 * (1 / 16 : ℝ) ^ n) := by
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
      mul_div_assoc, arith_cR_pow n]
  -- union bound over the grid
  have hbad : ∀ (m n : ℕ),
      μ.real {ω | ∃ k : ℕ, k < m * 2 ^ n ∧
        Wiener.cR n ≤ |Wiener.inc (fun t => Xe t ω) n (k : ℤ)|} ≤
        (m : ℝ) * C * (((n : ℝ) + 1) ^ 8 * (1 / 8 : ℝ) ^ n) := by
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
          C * (((n : ℝ) + 1) ^ 8 * (1 / 16 : ℝ) ^ n) :=
      Finset.sum_le_sum fun k _ => hsingle n k
    refine hsum.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    have hpow : ((2 : ℝ) ^ n) * (1 / 16 : ℝ) ^ n = (1 / 8 : ℝ) ^ n := by
      rw [← mul_pow]
      norm_num
    linear_combination ((m : ℝ) * C * ((n : ℝ) + 1) ^ 8) * hpow
  -- Borel-Cantelli over n, then over m
  have hm : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉
      {ω | ∃ k : ℕ, k < m * 2 ^ n ∧
        Wiener.cR n ≤ |Wiener.inc (fun t => Xe t ω) n (k : ℤ)|} := by
    intro m
    have hsum : Summable (fun n : ℕ =>
        (m : ℝ) * C * (((n : ℝ) + 1) ^ 8 * (1 / 8 : ℝ) ^ n)) :=
      (Wiener.summable_poly_mul_geom 8 (by norm_num) (by norm_num)).mul_left _
    have hb0 : ∀ n : ℕ, 0 ≤ (m : ℝ) * C * (((n : ℝ) + 1) ^ 8 * (1 / 8 : ℝ) ^ n) := by
      intro n; positivity
    refine Wiener.ae_eventually_notMem_of_summable μ _ _ hsum hb0 (fun n => ?_)
    have hnn : 0 ≤ (m : ℝ) * C * (((n : ℝ) + 1) ^ 8 * (1 / 8 : ℝ) ^ n) := hb0 n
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

end RieszChaos.I1

namespace RieszChaos.I1

open RieszChaos.ProofsB

lemma measurable_inc_clamped {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (hmeas : ∀ t : ℝ, Measurable (X t)) {T : ℝ} (hT : 0 ≤ T)
    (n : ℕ) (k : ℕ) :
    Measurable (fun ω : Ω => Wiener.inc (fun t => X (clamp0T hT t) ω) n (k : ℤ)) := by
  have hinc : (fun ω : Ω => Wiener.inc (fun t => X (clamp0T hT t) ω) n (k : ℤ)) =
      fun ω => X (clamp0T hT (((k : ℝ) + 1) / 2 ^ n)) ω -
        X (clamp0T hT ((k : ℝ) / 2 ^ n)) ω := by
    funext ω
    unfold Wiener.inc Wiener.gridVal
    have hcast : ((((k : ℤ) + 1 : ℤ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    norm_num
  rw [hinc]
  exact (hmeas _).sub (hmeas _)

lemma measurable_goodSet_clamped {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (hmeas : ∀ t : ℝ, Measurable (X t)) {T : ℝ} (hT : 0 ≤ T) :
    MeasurableSet {ω : Ω | Wiener.GoodPath (fun t => X (clamp0T hT t) ω)} := by
  have hEq : {ω : Ω | Wiener.GoodPath (fun t => X (clamp0T hT t) ω)} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ k : ℕ,
        {ω : Ω | N ≤ n → ((k : ℝ) < (m : ℝ) * 2 ^ n →
          |Wiener.inc (fun t => X (clamp0T hT t) ω) n (k : ℤ)| ≤ Wiener.cR n)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    rw [goodPath_iff]
    constructor
    · intro h m
      obtain ⟨N, hN⟩ := h m
      exact ⟨N, fun n k hn hk => hN n hn k hk⟩
    · intro h m
      obtain ⟨N, hN⟩ := h m
      exact ⟨N, fun n hn k hk => hN n k hn hk⟩
  rw [hEq]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun k => ?_
  have hinc_meas : Measurable (fun ω : Ω =>
      |Wiener.inc (fun t => X (clamp0T hT t) ω) n (k : ℤ)|) :=
    (continuous_abs.measurable).comp (measurable_inc_clamped X hmeas hT n k)
  have hle : MeasurableSet {ω : Ω |
      |Wiener.inc (fun t => X (clamp0T hT t) ω) n (k : ℤ)| ≤ Wiener.cR n} :=
    measurableSet_le hinc_meas measurable_const
  have hk_imp : MeasurableSet {ω : Ω | (k : ℝ) < (m : ℝ) * 2 ^ n →
      |Wiener.inc (fun t => X (clamp0T hT t) ω) n (k : ℤ)| ≤ Wiener.cR n} := by
    by_cases hk : (k : ℝ) < (m : ℝ) * 2 ^ n
    · simpa [hk] using hle
    · simp [hk]
  by_cases hNn : N ≤ n
  · simpa [hNn] using hk_imp
  · simp [hNn]

/-- Tail convergence of the dyadic approximations from below for the clamped
process, almost surely. -/
lemma ae_tendsto_sdy_clamped {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ) {T : ℝ} (hT : 0 ≤ T) {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ s t : ℝ, Integrable (fun ω => |X s ω - X t ω| ^ 4) μ)
    (h4 : ∀ s t : ℝ, ∫ ω, |X s ω - X t ω| ^ 4 ∂μ ≤ C * |s - t| ^ 4)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∀ᵐ ω ∂μ, Tendsto (fun j : ℕ =>
        X (clamp0T hT (Wiener.sdy t j)) ω) atTop
      (𝓝 (X (clamp0T hT t) ω)) := by
  let Xe : ℝ → Ω → ℝ := fun s ω => X (clamp0T hT s) ω
  have hint_e : ∀ s t : ℝ, Integrable (fun ω => |Xe s ω - Xe t ω| ^ 4) μ :=
    fun s t => hint (clamp0T hT s) (clamp0T hT t)
  have h4_e : ∀ s t : ℝ, ∫ ω, |Xe s ω - Xe t ω| ^ 4 ∂μ ≤ C * |s - t| ^ 4 := by
    intro s t
    have hcl := clamp0T_lipschitz hT s t
    have hpow : |clamp0T hT s - clamp0T hT t| ^ 4 ≤ |s - t| ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) hcl 4
    exact (h4 (clamp0T hT s) (clamp0T hT t)).trans
      (mul_le_mul_of_nonneg_left hpow hC)
  have hsingle : ∀ j : ℕ,
      μ.real {ω | Wiener.cR j ≤ |Xe (Wiener.sdy t j) ω - Xe t ω|} ≤
        C * (((j : ℝ) + 1) ^ 8 * (1 / 16 : ℝ) ^ j) := by
    intro j
    have hcR : 0 < Wiener.cR j := by unfold Wiener.cR; positivity
    have hmark := markov_fourth (hint_e (Wiener.sdy t j) t) (h4_e (Wiener.sdy t j) t) hcR
    refine hmark.trans ?_
    have hb := Wiener.sdy_bounds t ht.1 j
    have hd : 0 ≤ t - Wiener.sdy t j := by linarith [hb.2.1]
    have habs : |Wiener.sdy t j - t| = t - Wiener.sdy t j := by
      rw [abs_sub_comm, abs_of_nonneg hd]
    have hpow : (t - Wiener.sdy t j) ^ 4 ≤ ((1 / 2 : ℝ) ^ j) ^ 4 :=
      pow_le_pow_left₀ hd hb.2.2 4
    have hhalf : ((1 / 2 : ℝ) ^ j) ^ 4 = ((1 : ℝ) / 2 ^ j) ^ 4 := by
      rw [one_div_pow]
    rw [habs, mul_div_assoc]
    calc C * ((t - Wiener.sdy t j) ^ 4 / (Wiener.cR j) ^ 4)
        ≤ C * (((1 / 2 : ℝ) ^ j) ^ 4 / (Wiener.cR j) ^ 4) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hpow (by positivity)) hC
      _ = C * (((j : ℝ) + 1) ^ 8 * (1 / 16 : ℝ) ^ j) := by
          rw [hhalf, arith_cR_pow j]
  have hsum : Summable (fun j : ℕ => C * (((j : ℝ) + 1) ^ 8 * (1 / 16 : ℝ) ^ j)) :=
    (Wiener.summable_poly_mul_geom 8 (by norm_num) (by norm_num)).mul_left _
  have hb0 : ∀ j : ℕ, 0 ≤ C * (((j : ℝ) + 1) ^ 8 * (1 / 16 : ℝ) ^ j) := by
    intro j; positivity
  have hbc := Wiener.ae_eventually_notMem_of_summable μ
    (fun j => {ω | Wiener.cR j ≤ |Xe (Wiener.sdy t j) ω - Xe t ω|})
    (fun j => C * (((j : ℝ) + 1) ^ 8 * (1 / 16 : ℝ) ^ j)) hsum hb0 (fun j => ?_)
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

end RieszChaos.I1

namespace RieszChaos.I1

open RieszChaos.ProofsB

/-- **Kolmogorov–Chentsov (scalar, fourth moment, interval `[0,T]`).**
A real process with a uniform fourth-moment bound
`E |X_s - X_t|^4 ≤ C |s - t|^4` has a measurable continuous modification
on `[0,T]`. -/
theorem exists_continuous_modification_scalar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ) (hmeas : ∀ t : ℝ, Measurable (X t)) {T : ℝ} (hT : 0 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ s t : ℝ, Integrable (fun ω => |X s ω - X t ω| ^ 4) μ)
    (h4 : ∀ s t : ℝ, ∫ ω, |X s ω - X t ω| ^ 4 ∂μ ≤ C * |s - t| ^ 4) :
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
          rw [dif_pos h]
          rfl
        rw [hpv]
        exact Wiener.tendsto_approx_Yb (fun s => Xe s ω) hG t.1 t.2.1
      · simp only [Set.indicator_of_notMem h]
        have hpv : pathFun ω t = 0 := by
          dsimp [pathFun]
          rw [dif_neg h]
          rfl
        rw [hpv]
        exact tendsto_const_nhds
    refine measurable_of_tendsto_metrizable (f := fun n ω =>
      goodSet.indicator (fun ω =>
        Wiener.approx (fun s => Xe s ω) n t.1) ω) (fun n => ?_) ?_
    · exact (measurable_approx_clamped X hmeas hT n t.1).indicator hgood_meas
    · exact tendsto_pi_nhds.2 hlim
  refine ⟨pathFun, hpath_meas, fun t ht => ?_⟩
  have hgood_ae := ae_goodPath_clamped X hmeas hT hC hint h4
  have hsdy_ae := ae_tendsto_sdy_clamped X hT hC hint h4 ht
  filter_upwards [hgood_ae, hsdy_ae] with ω hgood hsdy
  have hG : Wiener.GoodPath (fun s => Xe s ω) := hgood
  have hmem : ω ∈ goodSet := hgood
  have hpv : pathFun ω ⟨t, ht⟩ = Wiener.Yb (fun s => Xe s ω) t := by
    dsimp [pathFun]
    rw [dif_pos hmem]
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
  simp [Xe, clamp0T_of_mem hT ht]

end RieszChaos.I1

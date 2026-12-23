module

public import CoulombCutoff.Long.S4Pair.Cap
public import CoulombCutoff.Long.S4Pair.RowgShell
public import CoulombCutoff.Short.S4Average.Rows
public import CoulombCutoff.Long.S4Pair.MeasPre

/-!
# rev3 §4.2: pieces of `eq:rowg` (node B.4.4)

Proof of the three estimates of `rowg_bound` (rev3 L1143-1151), `rowg_rows`: spatial integration
of `eq:cap` over the dyadic shells of `Cap.lean`, through explicit symmetric majorants in the
visit time `V_k(z, z') = |{s ∈ (0, l] : |R_s| ≤ 3 r_k}|` (`PairEnv.shellVisit`):
* `rowg_shell_facts`: per shell, `|P_k| + l |B_k| ≤ min(Λ V_k/(N r_k²), Λ/(N r_k)) +
  Λ l r_k/N`, and the local Lipschitz constants of `P_k` in `v` and `x`
  (`Λ (r_k + l) V_k/(N r_k³) + Λ l r_k/N`, `Λ V_k/(N r_k³) + Λ l r_k/N`), with `Λ ≼ 1`; and the
  linearity `P^l = ∑_k P^l_k`, `B^l = ∑_k B^l_k` (from `RowgShell`, `cap_P_long`,
  `cap_centre_long`);
* `rowg_visit_L1`: `z' ↦ V_k(z, z')` is measurable and `∫ V_k(z, ·) dμ_t ≤ C l r_k³` (Tonelli and
  `bjR_setting`);
* `rowg_continuous`: joint continuity of `P^l, B^l`, measurability of `g^l, h^l` (in Mathlib
  `eLpNorm` of a non-measurable function is `∞`);
* the number of shells `≤ 5 log N`, `∑_k r_k ≤ 8 τ`; `rowNormQ` bounds from symmetric measurable
  majorants (`rowNormQ_one_le_maj`, `rowNormQ_two_sq_le_maj`);
* `rowg_core` (the shell summation, rev4 `rows_core`), `rowg_generic` (the row bounds from the
  shell structure; gradients via `norm_gradient_le_of_lip`), `rowg_rows` (assembly).

Differs from the paper: the explicit majorants above (visit radius `3 r_k`) replace "spatial
integration of `eq:cap`"; the gradients are bounded through local Lipschitz constants (the shell
primitives need not be differentiable); the number of shells `≲ log N` and the score bound are
absorbed in `L^σ` (`log_sq_le_lScale`).

Main declarations: `PairEnv.shellVisit`, `rowg_shell_facts`, `rowg_visit_L1`, `rowg_continuous`,
`rowg_generic`, `rowg_rows`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The visit time of shell `k`: `V_k(z, z') = |{s ∈ (0, l] : |R_s| ≤ 3 r_k}|`. -/
noncomputable def PairEnv.shellVisit (e : PairEnv) (N k : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  visitTimeR e.ctx (3 * shellScaleLong e.β N k) l t z z'

/-- `0 ≤ V_k ≤ l`. -/
theorem PairEnv.shellVisit_bounds (e : PairEnv) (N k : ℕ) {l : ℝ} (hl : 0 ≤ l) (t : ℝ)
    (z z' : Phase) : 0 ≤ e.shellVisit N k l t z z' ∧ e.shellVisit N k l t z z' ≤ l := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have : volume ({s : ℝ | ‖e.ctx.relPos t s z z'‖ ≤ 3 * shellScaleLong e.β N k} ∩
      Set.Ioc 0 l) ≤ ENNReal.ofReal l :=
    (measure_mono Set.inter_subset_right).trans (by rw [Real.volume_Ioc, sub_zero])
  exact ENNReal.toReal_le_of_le_ofReal hl this

/-- `V_k` is symmetric (`|R_s(z, z')| = |R_s(z', z)|`). -/
theorem PairEnv.shellVisit_symm (e : PairEnv) (N k : ℕ) (l t : ℝ) (z z' : Phase) :
    e.shellVisit N k l t z z' = e.shellVisit N k l t z' z := by
  unfold PairEnv.shellVisit visitTimeR
  congr 3
  ext s
  simp only [Set.mem_ofPred_eq, AvgCtx.relPos]
  rw [norm_sub_rev]

/-- The number of shells is `≤ 5 log N` (`N ≥ 3`). -/
theorem shellCountLong_add_one_le {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : 0 < κ) {N : ℕ} (hN : 3 ≤ N) : (shellCountLong β κ N : ℝ) + 1 ≤ 5 * Real.log N := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hε := capAux_cutoffScale_pos β hN1
  have hτ := capAux_tauLong_pos β κ hN1
  have hτ1 := capAux_tauLong_le_one hβ.1 hκ hN1
  have hlog1 : 1 ≤ Real.log N := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) hN3)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hε' : 1 / cutoffScale β N ≤ N := by
    unfold cutoffScale
    rw [one_div, ← Real.rpow_neg hNpos.le, neg_neg]
    calc (N : ℝ) ^ β ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith [hβ.2])
      _ = N := Real.rpow_one _
  have hratio : 2 * tauLong β κ N / cutoffScale β N ≤ 2 * N := by
    calc 2 * tauLong β κ N / cutoffScale β N = 2 * (tauLong β κ N * (1 / cutoffScale β N)) := by
          ring
      _ ≤ 2 * (1 * N) := by gcongr
      _ = 2 * N := by ring
  set L := Real.logb 2 (2 * tauLong β κ N / cutoffScale β N) with hL
  have hLle : L ≤ 1 + Real.log N / Real.log 2 := by
    have h1 : L ≤ Real.logb 2 (2 * N) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hratio
    have h2 : Real.logb 2 (2 * N) = 1 + Real.log N / Real.log 2 := by
      rw [Real.logb, Real.log_mul (by norm_num) hNpos.ne', add_div, div_self hlog2pos.ne']
    linarith
  have hdiv : Real.log N / Real.log 2 ≤ 2 * Real.log N := by
    rw [div_le_iff₀ hlog2pos]; nlinarith
  have hcnt : (shellCountLong β κ N : ℝ) ≤ max L 0 + 1 := by
    by_cases h0 : 0 ≤ L
    · have := Nat.ceil_lt_add_one h0
      have h' : (shellCountLong β κ N : ℝ) < L + 1 := this
      rw [max_eq_left h0]; exact h'.le
    · have : shellCountLong β κ N = 0 := by
        unfold shellCountLong; rw [← hL]; exact Nat.ceil_eq_zero.2 (not_le.1 h0).le
      rw [this]; have := le_max_right L 0; push_cast; linarith
  have hmax : max L 0 ≤ 1 + 2 * Real.log N := max_le (by linarith) (by linarith)
  linarith

/-- The shell radii sum to at most `8 τ` (geometric series, `r_K ≤ 4τ`). -/
theorem shellScaleLong_sum_le {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (shellCountLong β κ N + 1), shellScaleLong β N k ≤
      8 * tauLong β κ N := by
  have hε := capAux_cutoffScale_pos β hN
  have h4 := shellScaleLong_le_four_tau hβ hκ hN (le_refl (shellCountLong β κ N))
  have e : ∑ k ∈ Finset.range (shellCountLong β κ N + 1), shellScaleLong β N k =
      cutoffScale β N * ((2 ^ (shellCountLong β κ N + 1) - 1) / (2 - 1)) := by
    rw [← geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold shellScaleLong; ring
  rw [e]
  have : cutoffScale β N * 2 ^ (shellCountLong β κ N + 1) =
      2 * shellScaleLong β N (shellCountLong β κ N) := by
    unfold shellScaleLong; ring
  nlinarith

/-- `‖f‖_{L¹(μ)} ≤ ∫ M dμ` for `|f| ≤ M`, `f` a.e.-strongly measurable. -/
theorem eLpNorm_one_le_lintegral_maj {μ : Measure Phase} {f M : Phase → ℝ}
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x| ≤ M x) :
    eLpNorm f 1 μ ≤ ∫⁻ x, ENNReal.ofReal (M x) ∂μ := by
  rw [eLpNorm_eq_eLpNorm' one_ne_zero ENNReal.one_ne_top hf]
  unfold eLpNorm'
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
  exact lintegral_mono fun x => by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (h x)

/-- `‖f‖²_{L²(μ)} ≤ ∫ M² dμ` for `|f| ≤ M`, `f` a.e.-strongly measurable. -/
theorem eLpNorm_two_sq_le_lintegral_maj {μ : Measure Phase} {f M : Phase → ℝ}
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x| ≤ M x) :
    eLpNorm f 2 μ ^ 2 ≤ ∫⁻ x, ENNReal.ofReal (M x ^ 2) ∂μ := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf]
  unfold eLpNorm'
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_mono fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (h x) 2)

/-- **Row norm from a symmetric majorant, `q = 1`**: `|F| ≤ M`, `M` symmetric and
`∫ M(z, ·) dμ ≤ B` for every `z` give `‖F‖_{row,1} ≤ B`. -/
theorem rowNormQ_one_le_maj {μ : Measure Phase} {F M : Phase → Phase → ℝ}
    (hm1 : ∀ z, AEStronglyMeasurable (fun z' => F z z') μ)
    (hm2 : ∀ z', AEStronglyMeasurable (fun z => F z z') μ)
    (hFM : ∀ z z', |F z z'| ≤ M z z') (hsym : ∀ z z', M z z' = M z' z) {B : ENNReal}
    (hB : ∀ z, ∫⁻ z', ENNReal.ofReal (M z z') ∂μ ≤ B) : rowNormQ 1 μ F ≤ B := by
  unfold rowNormQ
  refine max_le (iSup_le fun z => (eLpNorm_one_le_lintegral_maj (hm1 z) (hFM z)).trans (hB z))
    (iSup_le fun z' => ?_)
  refine (eLpNorm_one_le_lintegral_maj (M := fun z => M z' z) (hm2 z') fun z => ?_).trans
    (hB z')
  rw [← hsym]; exact hFM z z'

/-- **Row norm from a symmetric majorant, `q = 2`**: `|F| ≤ M`, `M` symmetric and
`∫ M(z, ·)² dμ ≤ B` for every `z` give `‖F‖²_{row,2} ≤ B`. -/
theorem rowNormQ_two_sq_le_maj {μ : Measure Phase} {F M : Phase → Phase → ℝ}
    (hm1 : ∀ z, AEStronglyMeasurable (fun z' => F z z') μ)
    (hm2 : ∀ z', AEStronglyMeasurable (fun z => F z z') μ)
    (hFM : ∀ z z', |F z z'| ≤ M z z') (hsym : ∀ z z', M z z' = M z' z) {B : ENNReal}
    (hB : ∀ z, ∫⁻ z', ENNReal.ofReal (M z z' ^ 2) ∂μ ≤ B) : rowNormQ 2 μ F ^ 2 ≤ B := by
  have key : ∀ z, eLpNorm (fun z' => F z z') 2 μ ^ 2 ≤ B ∧
      eLpNorm (fun z' => F z' z) 2 μ ^ 2 ≤ B := fun z =>
    ⟨(eLpNorm_two_sq_le_lintegral_maj (hm1 z) (hFM z)).trans (hB z),
      (eLpNorm_two_sq_le_lintegral_maj (M := fun z' => M z z') (hm2 z) fun z' => by
        rw [hsym]; exact hFM z' z).trans (hB z)⟩
  unfold rowNormQ
  rcases le_total (⨆ z, eLpNorm (fun z' => F z z') 2 μ) (⨆ z', eLpNorm (fun z => F z z') 2 μ)
    with h | h
  · rw [max_eq_right h, ENNReal.iSup_pow]
    exact iSup_le fun z' => (key z').2
  · rw [max_eq_left h, ENNReal.iSup_pow]
    exact iSup_le fun z => (key z).1

/-- `∫⁻ ofReal F = ofReal (∫ F)` bound for an integrable nonnegative `F` with `N ∫ F ≤ B`. -/
theorem rowg_lintegral_le {μ : Measure Phase} {F : Phase → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hFi : Integrable F μ) {N B : ℝ} (hN : 0 < N) (hB : N * ∫ x, F x ∂μ ≤ B) :
    ∫⁻ x, ENNReal.ofReal (F x) ∂μ ≤ ENNReal.ofReal (B / N) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall hF0)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hN, mul_comm]; exact hB

/-- **The summation over shells** (`rows_core` with the explicit majorants of `rowg_shell_facts`):
for visit times `0 ≤ V_k ≤ l`, measurable, with `∫ V_k dμ ≤ C_V l r_k³`, the majorants
`a_k = min(Λ V_k/(N r_k²), Λ/(N r_k))`, `g_k = Λ (r_k + l) V_k/(N r_k³)`, `h_k = Λ V_k/(N r_k³)`,
`c_k = Λ l r_k/N` satisfy `N ∫ ∑_k (a_k + c_k + g_k + c_k) ≤ 16 Λ (1 + 2C_V) L lτ`,
`N² ∫ (∑_k (a_k + c_k))² ≤ 50 Λ² (C_V + 16) L² l`, `N ∫ ∑_k (h_k + c_k) ≤ Λ l (5 C_V L + 8)`
(`K ≤ 5L` shells, `∑ r_k ≤ 8τ`), as lower integrals. -/
theorem rowg_core (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℕ) {N l τ Λ CV Lg : ℝ}
    (r : ℕ → ℝ) (V : ℕ → Phase → ℝ) (hN : 0 < N) (hl : 0 < l) (hlτ : l ≤ τ) (hτ1 : τ ≤ 1)
    (hK : (K : ℝ) ≤ 5 * Lg) (hLg : 1 ≤ Lg) (hΛ : 0 ≤ Λ) (hCV : 0 ≤ CV)
    (hr0 : ∀ k, 0 < r k) (hr4 : ∀ k ∈ Finset.range K, r k ≤ 4 * τ)
    (hrs : ∑ k ∈ Finset.range K, r k ≤ 8 * τ) (hV0 : ∀ k x, 0 ≤ V k x) (hVl : ∀ k x, V k x ≤ l)
    (hVm : ∀ k ∈ Finset.range K, Measurable (V k))
    (hVi : ∀ k ∈ Finset.range K, ∫ x, V k x ∂μ ≤ CV * l * r k ^ 3) :
    (∫⁻ x, ENNReal.ofReal (∑ k ∈ Finset.range K,
        (min (Λ * V k x / (N * r k ^ 2)) (Λ / (N * r k)) + Λ * l * r k / N) +
      ∑ k ∈ Finset.range K, (Λ * (r k + l) * V k x / (N * r k ^ 3) + Λ * l * r k / N)) ∂μ ≤
        ENNReal.ofReal (16 * (Λ + Λ * CV + Λ * CV) * Lg * (l * τ) / N)) ∧
    (∫⁻ x, ENNReal.ofReal ((∑ k ∈ Finset.range K,
        (min (Λ * V k x / (N * r k ^ 2)) (Λ / (N * r k)) + Λ * l * r k / N)) ^ 2) ∂μ ≤
        ENNReal.ofReal (50 * (Λ * (Λ * CV) + 16 * Λ ^ 2) * Lg ^ 2 * l / N ^ 2)) ∧
    (∫⁻ x, ENNReal.ofReal (∑ k ∈ Finset.range K,
        (Λ * V k x / (N * r k ^ 3) + Λ * l * r k / N)) ∂μ ≤
        ENNReal.ofReal (Λ * l * (5 * CV * Lg + 8) / N)) := by
  set a : ℕ → Phase → ℝ := fun k x => min (Λ * V k x / (N * r k ^ 2)) (Λ / (N * r k)) with ha
  set gu : ℕ → Phase → ℝ := fun k x => Λ * (r k + l) * V k x / (N * r k ^ 3) with hgu
  set hu : ℕ → Phase → ℝ := fun k x => Λ * V k x / (N * r k ^ 3) with hhu
  set b : ℕ → Phase → ℝ := fun k _ => Λ * l * r k / N with hb
  have hVi' : ∀ k ∈ Finset.range K, Integrable (V k) μ := fun k hk =>
    Integrable.of_bound (hVm k hk).aestronglyMeasurable l (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hV0 k x)]; exact hVl k x)
  have hcm : ∀ k ∈ Finset.range K, ∀ c : ℝ, Integrable (fun x => c * V k x) μ := fun k hk c =>
    (hVi' k hk).const_mul c
  have ha0 : ∀ k x, 0 ≤ a k x := fun k x => by
    have := hr0 k; have := hV0 k x
    exact le_min (by positivity) (by positivity)
  have hai : ∀ k ∈ Finset.range K, Integrable (a k) μ := fun k hk => by
    have h1 : Measurable (a k) := by
      simp only [ha]
      exact ((hVm k hk).const_mul Λ |>.div_const _).min measurable_const
    refine Integrable.of_bound h1.aestronglyMeasurable (Λ / (N * r k))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ha0 k x)]; exact min_le_right _ _
  have hgu0 : ∀ k x, 0 ≤ gu k x := fun k x => by
    have := hr0 k; have := hV0 k x; simp only [hgu]; positivity
  have hgui : ∀ k ∈ Finset.range K, Integrable (gu k) μ := fun k hk => by
    have := (hcm k hk (Λ * (r k + l))).div_const (N * r k ^ 3)
    simpa only [hgu] using this
  have hhu0 : ∀ k x, 0 ≤ hu k x := fun k x => by
    have := hr0 k; have := hV0 k x; simp only [hhu]; positivity
  have hhui : ∀ k ∈ Finset.range K, Integrable (hu k) μ := fun k hk => by
    have := (hcm k hk Λ).div_const (N * r k ^ 3)
    simpa only [hhu] using this
  have hb0 : ∀ k x, 0 ≤ b k x := fun k x => by have := hr0 k; simp only [hb]; positivity
  -- the `L¹` norms of the majorants
  have ha7 : ∀ k ∈ Finset.range K, N * ∫ x, a k x ∂μ ≤ Λ * CV * (l * r k) := by
    intro k hk
    have hr := hr0 k
    have h1 : ∫ x, a k x ∂μ ≤ ∫ x, Λ * V k x / (N * r k ^ 2) ∂μ :=
      integral_mono (hai k hk) ((hcm k hk Λ).div_const _) fun x => min_le_left _ _
    rw [integral_div, integral_const_mul] at h1
    calc N * ∫ x, a k x ∂μ ≤ N * (Λ * (∫ x, V k x ∂μ) / (N * r k ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hN.le
      _ = Λ * (∫ x, V k x ∂μ) / r k ^ 2 := by field_simp
      _ ≤ Λ * (CV * l * r k ^ 3) / r k ^ 2 := by gcongr; exact hVi k hk
      _ = Λ * CV * (l * r k) := by field_simp
  have hgu8 : ∀ k ∈ Finset.range K, N * ∫ x, gu k x ∂μ ≤ Λ * CV * (l * r k + l ^ 2) := by
    intro k hk
    have hr := hr0 k
    have e1 : ∫ x, gu k x ∂μ = Λ * (r k + l) * (∫ x, V k x ∂μ) / (N * r k ^ 3) := by
      simp only [hgu]; rw [integral_div, integral_const_mul]
    rw [e1]
    calc N * (Λ * (r k + l) * (∫ x, V k x ∂μ) / (N * r k ^ 3)) =
        Λ * (r k + l) * (∫ x, V k x ∂μ) / r k ^ 3 := by field_simp
      _ ≤ Λ * (r k + l) * (CV * l * r k ^ 3) / r k ^ 3 := by gcongr; exact hVi k hk
      _ = Λ * CV * (l * r k + l ^ 2) := by field_simp
  have hhu8 : ∀ k ∈ Finset.range K, N * ∫ x, hu k x ∂μ ≤ Λ * CV * l := by
    intro k hk
    have hr := hr0 k
    have e1 : ∫ x, hu k x ∂μ = Λ * (∫ x, V k x ∂μ) / (N * r k ^ 3) := by
      simp only [hhu]; rw [integral_div, integral_const_mul]
    rw [e1]
    calc N * (Λ * (∫ x, V k x ∂μ) / (N * r k ^ 3)) = Λ * (∫ x, V k x ∂μ) / r k ^ 3 := by
          field_simp
      _ ≤ Λ * (CV * l * r k ^ 3) / r k ^ 3 := by gcongr; exact hVi k hk
      _ = Λ * CV * l := by field_simp
  set Q : Phase → ℝ := fun x => ∑ k ∈ Finset.range K, (a k x + b k x) with hQ
  set G : Phase → ℝ := fun x => ∑ k ∈ Finset.range K, (gu k x + b k x) with hG
  have hQ0 : ∀ x, 0 ≤ Q x := fun x =>
    Finset.sum_nonneg fun k _ => add_nonneg (ha0 k x) (hb0 k x)
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    Finset.sum_nonneg fun k _ => add_nonneg (hgu0 k x) (hb0 k x)
  have hQi : Integrable Q μ :=
    integrable_finsetSum _ fun k hk => (hai k hk).add (integrable_const _)
  have hGi : Integrable G μ :=
    integrable_finsetSum _ fun k hk => (hgui k hk).add (integrable_const _)
  obtain ⟨c1, c2⟩ := rows_core μ K N l τ Lg Λ (Λ * CV) (Λ * CV) r a gu b b Q G hN hl hlτ hτ1 hK hLg
    (fun k _ => hr0 k) hr4 hrs hΛ (by positivity) (by positivity) ha0 hai ha7
    (fun k hk x => min_le_right _ _) hgu0 hgui hgu8 hb0 (fun k _ x => le_of_eq (by simp [hb]))
    hb0 (fun k _ x => le_of_eq (by simp [hb])) hQ0 (fun x => le_rfl) hG0 (fun x => le_rfl)
  refine ⟨?_, ?_, ?_⟩
  · exact rowg_lintegral_le (fun x => add_nonneg (hQ0 x) (hG0 x)) (hQi.add hGi) hN c1
  · have hQ2 : Integrable (fun x => Q x ^ 2) μ := by
      have hQm := hQi.aestronglyMeasurable
      have hbd : ∀ x, Q x ≤ ∑ k ∈ Finset.range K, (Λ / (N * r k) + Λ * l * r k / N) := fun x =>
        Finset.sum_le_sum fun k _ => add_le_add (min_le_right _ _) le_rfl
      refine Integrable.of_bound (hQm.pow 2)
        ((∑ k ∈ Finset.range K, (Λ / (N * r k) + Λ * l * r k / N)) ^ 2)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hQ0 x) (hbd x) 2
    have := rowg_lintegral_le (μ := μ) (F := fun x => Q x ^ 2) (fun x => sq_nonneg _) hQ2
      (pow_pos hN 2) c2
    exact this
  · have hHi : Integrable (fun x => ∑ k ∈ Finset.range K, (hu k x + b k x)) μ :=
      integrable_finsetSum _ fun k hk => (hhui k hk).add (integrable_const _)
    refine rowg_lintegral_le (fun x => Finset.sum_nonneg fun k _ =>
      add_nonneg (hhu0 k x) (hb0 k x)) hHi hN ?_
    rw [integral_finsetSum _ (f := fun k x => hu k x + b k x)
      fun k hk => (hhui k hk).add (integrable_const _), Finset.mul_sum]
    have h1 : ∀ k ∈ Finset.range K, N * ∫ x, (hu k x + b k x) ∂μ ≤ Λ * CV * l + Λ * l * r k := by
      intro k hk
      rw [integral_add (hhui k hk) (integrable_const _), integral_const, mul_add]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      have := hhu8 k hk
      have e : N * (Λ * l * r k / N) = Λ * l * r k := by field_simp
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    have h2 : (K : ℝ) * (Λ * CV * l) ≤ 5 * Lg * (Λ * CV * l) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    have h3 : Λ * l * ∑ k ∈ Finset.range K, r k ≤ Λ * l * 8 :=
      mul_le_mul_of_nonneg_left (hrs.trans (by linarith)) (by positivity)
    nlinarith

/-- **The row bounds from the shell structure** (generic form of `eq:rowg`): if `P = ∑_k P_k`,
`B = ∑_k B_k` with the per-shell bounds of `rowg_shell_facts` (constant `Λ`, visit times `V_k`,
symmetric, measurable, `∫ V_k(z, ·) dμ ≤ C_V l r_k³`), `P, B` jointly continuous and the gradients
jointly measurable, then the three row bounds hold with the constants of `rowg_core`.  The
gradients are bounded by the local Lipschitz constants (`norm_gradient_le_of_lip`, on the ball of
radius `r_0/2 ≤ r_k/2`). -/
theorem rowg_generic (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℕ) {N l τ Λ CV Lg : ℝ}
    (r : ℕ → ℝ) (V : ℕ → Phase → Phase → ℝ) (P B : Phase → Phase → ℝ)
    (Pk Bk : ℕ → Phase → Phase → ℝ) (hN : 0 < N) (hl : 0 < l) (hlτ : l ≤ τ) (hτ1 : τ ≤ 1)
    (hK : (K : ℝ) ≤ 5 * Lg) (hLg : 1 ≤ Lg) (hΛ : 0 ≤ Λ) (hCV : 0 ≤ CV)
    (hr0 : ∀ k, 0 < r k) (hrm : ∀ k, r 0 ≤ r k) (hr4 : ∀ k ∈ Finset.range K, r k ≤ 4 * τ)
    (hrs : ∑ k ∈ Finset.range K, r k ≤ 8 * τ)
    (hV0 : ∀ k z z', 0 ≤ V k z z') (hVl : ∀ k z z', V k z z' ≤ l)
    (hVs : ∀ k z z', V k z z' = V k z' z)
    (hVm : ∀ k ∈ Finset.range K, ∀ z, Measurable (V k z))
    (hVi : ∀ k ∈ Finset.range K, ∀ z, ∫⁻ z', ENNReal.ofReal (V k z z') ∂μ ≤
      ENNReal.ofReal (CV * l * r k ^ 3))
    (hPc : Continuous fun p : Phase × Phase => P p.1 p.2)
    (hBc : Continuous fun p : Phase × Phase => B p.1 p.2)
    (hgm : Measurable fun p : Phase × Phase => gradV P p.1 p.2)
    (hhm : Measurable fun p : Phase × Phase => gradX P p.1 p.2)
    (hPs : ∀ z z', P z z' = ∑ k ∈ Finset.range K, Pk k z z')
    (hBs : ∀ z z', B z z' = ∑ k ∈ Finset.range K, Bk k z z')
    (hcap : ∀ k ∈ Finset.range K, ∀ z z', |Pk k z z'| + l * |Bk k z z'| ≤
      min (Λ * V k z z' / (N * r k ^ 2)) (Λ / (N * r k)) + Λ * l * r k / N)
    (hv : ∀ k ∈ Finset.range K, ∀ z z', ∀ v : Pos, ‖v - z.2‖ < r k / 2 →
      |Pk k (z.1, v) z' - Pk k z z'| ≤
        (Λ * (r k + l) * V k z z' / (N * r k ^ 3) + Λ * l * r k / N) * ‖v - z.2‖)
    (hx : ∀ k ∈ Finset.range K, ∀ z z', ∀ x : Pos, ‖x - z.1‖ < r k / 2 →
      |Pk k (x, z.2) z' - Pk k z z'| ≤
        (Λ * V k z z' / (N * r k ^ 3) + Λ * l * r k / N) * ‖x - z.1‖) :
    ENNReal.ofReal N * rowNormQ 1 μ (fun z z' => |P z z'| + l * |B z z'| + ‖gradV P z z'‖) ≤
        ENNReal.ofReal (16 * (Λ + Λ * CV + Λ * CV) * Lg * (l * τ)) ∧
      ENNReal.ofReal N * rowNormQ 1 μ (fun z z' => ‖gradX P z z'‖) ≤
        ENNReal.ofReal (Λ * l * (5 * CV * Lg + 8)) ∧
      ENNReal.ofReal N ^ 2 * rowNormQ 2 μ (fun z z' => |P z z'| + l * |B z z'|) ^ 2 ≤
        ENNReal.ofReal (50 * (Λ * (Λ * CV) + 16 * Λ ^ 2) * Lg ^ 2 * l) := by
  have hVi' : ∀ z, ∀ k ∈ Finset.range K, ∫ z', V k z z' ∂μ ≤ CV * l * r k ^ 3 := by
    intro z k hk
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z' => hV0 k z z')
      (hVm k hk z).aestronglyMeasurable]
    have h0 : 0 ≤ CV * l * r k ^ 3 := by have := hr0 k; positivity
    calc (∫⁻ z', ENNReal.ofReal (V k z z') ∂μ).toReal ≤
        (ENNReal.ofReal (CV * l * r k ^ 3)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hVi k hk z)
      _ = CV * l * r k ^ 3 := ENNReal.toReal_ofReal h0
  have core := fun z => rowg_core μ K r (fun k => V k z) hN hl hlτ hτ1 hK hLg hΛ hCV hr0 hr4
    hrs (fun k x => hV0 k z x) (fun k x => hVl k z x) (fun k hk => hVm k hk z) (hVi' z)
  -- pointwise majorants
  have hsumPB : ∀ z z', |P z z'| + l * |B z z'| ≤ ∑ k ∈ Finset.range K,
      (min (Λ * V k z z' / (N * r k ^ 2)) (Λ / (N * r k)) + Λ * l * r k / N) := by
    intro z z'
    rw [hPs, hBs]
    calc |∑ k ∈ Finset.range K, Pk k z z'| + l * |∑ k ∈ Finset.range K, Bk k z z'| ≤
        ∑ k ∈ Finset.range K, |Pk k z z'| + l * ∑ k ∈ Finset.range K, |Bk k z z'| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _)
            (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hl.le)
      _ = ∑ k ∈ Finset.range K, (|Pk k z z'| + l * |Bk k z z'|) := by
          rw [Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := Finset.sum_le_sum fun k hk => hcap k hk z z'
  have hgrad : ∀ z z', ‖gradV P z z'‖ ≤ ∑ k ∈ Finset.range K,
      (Λ * (r k + l) * V k z z' / (N * r k ^ 3) + Λ * l * r k / N) := by
    intro z z'
    have hc0 : ∀ k, 0 ≤ Λ * (r k + l) * V k z z' / (N * r k ^ 3) + Λ * l * r k / N := fun k => by
      have := hr0 k; have := hV0 k z z'; positivity
    refine norm_gradient_le_of_lip (Finset.sum_nonneg fun k _ => hc0 k) ?_
    filter_upwards [Metric.ball_mem_nhds z.2 (half_pos (hr0 0))] with v hv'
    rw [Metric.mem_ball, dist_eq_norm] at hv'
    have e1 : P (z.1, v) z' - P (z.1, z.2) z' =
        ∑ k ∈ Finset.range K, (Pk k (z.1, v) z' - Pk k z z') := by
      rw [hPs (z.1, v), hPs (z.1, z.2), Finset.sum_sub_distrib]
    rw [Real.norm_eq_abs, e1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => hv k hk z z' v ?_)
    linarith [hrm k]
  have hgradX : ∀ z z', ‖gradX P z z'‖ ≤ ∑ k ∈ Finset.range K,
      (Λ * V k z z' / (N * r k ^ 3) + Λ * l * r k / N) := by
    intro z z'
    have hc0 : ∀ k, 0 ≤ Λ * V k z z' / (N * r k ^ 3) + Λ * l * r k / N := fun k => by
      have := hr0 k; have := hV0 k z z'; positivity
    refine norm_gradient_le_of_lip (Finset.sum_nonneg fun k _ => hc0 k) ?_
    filter_upwards [Metric.ball_mem_nhds z.1 (half_pos (hr0 0))] with x hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have e1 : P (x, z.2) z' - P (z.1, z.2) z' =
        ∑ k ∈ Finset.range K, (Pk k (x, z.2) z' - Pk k z z') := by
      rw [hPs (x, z.2), hPs (z.1, z.2), Finset.sum_sub_distrib]
    rw [Real.norm_eq_abs, e1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => hx k hk z z' x ?_)
    linarith [hrm k]
  -- measurability of the slices
  have hP1 : ∀ z, Continuous fun z' => P z z' := fun z =>
    hPc.comp (continuous_const.prodMk continuous_id)
  have hP2 : ∀ z', Continuous fun z => P z z' := fun z' =>
    hPc.comp (continuous_id.prodMk continuous_const)
  have hB1 : ∀ z, Continuous fun z' => B z z' := fun z =>
    hBc.comp (continuous_const.prodMk continuous_id)
  have hB2 : ∀ z', Continuous fun z => B z z' := fun z' =>
    hBc.comp (continuous_id.prodMk continuous_const)
  have hg1 : ∀ z, Measurable fun z' => gradV P z z' := fun z =>
    hgm.comp (measurable_const.prodMk measurable_id)
  have hg2 : ∀ z', Measurable fun z => gradV P z z' := fun z' =>
    hgm.comp (measurable_id.prodMk measurable_const)
  have hh1 : ∀ z, Measurable fun z' => gradX P z z' := fun z =>
    hhm.comp (measurable_const.prodMk measurable_id)
  have hh2 : ∀ z', Measurable fun z => gradX P z z' := fun z' =>
    hhm.comp (measurable_id.prodMk measurable_const)
  have hsymV : ∀ z z', ∀ F : ℝ → ℕ → ℝ, ∑ k ∈ Finset.range K, F (V k z z') k =
      ∑ k ∈ Finset.range K, F (V k z' z) k := fun z z' F =>
    Finset.sum_congr rfl fun k _ => by rw [hVs k z z']
  have hN' : (N : ℝ) ≠ 0 := hN.ne'
  refine ⟨?_, ?_, ?_⟩
  · -- first estimate
    have hrow := rowNormQ_one_le_maj (μ := μ)
      (F := fun z z' => |P z z'| + l * |B z z'| + ‖gradV P z z'‖)
      (M := fun z z' => ∑ k ∈ Finset.range K,
        (min (Λ * V k z z' / (N * r k ^ 2)) (Λ / (N * r k)) + Λ * l * r k / N) +
        ∑ k ∈ Finset.range K, (Λ * (r k + l) * V k z z' / (N * r k ^ 3) + Λ * l * r k / N))
      (fun z => (((hP1 z).abs.add (continuous_const.mul (hB1 z).abs)).measurable.add
        (hg1 z).norm).aestronglyMeasurable)
      (fun z' => (((hP2 z').abs.add (continuous_const.mul (hB2 z').abs)).measurable.add
        (hg2 z').norm).aestronglyMeasurable)
      (fun z z' => by
        rw [abs_of_nonneg (by positivity)]
        exact add_le_add (hsumPB z z') (hgrad z z'))
      (fun z z' => by
        rw [hsymV z z' fun v k => min (Λ * v / (N * r k ^ 2)) (Λ / (N * r k)) + Λ * l * r k / N,
          hsymV z z' fun v k => Λ * (r k + l) * v / (N * r k ^ 3) + Λ * l * r k / N])
      (fun z => (core z).1)
    calc ENNReal.ofReal N * rowNormQ 1 μ _ ≤ ENNReal.ofReal N *
        ENNReal.ofReal (16 * (Λ + Λ * CV + Λ * CV) * Lg * (l * τ) / N) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hN.le]; congr 1; field_simp
  · -- second estimate
    have hrow := rowNormQ_one_le_maj (μ := μ) (F := fun z z' => ‖gradX P z z'‖)
      (M := fun z z' => ∑ k ∈ Finset.range K, (Λ * V k z z' / (N * r k ^ 3) + Λ * l * r k / N))
      (fun z => (hh1 z).norm.aestronglyMeasurable) (fun z' => (hh2 z').norm.aestronglyMeasurable)
      (fun z z' => by rw [abs_of_nonneg (norm_nonneg _)]; exact hgradX z z')
      (fun z z' => hsymV z z' fun v k => Λ * v / (N * r k ^ 3) + Λ * l * r k / N)
      (fun z => (core z).2.2)
    calc ENNReal.ofReal N * rowNormQ 1 μ _ ≤ ENNReal.ofReal N *
        ENNReal.ofReal (Λ * l * (5 * CV * Lg + 8) / N) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hN.le]; congr 1; field_simp
  · -- third estimate
    have hrow := rowNormQ_two_sq_le_maj (μ := μ) (F := fun z z' => |P z z'| + l * |B z z'|)
      (M := fun z z' => ∑ k ∈ Finset.range K,
        (min (Λ * V k z z' / (N * r k ^ 2)) (Λ / (N * r k)) + Λ * l * r k / N))
      (fun z => ((hP1 z).abs.add (continuous_const.mul (hB1 z).abs)).measurable.aestronglyMeasurable)
      (fun z' =>
        ((hP2 z').abs.add (continuous_const.mul (hB2 z').abs)).measurable.aestronglyMeasurable)
      (fun z z' => by rw [abs_of_nonneg (by positivity)]; exact hsumPB z z')
      (fun z z' => hsymV z z' fun v k => min (Λ * v / (N * r k ^ 2)) (Λ / (N * r k)) +
        Λ * l * r k / N)
      (fun z => (core z).2.1)
    calc ENNReal.ofReal N ^ 2 * rowNormQ 2 μ _ ^ 2 ≤ ENNReal.ofReal N ^ 2 *
        ENNReal.ofReal (50 * (Λ * (Λ * CV) + 16 * Λ ^ 2) * Lg ^ 2 * l / N ^ 2) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_pow hN.le, ← ENNReal.ofReal_mul (by positivity)]; congr 1
        field_simp

/-- Constant bookkeeping for `rowg_rows`: `Lq = L^{σ/4}`, `Lh = L^{σ/2}`, `Lf = L^σ`,
`lg = log N` with `log² N ≤ C_log L^{σ/2}`. -/
theorem rowg_const_arith {C₁ CV Clog Lq Lh Lf lg l τ : ℝ} (hC₁ : 0 ≤ C₁) (hCV : 0 ≤ CV)
    (hClog : 0 < Clog) (hLq : 1 ≤ Lq) (hqq : Lq * Lq = Lh) (hqh : Lq * Lh ≤ Lf)
    (hhh : Lh * Lh = Lf) (hlg : 1 ≤ lg) (hlg2 : lg ^ 2 ≤ Clog * Lh) (hl : 0 < l)
    (hlτ : l ≤ τ) :
    16 * (C₁ * Lq + C₁ * Lq * CV + C₁ * Lq * CV) * lg * (l * τ) ≤
        66 * (C₁ + 1) ^ 2 * (CV + 16) * Clog * Lf * (l * τ) ∧
      C₁ * Lq * l * (5 * CV * lg + 8) ≤ 66 * (C₁ + 1) ^ 2 * (CV + 16) * Clog * Lf * l ∧
      50 * (C₁ * Lq * (C₁ * Lq * CV) + 16 * (C₁ * Lq) ^ 2) * lg ^ 2 * l ≤
        66 * (C₁ + 1) ^ 2 * (CV + 16) * Clog * Lf * l := by
  have hLq0 : 0 ≤ Lq := by linarith
  have hlτ0 : 0 ≤ l * τ := mul_nonneg hl.le (by linarith)
  have hlg1 : lg ≤ lg ^ 2 := by nlinarith
  have hX : Lq * lg ≤ Clog * Lf := by
    calc Lq * lg ≤ Lq * (Clog * Lh) := mul_le_mul_of_nonneg_left (hlg1.trans hlg2) hLq0
      _ = Clog * (Lq * Lh) := by ring
      _ ≤ Clog * Lf := mul_le_mul_of_nonneg_left hqh hClog.le
  have hY : Lq ≤ Clog * Lf := le_trans (by nlinarith) hX
  have hZ : Lq ^ 2 * lg ^ 2 ≤ Clog * Lf := by
    calc Lq ^ 2 * lg ^ 2 = Lh * lg ^ 2 := by rw [← hqq]; ring
      _ ≤ Lh * (Clog * Lh) := mul_le_mul_of_nonneg_left hlg2 (by nlinarith)
      _ = Clog * Lf := by rw [← hhh]; ring
  have hC1 : C₁ ≤ (C₁ + 1) ^ 2 := by nlinarith
  have hC2 : C₁ ^ 2 ≤ (C₁ + 1) ^ 2 := by nlinarith
  have hA0 : 0 ≤ Clog * Lf := le_trans hLq0 hY
  refine ⟨?_, ?_, ?_⟩
  · have hc : 16 * C₁ * (1 + 2 * CV) ≤ 66 * (C₁ + 1) ^ 2 * (CV + 16) := by
      have : 16 * C₁ * (1 + 2 * CV) ≤ 16 * (C₁ + 1) ^ 2 * (2 * (CV + 16)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      nlinarith [sq_nonneg (C₁ + 1)]
    calc 16 * (C₁ * Lq + C₁ * Lq * CV + C₁ * Lq * CV) * lg * (l * τ) =
        16 * C₁ * (1 + 2 * CV) * (Lq * lg) * (l * τ) := by ring
      _ ≤ 16 * C₁ * (1 + 2 * CV) * (Clog * Lf) * (l * τ) := by gcongr
      _ ≤ 66 * (C₁ + 1) ^ 2 * (CV + 16) * (Clog * Lf) * (l * τ) := by gcongr
      _ = _ := by ring
  · have hc : C₁ * (5 * CV + 8) ≤ 66 * (C₁ + 1) ^ 2 * (CV + 16) := by
      have : C₁ * (5 * CV + 8) ≤ (C₁ + 1) ^ 2 * (5 * (CV + 16)) :=
        mul_le_mul hC1 (by linarith) (by positivity) (by positivity)
      nlinarith [sq_nonneg (C₁ + 1)]
    calc C₁ * Lq * l * (5 * CV * lg + 8) = C₁ * l * (5 * CV * (Lq * lg) + 8 * Lq) := by ring
      _ ≤ C₁ * l * (5 * CV * (Clog * Lf) + 8 * (Clog * Lf)) := by gcongr
      _ = C₁ * (5 * CV + 8) * (Clog * Lf) * l := by ring
      _ ≤ 66 * (C₁ + 1) ^ 2 * (CV + 16) * (Clog * Lf) * l := by gcongr
      _ = _ := by ring
  · have hc : 50 * C₁ ^ 2 * (CV + 16) ≤ 66 * (C₁ + 1) ^ 2 * (CV + 16) := by
      have : 0 ≤ CV + 16 := by linarith
      nlinarith
    calc 50 * (C₁ * Lq * (C₁ * Lq * CV) + 16 * (C₁ * Lq) ^ 2) * lg ^ 2 * l =
        50 * C₁ ^ 2 * (CV + 16) * (Lq ^ 2 * lg ^ 2) * l := by ring
      _ ≤ 50 * C₁ ^ 2 * (CV + 16) * (Clog * Lf) * l := by gcongr
      _ ≤ 66 * (C₁ + 1) ^ 2 * (CV + 16) * (Clog * Lf) * l := by gcongr
      _ = _ := by ring

/-! ### Leaves -/

/-- **Joint continuity of the primitives, measurability of the gradients**: for `0 ≤ l < 1` and
`t ∈ [0, T]`, `(z, z') ↦ P^l(z, z')` and `(z, z') ↦ B^l(z, z')` are continuous and
`(z, z') ↦ g^l(z, z')`, `(z, z') ↦ h^l(z, z')` are measurable (needed since in Mathlib `eLpNorm` of a
non-measurable function is `∞`).  From `PairEnv.measAux_continuous_primPB_clamp` and
`PairEnv.measAux_measurable_gP_hP` at the time `t = clampT T t`. -/
theorem rowg_continuous {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
    Continuous (fun p : Phase × Phase => e.primP N l t p.1 p.2) ∧
      Continuous (fun p : Phase × Phase => e.primB N l t p.1 p.2) ∧
      Measurable (fun p : Phase × Phase => e.gP N l t p.1 p.2) ∧
      Measurable (fun p : Phase × Phase => e.hP N l t p.1 p.2) := by
  intro e
  obtain ⟨h1, h2⟩ := PairEnv.measAux_continuous_primPB_clamp hD hS e rfl hl0 hl1
  obtain ⟨h3, h4⟩ := PairEnv.measAux_measurable_gP_hP e h1
  have hc : Continuous fun p : Phase × Phase => ((t, p.1, p.2) : ℝ × Phase × Phase) := by
    fun_prop
  have hct : clampT T t = t := clampT_of_mem ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h1.comp hc
    simpa only [Function.comp_def, hct] using this
  · have := h2.comp hc
    simpa only [Function.comp_def, hct] using this
  · have := h3.comp hc.measurable
    simpa only [Function.comp_def, hct] using this
  · have := h4.comp hc.measurable
    simpa only [Function.comp_def, hct] using this

/-- **Per-shell majorants** (assembled from `rowgS_linear`, `rowgS_visit`, `rowgS_lip` of
`RowgShell` and `cap_P_long`, `cap_centre_long`, with the sum of the constants): with `Λ = C L^σ`, `r = r_k`, `V = V_k(z, z')`:
linearity `P^l = ∑_k P^l_k`, `B^l = ∑_k B^l_k` (`shellKernelLong_sum`, `UQ_finset_sum`,
`capAux_intervalIntegrable_Ukernel`);
`|P^l_k| + l |B^l_k| ≤ min(Λ V/(N r²), Λ/(N r)) + Λ l r/N` (the uncentred part is
`≤ N⁻¹ 2 Λ A_Q r⁻² V` twice by `norm_intervalIntegral_le_indicator` — `h` vanishes off the visits —
and `≤ Λ/(N r)` by `capsP_gen`; the centring part by `capCentre_gen`, `capAux_centring`);
for `|v - z.2| < r/2`: `|P^l_k((x, v), z') - P^l_k(z, z')| ≤ (Λ (r + l) V/(N r³) + Λ l r/N) |v - z.2|`
and for `|x - z.1| < r/2`: `|P^l_k((x, v), z') - P^l_k(z, z')| ≤ (Λ V/(N r³) + Λ l r/N) |x - z.1|`
(`capsDiff_gen` with `W ≤ 2Λ`, `pathAt_sub_le_gen`, `shellKernelLong_lipschitz`;
`capCentreDiff_gen`, `capAux_projSecond_lip`), as in `cap_grad_long`, `cap_centre_grad_long`. -/
theorem rowg_shell_facts : PairDet fun N σ C e t => 0 ≤ C ∧
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) → ∀ z z' : Phase,
      (e.primP N l t z z' = ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
        e.ctx.primPQ (e.shellKernelLong N k) N l t z z') ∧
      (e.primB N l t z z' = ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
        e.ctx.primBQ (e.shellKernelLong N k) N l t z z') ∧
      ∀ k ≤ shellCountLong e.β e.κ N,
        (|e.ctx.primPQ (e.shellKernelLong N k) N l t z z'| +
            l * |e.ctx.primBQ (e.shellKernelLong N k) N l t z z'| ≤
          min (C * lScale N ^ σ * e.shellVisit N k l t z z' / (N * shellScaleLong e.β N k ^ 2))
              (C * lScale N ^ σ / (N * shellScaleLong e.β N k)) +
            C * lScale N ^ σ * l * shellScaleLong e.β N k / N) ∧
        (∀ v : Pos, ‖v - z.2‖ < shellScaleLong e.β N k / 2 →
          |e.ctx.primPQ (e.shellKernelLong N k) N l t (z.1, v) z' -
              e.ctx.primPQ (e.shellKernelLong N k) N l t z z'| ≤
            (C * lScale N ^ σ * (shellScaleLong e.β N k + l) * e.shellVisit N k l t z z' /
                (N * shellScaleLong e.β N k ^ 3) +
              C * lScale N ^ σ * l * shellScaleLong e.β N k / N) * ‖v - z.2‖) ∧
        (∀ x : Pos, ‖x - z.1‖ < shellScaleLong e.β N k / 2 →
          |e.ctx.primPQ (e.shellKernelLong N k) N l t (x, z.2) z' -
              e.ctx.primPQ (e.shellKernelLong N k) N l t z z'| ≤
            (C * lScale N ^ σ * e.shellVisit N k l t z z' / (N * shellScaleLong e.β N k ^ 3) +
              C * lScale N ^ σ * l * shellScaleLong e.β N k / N) * ‖x - z.1‖) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨_, N₁, h₁⟩ := rowgS_linear ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₂, N₂, h₂⟩ := cap_P_long ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₃, N₃, h₃⟩ := cap_centre_long ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₄, N₄, h₄⟩ := rowgS_visit ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₅, N₅, h₅⟩ := rowgS_lip ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  set C := |C₂| + |C₃| + |C₄| + |C₅| with hC
  have hC2 : C₂ ≤ C := by
    have := le_abs_self C₂; have := abs_nonneg C₃; have := abs_nonneg C₄
    have := abs_nonneg C₅; linarith
  have hC2' : |C₂| ≤ C := by
    have := abs_nonneg C₃; have := abs_nonneg C₄; have := abs_nonneg C₅; linarith
  have hC3 : C₃ ≤ C := by
    have := le_abs_self C₃; have := abs_nonneg C₂; have := abs_nonneg C₄
    have := abs_nonneg C₅; linarith
  have hC4 : C₄ ≤ C := by
    have := le_abs_self C₄; have := abs_nonneg C₂; have := abs_nonneg C₃
    have := abs_nonneg C₅; linarith
  have hC5 : C₅ ≤ C := by
    have := le_abs_self C₅; have := abs_nonneg C₂; have := abs_nonneg C₃
    have := abs_nonneg C₄; linarith
  refine ⟨C, max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ 2), ?_⟩
  intro f φ N Kε ob hS hN t ht
  have hN₁ : N₁ ≤ N := by omega
  have hN₂ : N₂ ≤ N := by omega
  have hN₃ : N₃ ≤ N := by omega
  have hN₄ : N₄ ≤ N := by omega
  have hN₅ : N₅ ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  refine ⟨by positivity, fun l hl z z' => ?_⟩
  obtain ⟨hP, hB⟩ := h₁ f φ N Kε ob hS hN₁ t ht l hl z z'
  refine ⟨hP, hB, fun k hk => ?_⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hl0, -, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hr0 := shellScaleLong_pos β hN1 k
  have hLσ := capAux_lScale_rpow_nonneg N σ
  have hV0 : 0 ≤ e.shellVisit N k l t z z' := (e.shellVisit_bounds N k hl0.le t z z').1
  have hVeq : visitTimeR e.ctx (3 * shellScaleLong β N k) l t z z' = e.shellVisit N k l t z z' :=
    rfl
  have a5 := h₅ f φ N Kε ob hS hN₅ t ht l hl k hk z z'
  refine ⟨?_, fun v hv => ?_, fun x hx => ?_⟩
  · have a2 := h₂ f φ N Kε ob hS hN₂ t ht l hl k hk z z'
    have a3 := h₃ f φ N Kε ob hS hN₃ t ht l hl k hk z z'
    have a4 := h₄ f φ N Kε ob hS hN₄ t ht l hl k hk z z'
    set Pk := e.ctx.primPQ (e.shellKernelLong N k) N l t z z' with hPk
    set Bk := e.ctx.primBQ (e.shellKernelLong N k) N l t z z' with hBk
    set Pu := e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z' with hPu
    set Bu := e.ctx.primBUncQ (e.shellKernelLong N k) N l t z z' with hBu
    set r := shellScaleLong β N k with hr
    set V := e.shellVisit N k l t z z' with hV
    have tri : |Pk| + l * |Bk| ≤ (|Pu| + l * |Bu|) + (|Pk - Pu| + l * |Bk - Bu|) := by
      have h1 : |Pk| ≤ |Pu| + |Pk - Pu| := by
        have := abs_sub_abs_le_abs_sub Pk Pu; linarith
      have h2 : |Bk| ≤ |Bu| + |Bk - Bu| := by
        have := abs_sub_abs_le_abs_sub Bk Bu; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hl0.le
      linarith
    have hU1 : |Pu| + l * |Bu| ≤ C * lScale N ^ σ * V / (N * r ^ 2) := by
      refine a4.trans ?_
      gcongr
      exact le_of_eq hVeq
    have hU2 : |Pu| + l * |Bu| ≤ C * lScale N ^ σ / (N * r) := by
      refine a2.trans ?_
      have hA := one_le_angleBr (z.2 - z'.2)
      calc C₂ * lScale N ^ σ / (N * r * angleBr (z.2 - z'.2))
          ≤ |C₂| * lScale N ^ σ / (N * r * angleBr (z.2 - z'.2)) := by
            gcongr
            exact le_abs_self C₂
        _ ≤ |C₂| * lScale N ^ σ / (N * r) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (le_mul_of_one_le_right (by positivity) hA)
        _ ≤ C * lScale N ^ σ / (N * r) := by gcongr
    have hcen : |Pk - Pu| + l * |Bk - Bu| ≤ C * lScale N ^ σ * l * r / N := by
      refine a3.trans ?_
      gcongr
    exact tri.trans (add_le_add (le_min hU1 hU2) hcen)
  · refine (a5.1 v hv).trans ?_
    gcongr
    exact le_of_eq hVeq
  · refine (a5.2 x hx).trans ?_
    gcongr
    exact le_of_eq hVeq

/-- **`L¹` norm of the visit time** : `z' ↦ V_k(z, z')` is measurable and
`∫ V_k(z, ·) dμ_t ≤ C l r_k³`.  Informal proof: `V_k(z, z') = ∫_0^l 1{|x_s(z) - x_s(z')| ≤ 3r} ds`
with a jointly measurable (closed) set (`IsVlasovCharacteristic.continuous`), so measurable in `z'`
(`measurable_measure_prodMk_left`); Tonelli (`lintegral_lintegral_swap`) and
`μ_t{z' : |x_s(z') - a| ≤ 3r} ≤ K M (3r)³` (`path_ball_mass_gen`, `g_τ = g_0 ∘ φ_{0,τ}`). -/
theorem rowg_visit_L1 : PairDet fun N _ C e t =>
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) → ∀ k ≤ shellCountLong e.β e.κ N,
      ∀ z : Phase, Measurable (fun z' => e.shellVisit N k l t z z') ∧
        ∫⁻ z', ENNReal.ofReal (e.shellVisit N k l t z z') ∂(e.mu t) ≤
          ENNReal.ofReal (C * l * shellScaleLong e.β N k ^ 3) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD _ _
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨K, hK0, hset⟩ := bjR_setting ω T β c κ W n fin ϕ Cg hLD χ
  refine ⟨27 * K, 1, ?_⟩
  intro f φ N Kε ob hS hN t ht l hl k _ z
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  obtain ⟨hprob, hφc, hball⟩ := hset f φ hLS N hS.two_le t ht
  obtain ⟨hl0, hlτ, hτ1⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN hl
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hμ : IsProbabilityMeasure (e.mu t) := hprob
  set ρ : ℝ := 3 * shellScaleLong β N k with hρ
  have hρ0 : 0 ≤ ρ := by have := shellScaleLong_pos β hN k; positivity
  have hrel : Continuous fun p : Phase × ℝ => e.ctx.relPos t p.2 z p.1 := by
    have h1 : Continuous fun p : Phase × ℝ => φ (t + p.2) t z :=
      hφc.comp (by fun_prop : Continuous fun p : Phase × ℝ => ((t + p.2, t, z) : ℝ × ℝ × Phase))
    have h2 : Continuous fun p : Phase × ℝ => φ (t + p.2) t p.1 :=
      hφc.comp (by fun_prop : Continuous fun p : Phase × ℝ => ((t + p.2, t, p.1) : ℝ × ℝ × Phase))
    exact (continuous_fst.comp h1).sub (continuous_fst.comp h2)
  set S : Set (Phase × ℝ) := {p | ‖e.ctx.relPos t p.2 z p.1‖ ≤ ρ ∧ p.2 ∈ Set.Ioc 0 l} with hSdef
  have hSm : MeasurableSet S :=
    (isClosed_le hrel.norm continuous_const).measurableSet.inter
      (measurable_snd measurableSet_Ioc)
  have hsec : ∀ z', e.shellVisit N k l t z z' = (volume (Prod.mk z' ⁻¹' S)).toReal :=
    fun z' => rfl
  have hfin : ∀ z', volume (Prod.mk z' ⁻¹' S) ≤ ENNReal.ofReal l := fun z' =>
    (measure_mono (show Prod.mk z' ⁻¹' S ⊆ Set.Ioc 0 l from fun s hs => hs.2)).trans
      (by rw [Real.volume_Ioc, sub_zero])
  refine ⟨?_, ?_⟩
  · rw [show (fun z' => e.shellVisit N k l t z z') =
      fun z' => (volume (Prod.mk z' ⁻¹' S)).toReal from funext hsec]
    exact (measurable_measure_prodMk_left hSm).ennreal_toReal
  · calc ∫⁻ z', ENNReal.ofReal (e.shellVisit N k l t z z') ∂(e.mu t)
        = ∫⁻ z', volume (Prod.mk z' ⁻¹' S) ∂(e.mu t) := by
          refine lintegral_congr fun z' => ?_
          rw [hsec, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfin z'))]
      _ = ((e.mu t).prod volume) S := (Measure.prod_apply hSm).symm
      _ = ∫⁻ s, (e.mu t) ((fun z' => (z', s)) ⁻¹' S) ∂volume := Measure.prod_apply_symm hSm
      _ ≤ ∫⁻ s, (Set.Ioc 0 l).indicator (fun _ => ENNReal.ofReal (K * ρ ^ 3)) s ∂volume := by
          refine lintegral_mono fun s => ?_
          by_cases hs : s ∈ Set.Ioc 0 l
          · rw [Set.indicator_of_mem hs]
            have hs1 : |s| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
            exact le_trans (measure_mono fun z' hz' => hz'.1) (hball s hs1 z ρ hρ0)
          · rw [Set.indicator_of_notMem hs]
            have : (fun z' => (z', s)) ⁻¹' S = ∅ := by
              ext z'
              simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
              exact fun h => hs h.2
            rw [this, measure_empty]
      _ = ENNReal.ofReal (K * ρ ^ 3) * volume (Set.Ioc (0 : ℝ) l) :=
          lintegral_indicator_const measurableSet_Ioc _
      _ = ENNReal.ofReal (27 * K * l * shellScaleLong β N k ^ 3) := by
          rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [hρ]; ring

/-! ### Assembly -/

/-- **`eq:rowg`, all three estimates** (rev3 L1143-1151; B.4.4): `rowg_generic` with
`Λ = C₁ L^{σ/4}` (`rowg_shell_facts` at `σ/4`), `C_V = |C₂|` (`rowg_visit_L1`), `Lg = log N`
(`≥ 1` for `N ≥ 3`, number of shells `≤ 5 log N`, `log² N ≼ L^{σ/2}` by `log_sq_le_lScale`),
`∑_k r_k ≤ 8τ`, and the continuity/measurability of `rowg_continuous` (`τ < 1`). -/
theorem rowg_rows : PairDet fun N σ C e t =>
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      ENNReal.ofReal N * rowNormQ 1 (e.mu t) (fun z z' =>
        |e.primP N l t z z'| + l * |e.primB N l t z z'| + ‖e.gP N l t z z'‖) ≤
          ENNReal.ofReal (C * lScale N ^ σ * (l * tauLong e.β e.κ N)) ∧
      ENNReal.ofReal N * rowNormQ 1 (e.mu t) (fun z z' => ‖e.hP N l t z z'‖) ≤
          ENNReal.ofReal (C * lScale N ^ σ * l) ∧
      ENNReal.ofReal (N : ℝ) ^ 2 * rowNormQ 2 (e.mu t) (fun z z' =>
        |e.primP N l t z z'| + l * |e.primB N l t z z'|) ^ 2 ≤
          ENNReal.ofReal (C * lScale N ^ σ * l) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := rowg_shell_facts ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 4) (by positivity)
  obtain ⟨C₂, N₂, h₂⟩ := rowg_visit_L1 ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 4) (by positivity)
  obtain ⟨Clog, hClog0, hClog⟩ := log_sq_le_lScale (σ := σ / 2) (by positivity)
  obtain ⟨_, _, _, _, Cs, hfacts⟩ := capEnv_facts hD
  have hβ := hD.β_mem
  have hκ := hD.κ_mem
  refine ⟨66 * (|C₁| + 1) ^ 2 * (|C₂| + 16) * Clog, max (max N₁ N₂) 3, ?_⟩
  intro f φ N Kε ob hS hN t ht l hl
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  obtain ⟨-, -, -, -, -, hprob, -, -, -⟩ := hfacts f φ N Kε ob hS
  obtain ⟨hl0, hlτ, hτ1⟩ := capAux_l_facts hβ hκ.1 hN1 hl
  have hτlt : tauLong β κ N < 1 := by
    have hN1' : (1 : ℝ) < N := by linarith
    have hL : 1 < lScale N := Real.one_lt_rpow hN1' (by norm_num)
    exact Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith [gammaExp_pos hβ.1 hκ.1])
  obtain ⟨hPc, hBc, hgm, hhm⟩ := rowg_continuous hD hS hl0.le (hlτ.trans_lt hτlt) ht
  obtain ⟨hC₁, hsh⟩ := h₁ f φ N Kε ob hS hN₁ t ht
  have hv := h₂ f φ N Kε ob hS hN₂ t ht l hl
  have hlog1 : 1 ≤ Real.log N := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) hN3')
  have hK := shellCountLong_add_one_le hβ hκ.1 hN3
  have hrs := shellScaleLong_sum_le hβ hκ hN1
  have hε := capAux_cutoffScale_pos β hN1
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hμ : IsProbabilityMeasure (e.mu t) := hprob t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem : ∀ k ∈ Finset.range (shellCountLong β κ N + 1), k ≤ shellCountLong β κ N :=
    fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have key := rowg_generic (e.mu t) (shellCountLong β κ N + 1) (N := (N : ℝ)) (l := l)
    (τ := tauLong β κ N) (Λ := C₁ * lScale N ^ (σ / 4)) (CV := |C₂|) (Lg := Real.log N)
    (shellScaleLong β N) (fun k => e.shellVisit N k l t) (e.primP N l t) (e.primB N l t)
    (fun k => e.ctx.primPQ (e.shellKernelLong N k) N l t)
    (fun k => e.ctx.primBQ (e.shellKernelLong N k) N l t)
    hNpos hl0 hlτ hτ1 (by push_cast; linarith) hlog1
    (mul_nonneg hC₁ (capAux_lScale_rpow_nonneg N _)) (abs_nonneg _)
    (shellScaleLong_pos β hN1)
    (fun k => by
      unfold shellScaleLong
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.zero_le k)) hε.le)
    (fun k hk => shellScaleLong_le_four_tau hβ hκ hN1 (hmem k hk)) hrs
    (fun k z z' => (e.shellVisit_bounds N k hl0.le t z z').1)
    (fun k z z' => (e.shellVisit_bounds N k hl0.le t z z').2)
    (fun k z z' => e.shellVisit_symm N k l t z z')
    (fun k hk z => (hv k (hmem k hk) z).1)
    (fun k hk z => (hv k (hmem k hk) z).2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hl0.le)
        (pow_nonneg (shellScaleLong_pos β hN1 k).le 3))))
    hPc hBc hgm hhm (fun z z' => (hsh l hl z z').1) (fun z z' => (hsh l hl z z').2.1)
    (fun k hk z z' => ((hsh l hl z z').2.2 k (hmem k hk)).1)
    (fun k hk z z' => ((hsh l hl z z').2.2 k (hmem k hk)).2.1)
    (fun k hk z z' => ((hsh l hl z z').2.2 k (hmem k hk)).2.2)
  obtain ⟨g1, g2, g3⟩ := key
  have hLpos : 0 < lScale N := lt_of_lt_of_le one_pos (lScale_one_le hN1)
  have hqq : lScale N ^ (σ / 4) * lScale N ^ (σ / 4) = lScale N ^ (σ / 2) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  have hqh : lScale N ^ (σ / 4) * lScale N ^ (σ / 2) ≤ lScale N ^ σ := by
    rw [← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le (lScale_one_le hN1) (by linarith)
  have hhh : lScale N ^ (σ / 2) * lScale N ^ (σ / 2) = lScale N ^ σ := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  obtain ⟨a1, a2, a3⟩ := rowg_const_arith (C₁ := C₁) (CV := |C₂|) (Clog := Clog)
    (Lq := lScale N ^ (σ / 4)) (Lh := lScale N ^ (σ / 2)) (Lf := lScale N ^ σ)
    (lg := Real.log N) (τ := tauLong β κ N) hC₁ (abs_nonneg _) hClog0
    (capAux_one_le_lScale_rpow hN1 (by positivity)) hqq hqh hhh hlog1 (hClog N hN1) hl0 hlτ
  rw [abs_of_nonneg hC₁]
  exact ⟨g1.trans (ENNReal.ofReal_le_ofReal a1), g2.trans (ENNReal.ofReal_le_ofReal a2),
    g3.trans (ENNReal.ofReal_le_ofReal a3)⟩

end CoulombCutoff

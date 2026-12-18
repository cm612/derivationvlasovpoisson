module

public import CoulombCutoff.Long.S3Shift.Defs
public import CoulombCutoff.Long.S2Law.Parameters
public import CoulombCutoff.Infra.Probability.BernsteinRow
public import CoulombCutoff.Long.S3Shift.BjGeneric
public import CoulombCutoff.Long.S3Shift.Projection

/-!
# Pieces of `eq:rowsB` for the enlarged rows (rev3 §3.2, L966-979; B.3.4)

The proof of `rowsBEnl_core` (`RowsBEnl.lean`): on `eq:occ`, with parameter `A`,
`max_i B⁺_i ≾ m M_1` for `B⁺ = bPairEnl` (support `|R_{-s}| ≤ 8m`). The paper's route (L966-979):

* **deterministic pair bounds** (`eq:projection`, `visit_projection_long`, and dyadic summation):
  `0 ≤ B⁺_{ik} ≤ C m M` (`AvgCtx.rbeBPairEnl_le_triv`), `B⁺_{ik} ≤ C₃ C/(N ε |u|)`, `u = v_i - v_k`
  (`rbe_pair_speed`), and `B⁺_{ik} ≠ 0 ⇒ |x_i - x_k| ≤ C₃ m (1 + |u|)` (`rbe_pair_support`);
* **fast pairs** `|u| > 1`: conditional Bernstein over the row with the union bound over `i`
  (`rbe_union_bernstein`), bound `b = C₃ C/(N ε)` and mean `N ∫ B⁺ dμ ≾ m²` (`bjR_row_one`, a = 8):
  `rbe_fast_rows`;
* **slow pairs** `|u| ≤ 1`: they need `|x_i - x_k| ≤ ρ := 2 C₃ m`; the number of such neighbours
  is `≤ 2 (N K ρ³ + A p + log N) = O_A(p)` (`rbe_close_count`, Bernstein for the indicator, the
  paper's "binomial tails since `N m³ ≪ 1`"); on `eq:occ` (`ρ < C₁ η`): `O(log N)` neighbours of
  speed `< L^{-5}`, each `≤ C m M`, and in the dyadic speed shells `r ≤ |u| < 2r`,
  `L^{-5} ≤ r ≤ 1`, `min(O_A(p), C₂(log N + 8 N η³ r³))` neighbours, each `≤ C₃ C/(N ε r)`
  (`rbe_slow_row`, deterministic);
* **exponent arithmetic** (B.2.11): `N η³ L^{-15} ≤ 1`, `M ≤ M_1`, `p ≤ N η³`,
  `p^{2/3} (N η³)^{1/3}/(N ε) ≤ m M_1` (`rbe_exponents`); the final collection of the terms
  (`rbe_row_arith`).

Also here (moved verbatim from `RowsBAux.lean`, which imports this file):
`eventually_le_lScale_rpow`, `shiftCtx_relPos_neg_continuous`, `intervalIntegrable_ite_rpow`.

Differs from the paper: the paper's "binomial tails" for the number of slow neighbours is replaced
by the conditional Bernstein bound for the indicator of `|x_i - x_k| ≤ ρ` (count `≤ 2(N K ρ³ + t)`
outside probability `e^{-t}`), which gives the same `O_A(p)` (up to `log N`); the "charging the
logarithm in `eq:occ` at the upper bound `M`" is done shell by shell (a shell with
`≤ 2 C₂ log N` members is bounded by the trivial bound, otherwise `n ≤ 16 C₂ N η³ r³`).

Main declarations: `rbe_pair_speed`, `rbe_pair_support`, `rbe_union_bernstein`, `rbe_fast_rows`,
`rbe_close_count`, `rbe_slow_row`, `rbe_exponents`, `rbe_row_arith`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-! ### Helpers (moved verbatim from `RowsBAux.lean`) -/

/-- `L^δ → ∞`: every constant is eventually below `L^δ`, `δ > 0`. -/
theorem eventually_le_lScale_rpow (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ lScale N ^ δ := by
  have h : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (δ / 42)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h.eventually_ge_atTop K)
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  rw [lScale, ← Real.rpow_mul (Nat.cast_nonneg N)]
  convert h1 using 2
  ring

/-- The relative path `s ↦ R_{-s}` of two characteristics is continuous. -/
theorem shiftCtx_relPos_neg_continuous {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (t : ℝ) (z z' : Phase) :
    Continuous fun s : ℝ => (shiftCtx ω χ g f φ).relPos t (-s) z z' := by
  have hpc : ∀ w : Phase, Continuous (fun s : ℝ => φ (t + s) t w) := fun w => by
    have : Continuous (fun r : ℝ => φ r t w) :=
      continuous_iff_continuousAt.2 fun r => (hφ.deriv t w r).continuousAt
    exact this.comp (continuous_const.add continuous_id)
  exact (continuous_fst.comp ((hpc z).comp continuous_neg)).sub
    (continuous_fst.comp ((hpc z').comp continuous_neg))

/-- The truncated kernel `s ↦ 1_{|R(s)| ≤ K} (ε + |R(s)|)^{-p}` (`p ≥ 0`, `ε > 0`) of a continuous
path is interval integrable. -/
theorem intervalIntegrable_ite_rpow {R : ℝ → Pos} (hR : Continuous R) {ε K p : ℝ} (hε : 0 < ε)
    (hp : 0 ≤ p) (a b : ℝ) :
    IntervalIntegrable (fun s => if ‖R s‖ ≤ K then (ε + ‖R s‖) ^ (-p) else 0) volume a b := by
  have hq0 : ∀ s, 0 ≤ (if ‖R s‖ ≤ K then (ε + ‖R s‖) ^ (-p) else 0) := fun s => by
    split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_rfl
  have hqb : ∀ s, (if ‖R s‖ ≤ K then (ε + ‖R s‖) ^ (-p) else 0) ≤ ε ^ (-p) := fun s => by
    split_ifs
    · exact Real.rpow_le_rpow_of_nonpos hε (by linarith [norm_nonneg (R s)]) (by linarith)
    · exact Real.rpow_nonneg hε.le _
  have hqm : Measurable fun s => if ‖R s‖ ≤ K then (ε + ‖R s‖) ^ (-p) else 0 :=
    Measurable.ite (measurableSet_le hR.measurable.norm measurable_const)
      ((measurable_const.add hR.measurable.norm).pow_const _) measurable_const
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := ε ^ (-p)) (by simp)
    hqm.aestronglyMeasurable (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hq0 s)]; exact hqb s)

/-! ### Deterministic pair bounds -/

/-- `B⁺_{ik} ≥ 0`. -/
theorem AvgCtx.rbeBPairEnl_nonneg (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (N : ℕ)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) : 0 ≤ c.bPairEnl Cb ε N m t z z' := by
  unfold AvgCtx.bPairEnl
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hm fun s _ => ?_)
  split_ifs
  · exact Real.rpow_nonneg (by positivity) _
  · exact le_rfl

/-- **Trivial pair bound** `B⁺_{ik} ≤ C m (N ε²)⁻¹ = C m M` (the integrand is `≤ ε^{-2}`). -/
theorem AvgCtx.rbeBPairEnl_le_triv (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 < ε) (N : ℕ)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) :
    c.bPairEnl Cb ε N m t z z' ≤ Cb * m * ((N : ℝ) * ε ^ 2)⁻¹ := by
  unfold AvgCtx.bPairEnl
  have hpt : ∀ s : ℝ, ‖(if ‖c.relPos t (-s) z z'‖ ≤ 8 * m then
      (ε + ‖c.relPos t (-s) z z'‖) ^ (-(2 : ℝ)) else 0)‖ ≤ (ε ^ 2)⁻¹ := by
    intro s
    have hr0 := norm_nonneg (c.relPos t (-s) z z')
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      calc (ε + ‖c.relPos t (-s) z z'‖) ^ (-(2 : ℝ)) ≤ ε ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hε (by linarith) (by norm_num)
        _ = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε.le, Real.rpow_two]
    · simp only [norm_zero]; positivity
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := m)
    (fun s _ => hpt s)
  rw [sub_zero, abs_of_nonneg hm] at hI
  calc Cb / N * ∫ s in (0 : ℝ)..m, (if ‖c.relPos t (-s) z z'‖ ≤ 8 * m then
        (ε + ‖c.relPos t (-s) z z'‖) ^ (-(2 : ℝ)) else 0)
      ≤ Cb / N * ((ε ^ 2)⁻¹ * m) :=
        mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans hI) (by positivity)
    _ = Cb * m * ((N : ℝ) * ε ^ 2)⁻¹ := by rw [mul_inv]; ring

/-- **`B⁺` is jointly measurable** in the pair of points (joint continuity of the characteristics). -/
theorem AvgCtx.rbeMeasurable_bPairEnl (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t : ℝ) {m : ℝ} (hm : 0 ≤ m)
    (Cb ε : ℝ) (N : ℕ) :
    Measurable (Function.uncurry fun z z' : Phase => c.bPairEnl Cb ε N m t z z') := by
  have hR : Continuous fun q : (Phase × Phase) × ℝ => c.relPos t (-q.2) q.1.1 q.1.2 := by
    unfold AvgCtx.relPos AvgCtx.pathAt
    have h1 : Continuous fun q : (Phase × Phase) × ℝ => c.φ (t + -q.2) t q.1.1 :=
      hφ.comp (by fun_prop : Continuous fun q : (Phase × Phase) × ℝ => (t + -q.2, t, q.1.1))
    have h2 : Continuous fun q : (Phase × Phase) × ℝ => c.φ (t + -q.2) t q.1.2 :=
      hφ.comp (by fun_prop : Continuous fun q : (Phase × Phase) × ℝ => (t + -q.2, t, q.1.2))
    exact (continuous_fst.comp h1).sub (continuous_fst.comp h2)
  have hF : StronglyMeasurable fun q : (Phase × Phase) × ℝ =>
      if ‖c.relPos t (-q.2) q.1.1 q.1.2‖ ≤ 8 * m then
        (ε + ‖c.relPos t (-q.2) q.1.1 q.1.2‖) ^ (-(2 : ℝ)) else 0 :=
    (Measurable.ite (measurableSet_le hR.measurable.norm measurable_const)
      ((measurable_const.add hR.measurable.norm).pow_const _) measurable_const).stronglyMeasurable
  have := ((stronglyMeasurable_pathIntegral hF hm).measurable).const_mul (Cb / N)
  exact this

/-- `∑_{i ≤ J} 2² r_i^{-2} K r_i ≤ 8 K/ε`, `r_i = 2^i ε`. -/
theorem rbe_dyadic_sum_two_one {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (J : ℕ) :
    ∑ i ∈ Finset.range (J + 1), 2 ^ 2 * ((2 ^ i * ε) ^ 2)⁻¹ * (K * (2 ^ i * ε)) ≤ 8 * K / ε := by
  have e : ∀ i : ℕ, 2 ^ 2 * ((2 ^ i * ε) ^ 2)⁻¹ * (K * (2 ^ i * ε)) =
      4 * K / ε * ((1 / 2 : ℝ) ^ i) := by
    intro i
    have h2 : (1 / 2 : ℝ) ^ i = ((2 : ℝ) ^ i)⁻¹ := by rw [one_div_pow, one_div]
    rw [h2]; field_simp; ring
  simp only [e]
  rw [← Finset.mul_sum]
  calc 4 * K / ε * ∑ i ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ i ≤ 4 * K / ε * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le (J + 1)) (by positivity)
    _ = 8 * K / ε := by ring

/-- `m ≤ 2 τ log² N` for `N ≥ 3` (the time window of `eq:projection` contains `[-m, m]`). -/
theorem rbe_m_le_window {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ) {N : ℕ}
    (hN : 3 ≤ N) : mLong β κ N ≤ 2 * tauLong β κ N * Real.log N ^ 2 := by
  have h1 := mLong_le_tauLong hβ hκ (N := N) (by omega)
  have h2 := one_le_log_of_three_le hN
  have hτ : 0 ≤ tauLong β κ N :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (lScale_one_le (by omega))) _).le
  have h3 : 1 ≤ Real.log N ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hτ]

/-- **Speed bound** (rev3 L966-967, "by `eq:projection` and dyadic summation"; B.3.4):
`B⁺_{ik} ≤ C₃ C/(N ε |u|)`, `u = v_i - v_k ≠ 0`.

Informal proof: write `B⁺ = (C/N) ∫_{(0,m]} 1_{|R_{-s}| ≤ 8m} (ε + |R_{-s}|)^{-2} ds`
(`AvgCtx.eNorm_bPairR_le`) and split in the dyadic layers `|R| ≤ 2^i ε`, `i ≤ J`, `2^J ε ≥ 8m`
(`lintegral_dyadicR_le`). The time spent in `|R_{-s}| ≤ ρ`, `s ∈ (0, m]`, is at most
`(C₃' + 1) ρ/|u|`: for `ρ ≤ |u|` by the duration bound of `visit_projection_long` (`C_v = 1`,
`l = m ≤ 2τ log² N`, `s ↦ -s` preserves Lebesgue measure; no visit: the set is empty), for
`ρ > |u|` since the time is at most `m ≤ 1 < ρ/|u|`. Then
`∑_i 4 (2^i ε)^{-2} K 2^i ε ≤ 8K/ε` with `K = (C₃' + 1)/|u|`. -/
theorem rbe_pair_speed :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ →
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Cb : ℝ, 0 ≤ Cb → ∀ z z' : Phase,
      0 < ‖z.2 - z'.2‖ →
      (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPairEnl Cb (cutoffScale β N) N
          (mLong β κ N) t z z' ≤
        C₃ * Cb / ((N : ℝ) * cutoffScale β N * ‖z.2 - z'.2‖) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ
  obtain ⟨C₃, N₀, H⟩ := visit_projection_long ω T β c κ W n fin ϕ Cg hD χ hχ 1 le_rfl
  set C' := |C₃| + 1 with hC'
  have hC'1 : 1 ≤ C' := by linarith [abs_nonneg C₃]
  refine ⟨8 * C', by positivity, max N₀ 3, ?_⟩
  intro f φ hsol N hN t ht Cb hCb z z' hu
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε, -, hm0, hm1⟩ := bjR_scales hD.beta_mem hD.kappa_mem (N := N) (by omega)
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set ε := cutoffScale β N with hεd
  set m := mLong β κ N with hmd
  set u := ‖z.2 - z'.2‖ with hud
  have hmτ : m ≤ 2 * tauLong β κ N * Real.log N ^ 2 := rbe_m_le_window hD.beta_mem hD.kappa_mem.1 hN3
  have hc : Continuous fun s : ℝ => cx.relPos t (-s) z z' :=
    shiftCtx_relPos_neg_continuous hsol.characteristic χ _ t z z'
  set A : ℝ → ℝ := fun s => ‖cx.relPos t (-s) z z'‖ with hA
  have hAm : Measurable A := hc.norm.measurable
  -- time spent within distance `ρ`
  have hmass : ∀ ρ : ℝ, 0 < ρ →
      (volume.restrict (Set.Ioc (0 : ℝ) m)) {s | A s ≤ ρ} ≤ ENNReal.ofReal (C' / u * ρ) := by
    intro ρ hρ
    rw [Measure.restrict_apply (measurableSet_le hAm measurable_const)]
    by_cases hρu : ρ ≤ u
    · set Sv : Set ℝ := {s : ℝ | s ∈ Set.Icc (-m) m ∧ ‖cx.relPos t s z z'‖ ≤ 1 * ρ} with hSv
      have hsub : {s | A s ≤ ρ} ∩ Set.Ioc 0 m ⊆ Neg.neg ⁻¹' Sv := by
        rintro s ⟨hs1, hs2⟩
        refine ⟨⟨by linarith [hs2.2], by linarith [hs2.1]⟩, ?_⟩
        rw [one_mul]; exact hs1
      refine (measure_mono hsub).trans ?_
      rw [Measure.measure_preimage_neg]
      by_cases hne : Sv.Nonempty
      · obtain ⟨s₀, hs₀, hv⟩ := hne
        obtain ⟨-, -, h3⟩ := H f φ hsol N hN0 t ht m hm0 hmτ ρ hρ z z' ⟨s₀, hs₀, hv⟩
        refine (h3 hρu).trans (ENNReal.ofReal_le_ofReal ?_)
        have : C₃ ≤ C' := by linarith [le_abs_self C₃]
        calc C₃ * ρ / u ≤ C' * ρ / u :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hρ.le) hu.le
          _ = C' / u * ρ := by ring
      · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact bot_le
    · push Not at hρu
      calc volume ({s | A s ≤ ρ} ∩ Set.Ioc 0 m) ≤ volume (Set.Ioc (0 : ℝ) m) :=
            measure_mono Set.inter_subset_right
        _ = ENNReal.ofReal m := by rw [Real.volume_Ioc, sub_zero]
        _ ≤ ENNReal.ofReal (C' / u * ρ) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : 1 ≤ ρ / u := by rw [le_div_iff₀ hu]; linarith
          calc m ≤ 1 := hm1
            _ ≤ C' * (ρ / u) := by nlinarith
            _ = C' / u * ρ := by ring
  -- dyadic layers
  obtain ⟨J, hJ, -, -⟩ := exists_dyadic_min hε (by positivity : (0 : ℝ) ≤ 8 * m)
  have hlint := lintegral_dyadicR_le (volume.restrict (Set.Ioc (0 : ℝ) m)) hAm
    (fun s => norm_nonneg _) hε 2 J hJ
  have hsum : ∑ i ∈ Finset.range (J + 1), ENNReal.ofReal (2 ^ 2 * ((2 ^ i * ε) ^ 2)⁻¹) *
      (volume.restrict (Set.Ioc (0 : ℝ) m)) {s | A s ≤ 2 ^ i * ε} ≤
      ENNReal.ofReal (8 * (C' / u) / ε) := by
    calc _ ≤ ∑ i ∈ Finset.range (J + 1), ENNReal.ofReal (2 ^ 2 * ((2 ^ i * ε) ^ 2)⁻¹) *
          ENNReal.ofReal (C' / u * (2 ^ i * ε)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_right (hmass _ (by positivity)) _
      _ = ENNReal.ofReal (∑ i ∈ Finset.range (J + 1),
          2 ^ 2 * ((2 ^ i * ε) ^ 2)⁻¹ * (C' / u * (2 ^ i * ε))) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
          exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (8 * (C' / u) / ε) :=
          ENNReal.ofReal_le_ofReal (rbe_dyadic_sum_two_one hε (by positivity) J)
  have hB : ‖cx.bPairEnl Cb ε N m t z z'‖ₑ ≤ ENNReal.ofReal (Cb / N) *
      ENNReal.ofReal (8 * (C' / u) / ε) :=
    (cx.eNorm_bPairR_le (a := 8) hCb hε.le N hm0.le t z z').trans
      (mul_le_mul_right (hlint.trans hsum) _)
  have hB0 := cx.rbeBPairEnl_nonneg hCb hε.le N hm0.le t z z'
  rw [Real.eNorm_eq_ofReal hB0, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hB
  refine hB.trans (le_of_eq ?_)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  field_simp

/-- **Support of `B⁺`** (rev3 L969, "a visit requires `|R_0| ≲ m`"; `eq:projection`): if
`B⁺_{ik} ≠ 0` then `|x_i - x_k| ≤ C₃ m (1 + |u|)`.

Informal proof: if `|R_{-s}| > 8m` for all `s ∈ [0, m]` the integrand vanishes on `[0, m]` and
`B⁺ = 0`; otherwise `visit_projection_long` (`C_v = 8`, `r = l = m`, visit time `-s`) gives
`|R_0| ≤ C₃ (m + m |u|)`. -/
theorem rbe_pair_support :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ →
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Cb : ℝ, ∀ z z' : Phase,
      (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPairEnl Cb (cutoffScale β N) N
          (mLong β κ N) t z z' ≠ 0 →
        ‖z.1 - z'.1‖ ≤ C₃ * mLong β κ N * (1 + ‖z.2 - z'.2‖) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ
  obtain ⟨C₃, N₀, H⟩ := visit_projection_long ω T β c κ W n fin ϕ Cg hD χ hχ 8 (by norm_num)
  refine ⟨max C₃ 1, by positivity, max N₀ 3, ?_⟩
  intro f φ hsol N hN t ht Cb z z' hB
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε, -, hm0, -⟩ := bjR_scales hD.beta_mem hD.kappa_mem (N := N) (by omega)
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set m := mLong β κ N with hmd
  have hvis : ∃ s ∈ Set.Icc (-m) m, ‖cx.relPos t s z z'‖ ≤ 8 * m := by
    by_contra hno
    push Not at hno
    apply hB
    unfold AvgCtx.bPairEnl
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_,
      intervalIntegral.integral_zero, mul_zero]
    intro s hs
    rw [Set.uIcc_of_le hm0.le] at hs
    have := hno (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp [not_le.2 this]
  have hmτ : m ≤ 2 * tauLong β κ N * Real.log N ^ 2 := rbe_m_le_window hD.beta_mem hD.kappa_mem.1 hN3
  obtain ⟨h1, -, -⟩ := H f φ hsol N hN0 t ht m hm0 hmτ m hm0 z z' hvis
  calc ‖z.1 - z'.1‖ ≤ C₃ * (m + m * ‖z.2 - z'.2‖) := h1
    _ ≤ max C₃ 1 * (m + m * ‖z.2 - z'.2‖) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = max C₃ 1 * m * (1 + ‖z.2 - z'.2‖) := by ring

/-! ### Row Bernstein with a union bound over the centre -/

/-- **Union bound over the rows** (A.I6.2 for every centre): for `0 ≤ h ≤ b` jointly measurable
with `N ∫ h(z, ·) dμ ≤ C_m` for every `z`, outside probability `e^{-s}` every row sum is
`≤ 2 (C_m + (s + log N) b)`. -/
theorem rbe_union_bernstein {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (h : α → α → ℝ) (hh : Measurable (Function.uncurry h))
    {b : ℝ} (hb : 0 < b) (h0 : ∀ z z', h z z' ∈ Set.Icc (0 : ℝ) b) {Cm : ℝ}
    (hCm : ∀ z, (N : ℝ) * ∫ z', h z z' ∂μ ≤ Cm) {s : ℝ} (hs : 0 ≤ s) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | ∃ i, 2 * (Cm + (s + Real.log N) * b) < ∑ k ∈ Finset.univ.erase i, h (Z i) (Z k)} ≤
      ENNReal.ofReal (Real.exp (-s)) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have : {Z : Fin 0 → α | ∃ i, 2 * (Cm + (s + Real.log (0 : ℕ)) * b) <
        ∑ k ∈ Finset.univ.erase i, h (Z i) (Z k)} = ∅ := by
      ext Z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, -⟩; exact i.elim0
    rw [this, measure_empty]; exact bot_le
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hsub : {Z : Fin N → α | ∃ i, 2 * (Cm + (s + Real.log N) * b) <
      ∑ k ∈ Finset.univ.erase i, h (Z i) (Z k)} ⊆ ⋃ i, {Z | 2 * (((N - 1 : ℕ) : ℝ) *
        ∫ z', h (Z i) z' ∂μ + (s + Real.log N) * b) ≤
          ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j)} := by
    rintro Z ⟨i, hi⟩
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    have hint : 0 ≤ ∫ z', h (Z i) z' ∂μ := integral_nonneg fun z' => (h0 _ _).1
    have hle : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    have : ((N - 1 : ℕ) : ℝ) * ∫ z', h (Z i) z' ∂μ ≤ Cm :=
      (mul_le_mul_of_nonneg_right hle hint).trans (hCm (Z i))
    show _ ≤ _
    linarith
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc ∑ i, Measure.pi (fun _ : Fin N => μ) {Z | 2 * (((N - 1 : ℕ) : ℝ) *
        ∫ z', h (Z i) z' ∂μ + (s + Real.log N) * b) ≤ ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j)}
      ≤ ∑ _i : Fin N, ENNReal.ofReal (Real.exp (-(s + Real.log N))) :=
        Finset.sum_le_sum fun i _ =>
          bernstein_row_conditional μ i h b hb hh h0 (s + Real.log N) (by positivity)
    _ = ENNReal.ofReal (Real.exp (-s)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log N), Real.exp_log (by positivity)]
        field_simp

/-! ### Fast pairs and close neighbours -/

/-- **Fast pairs** (rev3 L967-968, "for `|u| > 1` Bernstein gives a row bound `≾ m + p/(N m ε)` by
spatial integration"): outside probability `e^{-s}`, for every `i`,
`∑_{k ≠ i, |u_{ik}| > 1} B⁺_{ik} ≤ C_f (L^σ m² + (s + log N)/(N ε))`.

Informal proof: `rbe_union_bernstein` for `h = 1_{|u| > 1} B⁺`, with `0 ≤ h ≤ b = C₃ C/(N ε)`
(`rbe_pair_speed`), joint measurability (`AvgCtx.rbeMeasurable_bPairEnl`), and the mean
`N ∫ h(z, ·) dμ_t ≤ N ∫ (B⁺ + J⁺)(z, ·) dμ_t ≤ C_σ L^σ m²` (`bjR_row_one` with `a = 8`). -/
theorem rbe_fast_rows :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ : ℝ, 0 < σ → ∃ Cf : ℝ, 0 ≤ Cf ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s : ℝ, 0 ≤ s →
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z : Config N | ∃ i, Cf * (lScale N ^ σ * mLong β κ N ^ 2 +
            (s + Real.log N) / ((N : ℝ) * cutoffScale β N)) <
          ∑ k ∈ Finset.univ.erase i, (if 1 < ‖(Z i).2 - (Z k).2‖ then
            (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPairEnl Cb (cutoffScale β N) N
              (mLong β κ N) t (Z i) (Z k) else 0)} ≤
        ENNReal.ofReal (Real.exp (-s)) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨C₃, hC₃, N₁, Hs⟩ := rbe_pair_speed ω T β c κ W n fin ϕ Cg hD χ hχ
  obtain ⟨Cσ, N₂, Hm⟩ := bjR_row_one 8 (by norm_num) ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨K, -, hset⟩ := bjR_setting ω T β c κ W n fin ϕ Cg hD χ
  set Cσ' := max Cσ 0 with hCσ'
  have hCσ'0 : 0 ≤ Cσ' := le_max_right _ _
  refine ⟨2 * max Cσ' (C₃ * Cb), by positivity, max (max N₁ N₂) 2, ?_⟩
  intro f φ hsol N hN t ht s hs
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN2' : 2 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hprob, hφc, -⟩ := hset f φ hsol N hN2' t ht
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t with hμ
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set ε := cutoffScale β N with hεd
  set m := mLong β κ N with hmd
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hε, -, hm0, -⟩ := bjR_scales hD.beta_mem hD.kappa_mem (N := N) (by omega)
  set b := C₃ * Cb / ((N : ℝ) * ε) with hbd
  have hb : 0 < b := by positivity
  set h : Phase → Phase → ℝ := fun z z' =>
    if 1 < ‖z.2 - z'.2‖ then cx.bPairEnl Cb ε N m t z z' else 0 with hhd
  have hhm : Measurable (Function.uncurry h) := by
    have hu : Measurable fun q : Phase × Phase => ‖q.1.2 - q.2.2‖ := by fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const hu)
      (cx.rbeMeasurable_bPairEnl hφc t hm0.le Cb ε N) measurable_const
  have h0 : ∀ z z', h z z' ∈ Set.Icc (0 : ℝ) b := by
    intro z z'
    simp only [hhd]
    split_ifs with hu
    · refine ⟨cx.rbeBPairEnl_nonneg hCb.le hε.le N hm0.le t z z', ?_⟩
      refine (Hs f φ hsol N hN1 t ht Cb hCb.le z z' (by linarith)).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_right (by positivity) hu.le)
    · exact ⟨le_rfl, hb.le⟩
  have hJ0 : ∀ z z', 0 ≤ cx.jPairR 8 Cb ε N m t z z' := by
    intro z z'
    unfold AvgCtx.jPairR
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hm0.le fun s _ => ?_)
    split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_rfl
  have hLs : 0 ≤ lScale N ^ σ := Real.rpow_nonneg (zero_le_one.trans (lScale_one_le (by omega))) _
  have hCm : ∀ z, (N : ℝ) * ∫ z', h z z' ∂μ ≤ Cσ' * lScale N ^ σ * m ^ 2 := by
    intro z
    have hm := Hm f φ hsol N hN2 t ht z
    have hle : ∀ z', ENNReal.ofReal (h z z') ≤
        ‖cx.bPairR 8 Cb ε N m t z z' + cx.jPairR 8 Cb ε N m t z z'‖ₑ := by
      intro z'
      have hB0 : 0 ≤ cx.bPairR 8 Cb ε N m t z z' :=
        cx.rbeBPairEnl_nonneg hCb.le hε.le N hm0.le t z z'
      rw [Real.eNorm_eq_ofReal (add_nonneg hB0 (hJ0 z z'))]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hhd]
      split_ifs
      · exact le_add_of_nonneg_right (hJ0 z z')
      · exact add_nonneg hB0 (hJ0 z z')
    have hint : ∫ z', h z z' ∂μ = (∫⁻ z', ENNReal.ofReal (h z z') ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z' => (h0 z z').1)
        ((hhm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    rw [hint, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (mul_le_mul_right (lintegral_mono hle) _).trans (hm.trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hLs) (by positivity))
  refine le_trans (measure_mono ?_) (rbe_union_bernstein μ h hhm hb h0 hCm hs)
  rintro Z ⟨i, hi⟩
  refine ⟨i, lt_of_le_of_lt ?_ hi⟩
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hq : 0 ≤ (s + Real.log N) / ((N : ℝ) * ε) := by positivity
  have e : (s + Real.log N) * b = C₃ * Cb * ((s + Real.log N) / ((N : ℝ) * ε)) := by
    rw [hbd]; ring
  rw [e]
  have hL : 0 ≤ lScale N ^ σ * m ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left Cσ' (C₃ * Cb)) hL,
    mul_le_mul_of_nonneg_right (le_max_right Cσ' (C₃ * Cb)) hq]

/-- **Close neighbours** (rev3 L969-970, "`O_A(p)` possible neighbours by binomial tails since
`N m³ ≪ 1`"): there is `K ≥ 0` such that outside probability `e^{-s}`, every `i` has at most
`2 (N K ρ³ + s + log N)` neighbours `k ≠ i` with `|x_i - x_k| ≤ ρ`.

Informal proof: `rbe_union_bernstein` for the indicator `h(z, z') = 1_{|x - x'| ≤ ρ}` (`b = 1`),
with `μ_t{z' : |x - x'| ≤ ρ} ≤ K ρ³` (`bjR_setting` at `s = 0`, `R_0 = x - x'`). -/
theorem rbe_close_count :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ K : ℝ, 0 ≤ K ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ρ : ℝ, 0 ≤ ρ → ∀ s : ℝ, 0 ≤ s →
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z : Config N | ∃ i, 2 * ((N : ℝ) * (K * ρ ^ 3) + (s + Real.log N)) <
          (((Finset.univ.erase i).filter (fun k => ‖(Z i).1 - (Z k).1‖ ≤ ρ)).card : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-s)) := by
  intro ω T β c κ W n fin ϕ Cg hD
  obtain ⟨K, hK0, hset⟩ := bjR_setting ω T β c κ W n fin ϕ Cg hD (fun _ => 0)
  refine ⟨K, hK0, fun f φ hsol N hN t ht ρ hρ s hs => ?_⟩
  obtain ⟨hprob, -, hmass⟩ := hset f φ hsol N hN t ht
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t with hμ
  set h : Phase → Phase → ℝ := fun z z' => if ‖z.1 - z'.1‖ ≤ ρ then 1 else 0 with hh
  have hhm : Measurable (Function.uncurry h) := by
    refine Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const
      measurable_const
    exact ((continuous_fst.comp continuous_fst).sub
      (continuous_fst.comp continuous_snd)).norm.measurable
  have h0 : ∀ z z', h z z' ∈ Set.Icc (0 : ℝ) 1 := fun z z' => by
    simp only [hh]; split_ifs <;> norm_num
  have hCm : ∀ z, (N : ℝ) * ∫ z', h z z' ∂μ ≤ N * (K * ρ ^ 3) := by
    intro z
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hmeas : MeasurableSet {z' : Phase | ‖z.1 - z'.1‖ ≤ ρ} :=
      measurableSet_le (by fun_prop) measurable_const
    have e : ∫ z', h z z' ∂μ = μ.real {z' | ‖z.1 - z'.1‖ ≤ ρ} := by
      rw [← integral_indicator_one hmeas]
      rfl
    have hset' : {z' : Phase | ‖z.1 - z'.1‖ ≤ ρ} = {z' | ‖(shiftCtx ω (fun _ => 0)
        (referenceDensity ϕ Cg W fin φ N) f φ).relPos t 0 z z'‖ ≤ ρ} := by
      ext z'
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        AvgCtx.relPos_zero_char (c := shiftCtx ω (fun _ => 0) (referenceDensity ϕ Cg W fin φ N) f φ)
          hsol.characteristic t z z']
    rw [e, measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [hset']
    exact hmass 0 (by simp) z ρ hρ
  have := rbe_union_bernstein μ h hhm one_pos h0 hCm hs
  refine le_trans (measure_mono ?_) this
  rintro Z ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have hc : ∑ k ∈ Finset.univ.erase i, h (Z i) (Z k) =
      (((Finset.univ.erase i).filter (fun k => ‖(Z i).1 - (Z k).1‖ ≤ ρ)).card : ℝ) := by
    simp only [hh, Finset.sum_boole]
  rw [hc, mul_one]; exact hi

/-! ### Slow pairs: the deterministic count on `eq:occ` -/

/-- **One speed shell** (rev3 L973-975): `n` neighbours, each contributing `≤ min(M_m, a/r)`,
with `n ≤ P` and `n ≤ C (ℓ + 8 X r³)` (`C, ℓ, X ≥ 0`, `r > 0`): the shell is
`≤ 2 C ℓ M_m + P^{2/3} (16 C X)^{1/3} a` (the logarithm charged at `M_m`, `min(P, 16 C X r³)/r ≤
P^{2/3} (16 C X)^{1/3}`). -/
theorem rbe_shell_le {n P C ℓ X r a Mm W : ℝ} (hn : 0 ≤ n) (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hX : 0 ≤ X)
    (hr : 0 < r) (ha : 0 ≤ a) (hMm : 0 ≤ Mm) (hP : n ≤ P) (hocc : n ≤ C * (ℓ + X * (2 * r) ^ 3))
    (hW1 : W ≤ n * Mm) (hW2 : W ≤ n * (a / r)) :
    W ≤ 2 * C * ℓ * Mm + P ^ (2 / 3 : ℝ) * (16 * C * X) ^ (1 / 3 : ℝ) * a := by
  have hP0 : 0 ≤ P := hn.trans hP
  have hT : 0 ≤ P ^ (2 / 3 : ℝ) * (16 * C * X) ^ (1 / 3 : ℝ) * a := by positivity
  by_cases hsmall : n ≤ 2 * C * ℓ
  · nlinarith [mul_le_mul_of_nonneg_right hsmall hMm]
  · push Not at hsmall
    have hn16 : n ≤ 16 * C * X * r ^ 3 := by nlinarith
    have hsplit : n = n ^ (2 / 3 : ℝ) * n ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add' hn (by norm_num)]; norm_num
    have h1 : n ^ (2 / 3 : ℝ) ≤ P ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hn hP (by norm_num)
    have h2 : n ^ (1 / 3 : ℝ) ≤ (16 * C * X) ^ (1 / 3 : ℝ) * r := by
      calc n ^ (1 / 3 : ℝ) ≤ (16 * C * X * r ^ 3) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hn hn16 (by norm_num)
        _ = (16 * C * X) ^ (1 / 3 : ℝ) * (r ^ 3) ^ (1 / 3 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (16 * C * X) ^ (1 / 3 : ℝ) * r := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
    have hnr : n ≤ P ^ (2 / 3 : ℝ) * (16 * C * X) ^ (1 / 3 : ℝ) * r := by
      calc n = n ^ (2 / 3 : ℝ) * n ^ (1 / 3 : ℝ) := hsplit
        _ ≤ P ^ (2 / 3 : ℝ) * ((16 * C * X) ^ (1 / 3 : ℝ) * r) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = _ := by ring
    have : W ≤ P ^ (2 / 3 : ℝ) * (16 * C * X) ^ (1 / 3 : ℝ) * a := by
      refine hW2.trans ?_
      calc n * (a / r) ≤ (P ^ (2 / 3 : ℝ) * (16 * C * X) ^ (1 / 3 : ℝ) * r) * (a / r) :=
            mul_le_mul_of_nonneg_right hnr (by positivity)
        _ = P ^ (2 / 3 : ℝ) * (16 * C * X) ^ (1 / 3 : ℝ) * a := by field_simp
    have h0 : 0 ≤ 2 * C * ℓ * Mm := by positivity
    linarith

/-- **Number of speed shells**: the least `J` with `1 < 2^{J+1} L^{-5}` has `2^J L^{-5} ≤ 1` and
`J + 1 ≤ 4 log N` (`N ≥ 3`, `L = N^{1/42}`). -/
theorem rbe_shell_count {N : ℕ} (hN : 3 ≤ N) :
    ∃ J : ℕ, 1 < 2 ^ (J + 1) * lScale N ^ (-5 : ℝ) ∧ 2 ^ J * lScale N ^ (-5 : ℝ) ≤ 1 ∧
      (J : ℝ) + 1 ≤ 4 * Real.log N := by
  classical
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1 : 1 ≤ lScale N := lScale_one_le (by omega)
  have hL0 : 0 < lScale N := by linarith
  set q := lScale N ^ (-5 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hL0 _
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hex : ∃ J : ℕ, 1 < 2 ^ (J + 1) * q := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / q) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hq0] at hn
    calc 1 < 2 ^ n * q := hn
      _ ≤ 2 ^ (n + 1) * q := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega)) hq0.le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, one_mul]; exact hq1
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at this
      rwa [Nat.sub_add_cancel hpos] at this
  · set J := Nat.find hex
    have hJ2 : 2 ^ J * q ≤ 1 := by
      rcases Nat.eq_zero_or_pos J with h0 | hpos
      · rw [h0, pow_zero, one_mul]; exact hq1
      · have := Nat.find_min hex (show J - 1 < J by omega)
        push Not at this
        rwa [Nat.sub_add_cancel hpos] at this
    have hlogL : Real.log (lScale N) = Real.log N / 42 := by
      unfold lScale; rw [Real.log_rpow (by linarith)]; ring
    have hlq : Real.log q = -5 * (Real.log N / 42) := by rw [hq, Real.log_rpow hL0, hlogL]
    have hlog : (J : ℝ) * Real.log 2 + Real.log q ≤ 0 := by
      have := Real.log_le_log (by positivity) hJ2
      rw [Real.log_one, Real.log_mul (by positivity) hq0.ne', Real.log_pow] at this
      exact this
    have hl2 := Real.log_two_gt_d9
    have hlN := one_le_log_of_three_le hN
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    rw [hlq] at hlog
    nlinarith

/-- **Slow pairs on `eq:occ`** (rev3 L969-975): for a kernel `B ≥ 0` with `B ≤ M_m`,
`B(z, z') ≤ a/|u|`, and `B(z, z') ≠ 0, |u| ≤ 1 ⇒ |x - x'| ≤ ρ < C₁ η`, if the row `i` has at most
`P` neighbours within `ρ`, then on `eq:occ`, with `C₂' = max C₂ 0`,
`∑_{k ≠ i, |u_{ik}| ≤ 1} B_{ik} ≤ C₂'(log N + N η³ L^{-15}) M_m
  + 4 log N (2 C₂' log N M_m + P^{2/3} (16 C₂' N η³)^{1/3} a)`.

Informal proof: the slow terms with `B_{ik} ≠ 0` have `|x_i - x_k| ≤ ρ < C₁ η`. Speeds
`|u| < L^{-5}`: `eq:occ` at `(x_i, v_i)` with radius `L^{-5}` counts them, each `≤ M_m`. Speeds
`L^{-5} ≤ |u| ≤ 1`: shells `r_j ≤ |u| < 2 r_j`, `r_j = 2^j L^{-5}`, `j ≤ J` with `2^J L^{-5} ≤ 1`
(`J + 1 ≤ 4 log N`, `N ≥ 3`); a shell has `n_j ≤ P` members and, by `eq:occ` with radius
`2 r_j ≤ 2`, `n_j ≤ C₂'(log N + 8 N η³ r_j³)`; each member is `≤ min(M_m, a/r_j)`. If
`n_j ≤ 2 C₂' log N` the shell is `≤ 2 C₂' log N M_m`; otherwise `n_j ≤ 16 C₂' N η³ r_j³`, so
`n_j ≤ P^{2/3} (16 C₂' N η³)^{1/3} r_j` and the shell is `≤ P^{2/3} (16 C₂' N η³)^{1/3} a`. -/
theorem rbe_slow_row {β C₁ C₂ : ℝ} {N : ℕ} (hN : 3 ≤ N) (Z : Config N)
    (hocc : OccupationCondition β C₁ C₂ Z) (B : Phase → Phase → ℝ) {ρ P a Mm : ℝ}
    (hρ : ρ < C₁ * etaScale β N) (hMm : 0 ≤ Mm) (ha : 0 ≤ a) (hP : 0 ≤ P)
    (hB0 : ∀ z z', 0 ≤ B z z') (hBt : ∀ z z', B z z' ≤ Mm)
    (hBs : ∀ z z', 0 < ‖z.2 - z'.2‖ → B z z' ≤ a / ‖z.2 - z'.2‖)
    (hBx : ∀ z z', B z z' ≠ 0 → ‖z.2 - z'.2‖ ≤ 1 → ‖z.1 - z'.1‖ ≤ ρ) (i : Fin N)
    (hcnt : (((Finset.univ.erase i).filter (fun k => ‖(Z i).1 - (Z k).1‖ ≤ ρ)).card : ℝ) ≤ P) :
    ∑ k ∈ Finset.univ.erase i, (if 1 < ‖(Z i).2 - (Z k).2‖ then 0 else B (Z i) (Z k)) ≤
      max C₂ 0 * (Real.log N + N * etaScale β N ^ 3 * lScale N ^ (-15 : ℝ)) * Mm +
        4 * Real.log N * (2 * max C₂ 0 * Real.log N * Mm +
          P ^ (2 / 3 : ℝ) * (16 * max C₂ 0 * (N * etaScale β N ^ 3)) ^ (1 / 3 : ℝ) * a) := by
  classical
  set L := lScale N with hLd
  set η := etaScale β N with hηd
  set C₂' := max C₂ 0 with hC₂'
  set ℓ := Real.log N with hℓd
  set X := (N : ℝ) * η ^ 3 with hXd
  set E := Finset.univ.erase i with hEd
  set u : Fin N → ℝ := fun k => ‖(Z i).2 - (Z k).2‖ with hud
  set b : Fin N → ℝ := fun k => B (Z i) (Z k) with hbd
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1 : 1 ≤ L := lScale_one_le (by omega)
  have hL0 : 0 < L := by linarith
  have hℓ1 : 1 ≤ ℓ := one_le_log_of_three_le hN
  have hC₂'0 : 0 ≤ C₂' := le_max_right _ _
  have hη0 : 0 ≤ η := Real.rpow_nonneg (mul_nonneg (by linarith)
    (Real.rpow_nonneg (by linarith) _)) _
  have hX0 : 0 ≤ X := by positivity
  set q := L ^ (-5 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hL0 _
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  -- `eq:occ` with `C₂' ≥ 0`, centred at `z_i`
  have hocc' : ∀ r : ℝ, q ≤ r → r ≤ 2 →
      (((Finset.univ : Finset (Fin N)).filter (fun k => ‖(Z k).1 - (Z i).1‖ < C₁ * η ∧
        ‖(Z k).2 - (Z i).2‖ < r)).card : ℝ) ≤ C₂' * (ℓ + X * r ^ 3) := by
    intro r h1 h2
    refine (hocc (Z i).1 (Z i).2 r h1 h2).trans ?_
    have : 0 ≤ ℓ + X * r ^ 3 := by
      have : 0 ≤ r := hq0.le.trans h1
      positivity
    calc C₂ * (Real.log N + N * etaScale β N ^ 3 * r ^ 3) = C₂ * (ℓ + X * r ^ 3) := rfl
      _ ≤ C₂' * (ℓ + X * r ^ 3) := mul_le_mul_of_nonneg_right (le_max_left _ _) this
  -- the relevant slow neighbours
  set D := E.filter (fun k => b k ≠ 0 ∧ u k ≤ 1) with hDd
  have hDclose : ∀ k ∈ D, ‖(Z i).1 - (Z k).1‖ ≤ ρ := fun k hk =>
    hBx _ _ (Finset.mem_filter.1 hk).2.1 (Finset.mem_filter.1 hk).2.2
  have hDocc : ∀ k ∈ D, ‖(Z k).1 - (Z i).1‖ < C₁ * η := fun k hk => by
    rw [norm_sub_rev]; exact (hDclose k hk).trans_lt hρ
  have hDcard : ∀ D' ⊆ D, (D'.card : ℝ) ≤ P := by
    intro D' hD'
    refine le_trans ?_ hcnt
    exact_mod_cast Finset.card_le_card fun k hk =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (hD' hk)).1, hDclose k (hD' hk)⟩
  have hSeq : ∑ k ∈ E, (if 1 < ‖(Z i).2 - (Z k).2‖ then 0 else B (Z i) (Z k)) =
      ∑ k ∈ D, b k := by
    rw [hDd, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : 1 < ‖(Z i).2 - (Z k).2‖
    · have : ¬ (b k ≠ 0 ∧ u k ≤ 1) := fun h => (not_le.2 h1) h.2
      simp [h1, this]
    · by_cases hb : B (Z i) (Z k) = 0
      · simp [h1, hb, hbd]
      · have : b k ≠ 0 ∧ u k ≤ 1 := ⟨hb, not_lt.1 h1⟩
        simp [h1, this, hbd]
  have hS0 : ∀ k, 0 ≤ b k := fun k => hB0 _ _
  rw [hSeq, ← Finset.sum_filter_add_sum_filter_not D (fun k => u k < q)]
  -- slowest neighbours
  have hpart0 : ∑ k ∈ D.filter (fun k => u k < q), b k ≤ C₂' * (ℓ + X * L ^ (-15 : ℝ)) * Mm := by
    have hcard : ((D.filter (fun k => u k < q)).card : ℝ) ≤ C₂' * (ℓ + X * L ^ (-15 : ℝ)) := by
      have hq3 : q ^ 3 = L ^ (-15 : ℝ) := by
        rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
      rw [← hq3]
      refine le_trans ?_ (hocc' q le_rfl (by linarith))
      exact_mod_cast Finset.card_le_card fun k hk => by
        obtain ⟨hkD, hkq⟩ := Finset.mem_filter.1 hk
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hDocc k hkD, ?_⟩
        rw [norm_sub_rev]; exact hkq
    calc ∑ k ∈ D.filter (fun k => u k < q), b k ≤ (D.filter (fun k => u k < q)).card • Mm :=
          Finset.sum_le_card_nsmul _ _ _ fun k _ => hBt _ _
      _ = ((D.filter (fun k => u k < q)).card : ℝ) * Mm := nsmul_eq_mul _ _
      _ ≤ C₂' * (ℓ + X * L ^ (-15 : ℝ)) * Mm := mul_le_mul_of_nonneg_right hcard hMm
  -- the speed shells
  obtain ⟨J, hJ1, hJ2, hJlog⟩ := rbe_shell_count hN
  set D₁ := D.filter (fun k => ¬ u k < q) with hD₁d
  have hexk : ∀ k ∈ D₁, ∃ j : ℕ, u k < 2 ^ (j + 1) * q := fun k hk =>
    ⟨J, lt_of_le_of_lt (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2.2 hJ1⟩
  set g : Fin N → ℕ := fun k => if h : ∃ j : ℕ, u k < 2 ^ (j + 1) * q then Nat.find h else 0
    with hgd
  have hg : ∀ k ∈ D₁, g k ≤ J ∧ 2 ^ g k * q ≤ u k ∧ u k < 2 ^ (g k + 1) * q := by
    intro k hk
    have hex := hexk k hk
    have hgk : g k = Nat.find hex := by simp [hgd, hex]
    have hku1 : u k ≤ 1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2.2
    have hkq : q ≤ u k := not_lt.1 (Finset.mem_filter.1 hk).2
    rw [hgk]
    refine ⟨Nat.find_min' hex (lt_of_le_of_lt hku1 hJ1), ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, one_mul]; exact hkq
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push Not at this
      rwa [Nat.sub_add_cancel hpos] at this
  have hfib := Finset.sum_fiberwise_of_maps_to (s := D₁) (t := Finset.range (J + 1)) (g := g)
    (fun k hk => Finset.mem_range.2 (Nat.lt_succ_of_le (hg k hk).1)) b
  set T := 2 * C₂' * ℓ * Mm + P ^ (2 / 3 : ℝ) * (16 * C₂' * X) ^ (1 / 3 : ℝ) * a with hTd
  have hshell : ∀ j ∈ Finset.range (J + 1), ∑ k ∈ D₁.filter (fun k => g k = j), b k ≤ T := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    set Sh := D₁.filter (fun k => g k = j) with hShd
    set r := 2 ^ j * q with hrd
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := by
      calc r = 2 ^ j * q := rfl
        _ ≤ 2 ^ J * q := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hjJ) hq0.le
        _ ≤ 1 := hJ2
    have hmem : ∀ k ∈ Sh, k ∈ D ∧ r ≤ u k ∧ u k < 2 * r := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      obtain ⟨-, hlo, hhi⟩ := hg k hk1
      rw [hk2] at hlo hhi
      refine ⟨(Finset.mem_filter.1 hk1).1, hlo, ?_⟩
      rw [hrd, pow_succ] at *; linarith
    have hn0 : (0 : ℝ) ≤ Sh.card := Nat.cast_nonneg _
    refine rbe_shell_le hn0 hC₂'0 (by linarith) hX0 hr0 ha hMm (hDcard Sh fun k hk => (hmem k hk).1) ?_ ?_ ?_
    · refine le_trans ?_ (hocc' (2 * r) ?_ (by linarith))
      · exact_mod_cast Finset.card_le_card fun k hk => by
          obtain ⟨hkD, -, hku⟩ := hmem k hk
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hDocc k hkD, ?_⟩
          rw [norm_sub_rev]; exact hku
      · calc q ≤ r := le_mul_of_one_le_left hq0.le (one_le_pow₀ (by norm_num))
          _ ≤ 2 * r := by linarith
    · calc ∑ k ∈ Sh, b k ≤ Sh.card • Mm := Finset.sum_le_card_nsmul _ _ _ fun k _ => hBt _ _
        _ = (Sh.card : ℝ) * Mm := nsmul_eq_mul _ _
    · calc ∑ k ∈ Sh, b k ≤ Sh.card • (a / r) := Finset.sum_le_card_nsmul _ _ _ fun k hk => by
            obtain ⟨-, hru, -⟩ := hmem k hk
            have hu0 : 0 < u k := hr0.trans_le hru
            exact (hBs _ _ hu0).trans (div_le_div_of_nonneg_left ha hr0 hru)
        _ = (Sh.card : ℝ) * (a / r) := nsmul_eq_mul _ _
  have hT0 : 0 ≤ T := by positivity
  have hpart1 : ∑ k ∈ D₁, b k ≤ 4 * ℓ * T := by
    rw [← hfib]
    calc ∑ j ∈ Finset.range (J + 1), ∑ k ∈ D₁.filter (fun k => g k = j), b k
        ≤ ∑ _j ∈ Finset.range (J + 1), T := Finset.sum_le_sum hshell
      _ = ((J : ℝ) + 1) * T := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 4 * ℓ * T := mul_le_mul_of_nonneg_right hJlog hT0
  have e15 : (N : ℝ) * etaScale β N ^ 3 * lScale N ^ (-15 : ℝ) = X * L ^ (-15 : ℝ) := rfl
  rw [e15]
  exact add_le_add hpart0 hpart1

/-! ### Exponent arithmetic and the final collection -/

/-- The exponent inequality of the slow pairs (rev3 L976-978): with `y = 42β - 21`,
`2a/3 + e + 3y/2 - 17.5 ≤ max(a_*, 2y)` (in the form `2a/3 + 63β - 49 + e`); a finite case check
on the maxima `a_0`, `e_0` (margin `≈ 1`). -/
theorem rbe_exponent_ineq {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) :
    2 * aExp β κ / 3 + 63 * β - 49 + eExp β κ ≤ max (aStar β) (2 * yExp β) := by
  obtain ⟨h1, h2⟩ := hβ
  obtain ⟨k1, k2⟩ := hκ
  have ha : aExp β κ = max ((42 + 4 * yExp β) / 11) ((29 * yExp β - 21) / 10) + 10 * κ := rfl
  have he : eExp β κ =
      max (21 - 3 * ((42 + 4 * yExp β) / 11) / 2) ((21 + 3 * yExp β) / 2) + 12 * κ := rfl
  have hm : max (aStar β) (2 * yExp β) = max ((42 + 4 * yExp β) / 11) (2 * yExp β) := rfl
  have hy : yExp β = 42 * β - 21 := rfl
  rw [ha, he, hm]
  have l1 := le_max_left ((42 + 4 * yExp β) / 11) (2 * yExp β)
  have l2 := le_max_right ((42 + 4 * yExp β) / 11) (2 * yExp β)
  rcases max_choice ((42 + 4 * yExp β) / 11) ((29 * yExp β - 21) / 10) with c1 | c1 <;>
  rcases max_choice (21 - 3 * ((42 + 4 * yExp β) / 11) / 2) ((21 + 3 * yExp β) / 2) with c2 | c2 <;>
  · have l3 := le_max_left ((42 + 4 * yExp β) / 11) ((29 * yExp β - 21) / 10)
    have l4 := le_max_right ((42 + 4 * yExp β) / 11) ((29 * yExp β - 21) / 10)
    rw [c1, c2]
    rw [c1] at l3 l4
    linarith

/-- **Exponent arithmetic of `eq:rowsB`** (rev3 L975-979, B.2.11): for `N ≥ 1`,
`N η³ L^{-15} ≤ 1`, `M ≤ M_1`, `1 ≤ M_1`, `1 ≤ p ≤ N η³` and
`p^{2/3} (N η³)^{1/3}/(N ε) ≤ m M_1`.

Informal proof: all are powers of `L`; with `y = 42β - 21`: `N η³ = L^{10.5 + 1.5y}`,
`N ε = L^{21 - y}`, `M = L^{2y}`; the exponents are `1.5y - 4.5 ≤ 0` (`y ≤ 2.52`),
`2y ≤ max(a_*, 2y)`, `0 ≤ a ≤ 5.2082 ≤ 10.5`, and `2a/3 + e + 3y/2 - 17.5 ≤ max(a_*, 2y)` (the
paper: "below `3.12` for `y ≤ 7/3` and below `4.04` otherwise"); a finite case check on the maxima as
in `largecost_exponents`, then `largecost_logs`. -/
theorem rbe_exponents {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * etaScale β N ^ 3 * lScale N ^ (-15 : ℝ) ≤ 1 ∧
      MLong β N ≤ M1Long β N ∧ 1 ≤ M1Long β N ∧ 1 ≤ pLong β κ N ∧
      pLong β κ N ≤ (N : ℝ) * etaScale β N ^ 3 ∧
      pLong β κ N ^ (2 / 3 : ℝ) * ((N : ℝ) * etaScale β N ^ 3) ^ (1 / 3 : ℝ) /
          ((N : ℝ) * cutoffScale β N) ≤ mLong β κ N * M1Long β N := by
  obtain ⟨hx, hx1, hlN, hlε, hlη, hlM, hlp, -, hlm, hlM1, -⟩ := largecost_logs β κ hN
  have H := largecost_exponents hβ hκ
  dsimp only at H
  obtain ⟨-, -, -, -, -, -, -, -, -, ha52⟩ := H
  have hE := rbe_exponent_ineq hβ hκ
  set ℓ := Real.log (lScale N) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hx1
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hεp : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
  have hηp : 0 < etaScale β N := Real.rpow_pos_of_pos (mul_pos hNp hεp) _
  have hMp : 0 < MLong β N := by unfold MLong; positivity
  have hpp : 0 < pLong β κ N := Real.rpow_pos_of_pos hx _
  have hmp : 0 < mLong β κ N := Real.rpow_pos_of_pos hx _
  have hM1p : 0 < M1Long β N := Real.rpow_pos_of_pos hx _
  have hX : 0 < (N : ℝ) * etaScale β N ^ 3 := by positivity
  have S : ∀ (A B : ℝ), 0 < A → 0 < B → Real.log A ≤ Real.log B → A ≤ B :=
    fun A B hA hB h => (Real.log_le_log_iff hA hB).1 h
  have hlX : Real.log ((N : ℝ) * etaScale β N ^ 3) = (63 * β - 21) * ℓ := by
    rw [Real.log_mul hNp.ne' (by positivity), Real.log_pow, hlN, hlη]; push_cast; ring
  have hy0 : 0 ≤ yExp β := by unfold yExp; linarith [hβ.1]
  have haS : 0 < aStar β := by unfold aStar; linarith
  have ha0 : 0 ≤ aExp β κ := by
    unfold aExp aZero; linarith [le_max_left (aStar β) ((29 * yExp β - 21) / 10), hκ.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hL : 0 < lScale N ^ (-15 : ℝ) := Real.rpow_pos_of_pos hx _
    refine S _ _ (by positivity) one_pos ?_
    rw [Real.log_mul hX.ne' hL.ne', hlX, Real.log_rpow hx, Real.log_one]
    nlinarith [hβ.2]
  · refine S _ _ hMp hM1p ?_
    rw [hlM, hlM1]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ0
  · exact Real.one_le_rpow hx1 (le_max_of_le_left haS.le)
  · exact Real.one_le_rpow hx1 ha0
  · refine S _ _ hpp hX ?_
    rw [hlp, hlX]
    exact mul_le_mul_of_nonneg_right (by linarith [hβ.1]) hℓ0
  · have hp23 : 0 < pLong β κ N ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hpp _
    have hX13 : 0 < ((N : ℝ) * etaScale β N ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hX _
    refine S _ _ (by positivity) (by positivity) ?_
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hp23.ne' hX13.ne',
      Real.log_rpow hpp, Real.log_rpow hX, hlp, hlX, Real.log_mul hNp.ne' hεp.ne', hlN, hlε,
      Real.log_mul hmp.ne' hM1p.ne', hlm, hlM1]
    have : (2 * aExp β κ / 3 + 63 * β - 49 + eExp β κ) * ℓ ≤
        max (aStar β) (2 * yExp β) * ℓ := mul_le_mul_of_nonneg_right hE hℓ0
    nlinarith

/-- **Collecting the terms** (rev3 L975-979): with `ℓ = log N ≥ 1`, `ℓ² ≤ C_l L^σ`,
`1 ≤ L^σ`, `0 ≤ m ≤ 1`, `0 ≤ M ≤ M_1`, `1 ≤ M_1`, `1 ≤ p ≤ X = N η³`, `Y = N ε > 0`,
`p^{2/3} X^{1/3}/Y ≤ m M_1`, a fast part `F ≤ C_f (L^σ m² + (s + ℓ)/Y)` with `s = A p + log 2`,
a count `0 ≤ P ≤ 2 (K₈ + s + ℓ)` and a slow part
`S ≤ C₂'(ℓ + X L^{-15}) C m M + 4 ℓ (2 C₂' ℓ C m M + P^{2/3} (16 C₂' X)^{1/3} C₃ C/Y)` with
`X L^{-15} ≤ 1`: `F + S ≤ C_σ L^σ m M_1` with `C_σ` independent of `N`. -/
theorem rbe_row_arith {Cf C₂ Cb C₃ K₈ A Cl Lσ ℓ L15 m M M₁ p X Y F S P : ℝ}
    (hCf : 0 ≤ Cf) (hC₂ : 0 ≤ C₂) (hCb : 0 ≤ Cb) (hC₃ : 0 ≤ C₃) (hK₈ : 0 ≤ K₈) (hA : 0 ≤ A)
    (hℓ : 1 ≤ ℓ) (hℓ2 : ℓ ^ 2 ≤ Cl * Lσ) (hLσ : 1 ≤ Lσ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hM0 : 0 ≤ M) (hMM : M ≤ M₁) (hM₁ : 1 ≤ M₁) (hp : 1 ≤ p) (hpX : p ≤ X) (hY : 0 < Y)
    (hQ : p ^ (2 / 3 : ℝ) * X ^ (1 / 3 : ℝ) / Y ≤ m * M₁) (hL15 : X * L15 ≤ 1)
    (hF : F ≤ Cf * (Lσ * m ^ 2 + (A * p + Real.log 2 + ℓ) / Y))
    (hP0 : 0 ≤ P) (hP : P ≤ 2 * (K₈ + (A * p + Real.log 2 + ℓ)))
    (hS : S ≤ C₂ * (ℓ + X * L15) * (Cb * m * M) + 4 * ℓ * (2 * C₂ * ℓ * (Cb * m * M) +
      P ^ (2 / 3 : ℝ) * (16 * C₂ * X) ^ (1 / 3 : ℝ) * (C₃ * Cb / Y))) :
    F + S ≤ (Cf * (A + 2 + Cl) + 10 * C₂ * Cb * Cl +
      8 * (K₈ + A + 2) * Cl * (16 * C₂) ^ (1 / 3 : ℝ) * C₃ * Cb) * Lσ * (m * M₁) := by
  have hp0 : 0 < p := by linarith
  have hX0 : 0 < X := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hmM₁ : 0 ≤ m * M₁ := by positivity
  have hℓℓ : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hCl0 : 0 ≤ Cl := by nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  -- the slow-pair scale dominates `p / Y`
  have hpQ : p / Y ≤ p ^ (2 / 3 : ℝ) * X ^ (1 / 3 : ℝ) / Y := by
    apply div_le_div_of_nonneg_right _ hY.le
    have e : p = p ^ (2 / 3 : ℝ) * p ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hp0]; norm_num
    calc p = p ^ (2 / 3 : ℝ) * p ^ (1 / 3 : ℝ) := e
      _ ≤ p ^ (2 / 3 : ℝ) * X ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp0.le hpX (by norm_num)) (by positivity)
  have hpY : p / Y ≤ m * M₁ := hpQ.trans hQ
  -- the fast part
  have hF' : F ≤ Cf * (A + 2 + Cl) * Lσ * (m * M₁) := by
    have h1 : Lσ * m ^ 2 ≤ Lσ * (m * M₁) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have h2 : (A * p + Real.log 2 + ℓ) / Y ≤ (A + 1 + ℓ) * (m * M₁) := by
      calc (A * p + Real.log 2 + ℓ) / Y ≤ (A + 1 + ℓ) * (p / Y) := by
            rw [mul_div_assoc']
            apply div_le_div_of_nonneg_right _ hY.le
            nlinarith
        _ ≤ (A + 1 + ℓ) * (m * M₁) := mul_le_mul_of_nonneg_left hpY (by linarith)
    have h3 : Lσ + (A + 1 + ℓ) ≤ (A + 2 + Cl) * Lσ := by nlinarith
    calc F ≤ Cf * (Lσ * m ^ 2 + (A * p + Real.log 2 + ℓ) / Y) := hF
      _ ≤ Cf * (Lσ * (m * M₁) + (A + 1 + ℓ) * (m * M₁)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCf
      _ = Cf * (Lσ + (A + 1 + ℓ)) * (m * M₁) := by ring
      _ ≤ Cf * ((A + 2 + Cl) * Lσ) * (m * M₁) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCf) hmM₁
      _ = _ := by ring
  -- the slow part
  have hMM' : Cb * m * M ≤ Cb * (m * M₁) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMM hm0) hCb
  have hCbmM0 : 0 ≤ Cb * m * M := by positivity
  have s1 : C₂ * (ℓ + X * L15) * (Cb * m * M) ≤ 2 * C₂ * Cb * Cl * Lσ * (m * M₁) := by
    have h : ℓ + X * L15 ≤ 2 * (Cl * Lσ) := by linarith
    calc C₂ * (ℓ + X * L15) * (Cb * m * M) ≤ C₂ * (2 * (Cl * Lσ)) * (Cb * (m * M₁)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h hC₂) hMM' hCbmM0 (by positivity)
      _ = _ := by ring
  have s2 : 4 * ℓ * (2 * C₂ * ℓ * (Cb * m * M)) ≤ 8 * C₂ * Cb * Cl * Lσ * (m * M₁) := by
    calc 4 * ℓ * (2 * C₂ * ℓ * (Cb * m * M)) = 8 * C₂ * ℓ ^ 2 * (Cb * m * M) := by ring
      _ ≤ 8 * C₂ * (Cl * Lσ) * (Cb * (m * M₁)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hℓ2 (by positivity)) hMM' hCbmM0 (by positivity)
      _ = _ := by ring
  have s3 : 4 * ℓ * (P ^ (2 / 3 : ℝ) * (16 * C₂ * X) ^ (1 / 3 : ℝ) * (C₃ * Cb / Y)) ≤
      8 * (K₈ + A + 2) * Cl * (16 * C₂) ^ (1 / 3 : ℝ) * C₃ * Cb * Lσ * (m * M₁) := by
    set G := 2 * (K₈ + A + 1 + ℓ) with hG
    have hG1 : 1 ≤ G := by rw [hG]; linarith
    have hPG : P ≤ G * p := by
      rw [hG]; nlinarith [mul_nonneg hK₈ (sub_nonneg.2 hp), mul_nonneg hℓ0 (sub_nonneg.2 hp)]
    have hP23 : P ^ (2 / 3 : ℝ) ≤ G * p ^ (2 / 3 : ℝ) := by
      calc P ^ (2 / 3 : ℝ) ≤ (G * p) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hP0 hPG (by norm_num)
        _ = G ^ (2 / 3 : ℝ) * p ^ (2 / 3 : ℝ) := Real.mul_rpow (by linarith) hp0.le
        _ ≤ G * p ^ (2 / 3 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc G ^ (2 / 3 : ℝ) ≤ G ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num)
              _ = G := Real.rpow_one G
    have h16 : (16 * C₂ * X) ^ (1 / 3 : ℝ) = (16 * C₂) ^ (1 / 3 : ℝ) * X ^ (1 / 3 : ℝ) :=
      Real.mul_rpow (by positivity) hX0.le
    have hℓG : ℓ * G ≤ 2 * (K₈ + A + 2) * (Cl * Lσ) := by rw [hG]; nlinarith
    have hc0 : 0 ≤ (16 * C₂) ^ (1 / 3 : ℝ) * (C₃ * Cb) := by positivity
    calc 4 * ℓ * (P ^ (2 / 3 : ℝ) * (16 * C₂ * X) ^ (1 / 3 : ℝ) * (C₃ * Cb / Y))
        ≤ 4 * ℓ * ((G * p ^ (2 / 3 : ℝ)) * (16 * C₂ * X) ^ (1 / 3 : ℝ) * (C₃ * Cb / Y)) := by
          gcongr
      _ = 4 * (ℓ * G) * ((16 * C₂) ^ (1 / 3 : ℝ) * (C₃ * Cb)) *
            (p ^ (2 / 3 : ℝ) * X ^ (1 / 3 : ℝ) / Y) := by rw [h16]; ring
      _ ≤ 4 * (2 * (K₈ + A + 2) * (Cl * Lσ)) * ((16 * C₂) ^ (1 / 3 : ℝ) * (C₃ * Cb)) *
            (m * M₁) := by
          gcongr
      _ = _ := by ring
  calc F + S ≤ Cf * (A + 2 + Cl) * Lσ * (m * M₁) +
        (C₂ * (ℓ + X * L15) * (Cb * m * M) + 4 * ℓ * (2 * C₂ * ℓ * (Cb * m * M)) +
          4 * ℓ * (P ^ (2 / 3 : ℝ) * (16 * C₂ * X) ^ (1 / 3 : ℝ) * (C₃ * Cb / Y))) := by
        refine add_le_add hF' (hS.trans (le_of_eq ?_)); ring
    _ ≤ Cf * (A + 2 + Cl) * Lσ * (m * M₁) +
        (2 * C₂ * Cb * Cl * Lσ * (m * M₁) + 8 * C₂ * Cb * Cl * Lσ * (m * M₁) +
          8 * (K₈ + A + 2) * Cl * (16 * C₂) ^ (1 / 3 : ℝ) * C₃ * Cb * Lσ * (m * M₁)) :=
        add_le_add le_rfl (add_le_add (add_le_add s1 s2) s3)
    _ = _ := by ring

end CoulombCutoff

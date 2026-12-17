module

public import CoulombCutoff.Long.S3Shift.Defs
public import CoulombCutoff.Long.S2Law.Parameters
public import CoulombCutoff.Infra.Probability.BernsteinRow

/-!
# Auxiliary lemmas for `eq:rowsB` (rev3 §3.2, B.3.4)

Pieces of the proof of `rowsB_bound` (rev3 L962-981, R3.3.4; node B.3.4):

* `AvgCtx.bPair_le_bPlusPair`: `B_{ik} ≤ B^+_{ik}` (`(ε + r)^{-2} ≤ (ε² + r²)^{-1}`, `χ = 1` on
  `[0, 1]`), so the row bound for `B` follows from the one for `B^+`;
* `AvgCtx.jPair_le_bPair`: `J_{ik} ≤ (m/ε) B_{ik}` (`k_3 ≤ k_2/ε`; the paper: "use
  `J_i ≲ m B_i/ε` for the second estimate", L980);
* `rowsBPlus_core`: the probabilistic row bound `max_i B^+_i ≾ m M_1` on `eq:occ` with
  parameter `A` (the core of `eq:rowsB`, L967-979);
* `eventually_le_lScale_rpow`: every constant is eventually below `L^δ`.

`rowsBPlus_core` assumes `C₁ > 0` (the ball factor of `eq:occ`, positive in the paper; see the
module docstring of `RowsB.lean`).

Main declarations: `AvgCtx.bPair_le_bPlusPair`, `AvgCtx.jPair_le_bPair`, `rowsBPlus_core`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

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

/-- **`B_{ik} ≤ B^+_{ik}`** (rev3 L1006-1008, Q16; B.3.4): for a continuous relative path,
`C ≥ 0`, `ε, m > 0`. -/
theorem AvgCtx.bPair_le_bPlusPair (c : AvgCtx) (hχ : IsCutoffProfile c.χ) {Cb ε : ℝ}
    (hCb : 0 ≤ Cb) (hε : 0 < ε) (N : ℕ) {m : ℝ} (hm : 0 < m) (t : ℝ) (z z' : Phase)
    (hc : Continuous fun s : ℝ => c.relPos t (-s) z z') :
    c.bPair Cb ε N m t z z' ≤ c.bPlusPair Cb ε N m t z z' := by
  unfold AvgCtx.bPair AvgCtx.bPlusPair
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on hm.le
    (intervalIntegrable_ite_rpow hc hε (by norm_num : (0 : ℝ) ≤ 2) _ _) ?_ fun s _ => ?_
  · have hχc : Continuous c.χ := hχ.contDiff.continuous
    refine Continuous.intervalIntegrable ?_ _ _
    refine (hχc.comp (hc.norm.div_const _)).mul ?_
    exact (continuous_const.add (hc.norm.pow 2)).inv₀ fun s =>
      (add_pos_of_pos_of_nonneg (pow_pos hε 2) (sq_nonneg _)).ne'
  · set r := ‖c.relPos t (-s) z z'‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    split_ifs with h
    · rw [hχ.eq_one _ (by rw [div_le_one (by positivity)]; exact h), one_mul,
        Real.rpow_neg (by positivity), Real.rpow_two]
      exact inv_anti₀ (by positivity) (by nlinarith)
    · exact mul_nonneg (hχ.zero_le _) (inv_nonneg.2 (by positivity))

/-- **`J_{ik} ≤ (m/ε) B_{ik}`** (rev3 L980, "`J_i ≲ m B_i/ε`"; B.3.4): `k_3 ≤ k_2/ε`, for a
continuous relative path, `C ≥ 0`, `ε, m > 0`. -/
theorem AvgCtx.jPair_le_bPair (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 < ε) (N : ℕ)
    {m : ℝ} (hm : 0 < m) (t : ℝ) (z z' : Phase)
    (hc : Continuous fun s : ℝ => c.relPos t (-s) z z') :
    c.jPair Cb ε N m t z z' ≤ m / ε * c.bPair Cb ε N m t z z' := by
  unfold AvgCtx.jPair AvgCtx.bPair
  have hI : ∫ s in (0 : ℝ)..m,
      (if ‖c.relPos t (-s) z z'‖ ≤ 4 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(3 : ℝ)) else 0) ≤
      ε⁻¹ * ∫ s in (0 : ℝ)..m,
        (if ‖c.relPos t (-s) z z'‖ ≤ 4 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(2 : ℝ)) else 0) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hm.le
      (intervalIntegrable_ite_rpow hc hε (by norm_num : (0 : ℝ) ≤ 3) _ _)
      ((intervalIntegrable_ite_rpow hc hε (by norm_num : (0 : ℝ) ≤ 2) _ _).const_mul _)
      fun s _ => ?_
    set r := ‖c.relPos t (-s) z z'‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have her : 0 < ε + r := by positivity
    split_ifs
    · have e : (ε + r) ^ (-(3 : ℝ)) = (ε + r) ^ (-(2 : ℝ)) * (ε + r)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add her]; norm_num
      rw [e, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (by linarith))
        (Real.rpow_nonneg her.le _)
    · simp
  have hJ0 : 0 ≤ Cb * m / N := by positivity
  calc Cb * m / N * ∫ s in (0 : ℝ)..m,
        (if ‖c.relPos t (-s) z z'‖ ≤ 4 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(3 : ℝ)) else 0)
      ≤ Cb * m / N * (ε⁻¹ * ∫ s in (0 : ℝ)..m,
        (if ‖c.relPos t (-s) z z'‖ ≤ 4 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(2 : ℝ))
          else 0)) := mul_le_mul_of_nonneg_left hI hJ0
    _ = _ := by rw [div_eq_mul_inv m ε]; ring

/-- **Row bound for the majorant `B^+`** (rev3 L966-979, R3.3.4; B.3.4): for every `C > 0`, ball
factor `C₁ > 0` and `C₂`, every `σ > 0` and `A ≥ 1` there are `C_σ`, `N₀` such that for `N ≥ N₀`,
every solution and `t ∈ [0, T]`, outside `μ_t^{⊗N}`-(outer) probability `e^{-A p}`,
`eq:occ` (`OccupationCondition β C₁ C₂`) implies `B^+_i ≤ C_σ L^σ m M_1` for all `i`.
Informal proof (the paper's route, with "any fixed enlargement of the support": `B^+_{ik} ≤
2 B_{ik}` with support `|R| ≤ 8m`): by `eq:projection` (`visit_projection_long`) and dyadic
summation `B_{ik}/m ≲ min(M, 1/(N m ε |u|))`, `u = v_i - v_k`, and a visit requires
`|R_0| ≲ m + m|u|`. Fast pairs `|u| > 1`: conditional Bernstein (`bernstein_row_conditional`) on
the row with bound `b ≲ m/(N m ε)`, mean `≲ m` by spatial integration (`eq:two`,
`two_time_integral_long`), giving `≾ m + p/(N m ε)`. Slow pairs `|u| ≤ 1`: `|R_0| ≲ m ≤ C₁ η`
(`m ≪ η`, `N` large), so `eq:occ` applies; speeds `|u| ≤ L^{-5}`: `O(log N)` neighbours, each
`≲ m M`; dyadic speeds `r ∈ [L^{-5}, 1]`: `min(p, N η³ r³)` neighbours (binomial tails, `N m³ ≪ 1`,
for the `p`), each `≲ 1/(N ε r)`, and `min(p, N η³ r³)/r ≤ p^{2/3}(N η³)^{1/3}`; finally
`M + p^{2/3}(N η³)^{1/3}/(N m ε) ≲ M_1` by the exponent arithmetic of B.2.11
(`largecost_inequalities`). RISK: high (probabilistic row bound; conditional Bernstein over the
row, binomial tails, dyadic decomposition in the speed). -/
theorem rowsBPlus_core :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ C₁ C₂ : ℝ, 0 < C₁ → ∀ σ : ℝ, 0 < σ → ∀ A : ℝ, 1 ≤ A → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptionalAt A (pLong β κ N) N (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z : Config N | OccupationCondition β C₁ C₂ Z ∧
          ¬ ∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusRow Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤
              Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)} := by
  sorry

end CoulombCutoff

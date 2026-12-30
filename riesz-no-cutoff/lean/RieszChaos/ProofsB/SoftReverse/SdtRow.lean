module

public import RieszChaos.ProofsB.SoftReverse.SdtRowA
public import RieszChaos.ProofsB.SoftReverse.SdtVisit3

/-! # One-time row bounds `∫ E_p(X_s) dμ ≤ C` (p < 3) and `∫ E_3(X_s) dμ ≤ C (1 + ℓ)` (prefix `sdt_`)

Dyadic domination of `E_p` by `1 + Σ_k (2^k d)^{-p} 1{‖X‖ ≤ 2^{k+1} d}` with `K` scales, the one-time
mass bound `μ{‖X‖ ≤ a} ≤ M a³`, and the geometric sum over the scales. -/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- Core one-time row bound for a probability measure with a cubic mass bound. -/
lemma sdt_row_core {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → Pos) (hX : Measurable X) {p : ℝ} (hp0 : 0 < p)
    {M : ℝ} (hM : 0 ≤ M)
    (hmass : ∀ a : ℝ, 0 ≤ a → ν {ω | ‖X ω‖ ≤ a} ≤ ENNReal.ofReal (M * a ^ 3))
    {d : ℝ} (hd : 0 < d) (K : ℕ) (hK : 1 ≤ (2:ℝ) ^ K * d) :
    ∫ ω, sdyE p d (X ω) ∂ν ≤ 1 + ∑ k ∈ Finset.range K, 8 * M * ((2:ℝ) ^ k * d) ^ (3 - p) := by
  have hp : 0 ≤ p := hp0.le
  have hnn : ∀ x : Pos, 0 ≤ sdyE p d x := fun x =>
    Real.rpow_nonneg (le_of_lt (lt_max_of_lt_right hd)) _
  have hmeas : Measurable (fun ω => sdyE p d (X ω)) := (sdt_sdyE_measurable p d).comp hX
  have hSm : ∀ k : ℕ, MeasurableSet {ω : Ω | ‖X ω‖ ≤ (2:ℝ) ^ (k + 1) * d} :=
    fun k => measurableSet_le hX.norm measurable_const
  set c : ℕ → ℝ := fun k => ((2:ℝ) ^ k * d) ^ (-p) with hc_def
  have hc0 : ∀ k, 0 ≤ c k := fun k => Real.rpow_nonneg (by positivity) _
  have hpt : ∀ ω, ENNReal.ofReal (sdyE p d (X ω)) ≤
      1 + ∑ k ∈ Finset.range K, {ω : Ω | ‖X ω‖ ≤ (2:ℝ) ^ (k + 1) * d}.indicator
        (fun _ => ENNReal.ofReal (c k)) ω := by
    intro ω
    refine (sdt_scale_pointwise hp hd K hK (X ω)).trans ?_
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
    by_cases h : ‖X ω‖ ≤ (2:ℝ) ^ (k + 1) * d
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω : Ω | ‖X ω‖ ≤ (2:ℝ) ^ (k + 1) * d} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω : Ω | ‖X ω‖ ≤ (2:ℝ) ^ (k + 1) * d} from h)]
  have hsum : ∫⁻ ω, ∑ k ∈ Finset.range K, {ω : Ω | ‖X ω‖ ≤ (2:ℝ) ^ (k + 1) * d}.indicator
        (fun _ => ENNReal.ofReal (c k)) ω ∂ν =
      ∑ k ∈ Finset.range K, ENNReal.ofReal (c k) * ν {ω : Ω | ‖X ω‖ ≤ (2:ℝ) ^ (k + 1) * d} := by
    rw [lintegral_finsetSum _ (fun k _ => measurable_const.indicator (hSm k))]
    apply Finset.sum_congr rfl
    intro k _
    exact lintegral_indicator_const (hSm k) _
  have hint : ∫⁻ ω, (1 + ∑ k ∈ Finset.range K, {ω : Ω | ‖X ω‖ ≤ (2:ℝ) ^ (k + 1) * d}.indicator
        (fun _ => ENNReal.ofReal (c k)) ω) ∂ν =
      1 + ∑ k ∈ Finset.range K, ENNReal.ofReal (c k) *
        ν {ω : Ω | ‖X ω‖ ≤ (2:ℝ) ^ (k + 1) * d} := by
    rw [lintegral_add_left (f := fun _ => (1:ℝ≥0∞)) measurable_const, lintegral_const,
      measure_univ, mul_one, hsum]
  have hterm_id : ∀ k : ℕ, c k * (M * ((2:ℝ) ^ (k + 1) * d) ^ 3) = 8 * M * ((2:ℝ) ^ k * d) ^ (3 - p) := by
    intro k
    have hx : 0 < (2:ℝ) ^ k * d := by positivity
    have e1 : (2:ℝ) ^ (k + 1) * d = 2 * ((2:ℝ) ^ k * d) := by ring
    rw [hc_def]
    simp only
    rw [e1, mul_pow, ← sdt_rpow_three_sub _ p hx]
    ring
  have hterm : ∀ k ∈ Finset.range K, ENNReal.ofReal (c k) * ν {ω : Ω | ‖X ω‖ ≤ (2:ℝ) ^ (k + 1) * d} ≤
      ENNReal.ofReal (8 * M * ((2:ℝ) ^ k * d) ^ (3 - p)) := by
    intro k _
    have hA := hmass ((2:ℝ) ^ (k + 1) * d) (by positivity)
    calc ENNReal.ofReal (c k) * ν {ω : Ω | ‖X ω‖ ≤ (2:ℝ) ^ (k + 1) * d}
        ≤ ENNReal.ofReal (c k) * ENNReal.ofReal (M * ((2:ℝ) ^ (k + 1) * d) ^ 3) :=
          mul_le_mul_of_nonneg_left hA zero_le
      _ = ENNReal.ofReal (c k * (M * ((2:ℝ) ^ (k + 1) * d) ^ 3)) :=
          (ENNReal.ofReal_mul (hc0 k)).symm
      _ = ENNReal.ofReal (8 * M * ((2:ℝ) ^ k * d) ^ (3 - p)) := by rw [hterm_id k]
  have hnonneg : ∀ k ∈ Finset.range K, 0 ≤ 8 * M * ((2:ℝ) ^ k * d) ^ (3 - p) := fun k _ =>
    mul_nonneg (mul_nonneg (by norm_num) hM) (Real.rpow_nonneg (by positivity) _)
  have hB : 0 ≤ 1 + ∑ k ∈ Finset.range K, 8 * M * ((2:ℝ) ^ k * d) ^ (3 - p) :=
    add_nonneg zero_le_one (Finset.sum_nonneg hnonneg)
  have hlint : ∫⁻ ω, ENNReal.ofReal (sdyE p d (X ω)) ∂ν ≤
      ENNReal.ofReal (1 + ∑ k ∈ Finset.range K, 8 * M * ((2:ℝ) ^ k * d) ^ (3 - p)) := by
    calc ∫⁻ ω, ENNReal.ofReal (sdyE p d (X ω)) ∂ν
        ≤ ∫⁻ ω, (1 + ∑ k ∈ Finset.range K, {ω : Ω | ‖X ω‖ ≤ (2:ℝ) ^ (k + 1) * d}.indicator
            (fun _ => ENNReal.ofReal (c k)) ω) ∂ν := lintegral_mono hpt
      _ = 1 + ∑ k ∈ Finset.range K, ENNReal.ofReal (c k) *
            ν {ω : Ω | ‖X ω‖ ≤ (2:ℝ) ^ (k + 1) * d} := hint
      _ ≤ 1 + ∑ k ∈ Finset.range K, ENNReal.ofReal (8 * M * ((2:ℝ) ^ k * d) ^ (3 - p)) :=
          add_le_add le_rfl (Finset.sum_le_sum hterm)
      _ = ENNReal.ofReal (1 + ∑ k ∈ Finset.range K, 8 * M * ((2:ℝ) ^ k * d) ^ (3 - p)) := by
          rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg hnonneg), ENNReal.ofReal_one,
            ENNReal.ofReal_sum_of_nonneg hnonneg]
  calc ∫ ω, sdyE p d (X ω) ∂ν
      = (∫⁻ ω, ENNReal.ofReal (sdyE p d (X ω)) ∂ν).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun ω => hnn _)) hmeas.aestronglyMeasurable
    _ ≤ 1 + ∑ k ∈ Finset.range K, 8 * M * ((2:ℝ) ^ k * d) ^ (3 - p) :=
        ENNReal.toReal_le_of_le_ofReal hB hlint

end RieszChaos.ProofsB

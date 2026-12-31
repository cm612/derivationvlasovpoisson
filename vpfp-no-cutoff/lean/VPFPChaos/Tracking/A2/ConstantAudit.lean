module

public import VPFPChaos.Tracking.A2.SmoothDualLinear

/-!
# A2: constant audit for the layer-cake interpolation bound near `p = 2`

The explicit constant produced by the layer-cake proof contains the factor
`4 A₂² / (2 - p)`.  As `p → 2⁻` this term is unbounded whenever `A₂ > 0`, so the
raw interpolation estimate cannot by itself give a constant bounded by `C r`
uniformly on the whole range `r > 2`.  The lemma below records this obstruction
formally: no single constant bounds the raw expression on `3/2 ≤ p < 2`.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

/-- The raw layer-cake interpolation constant is not uniformly bounded on
`3/2 ≤ p < 2` when the `L²` constant `A₂` is positive. -/
lemma trkA2_interpConstant_not_bounded_near_two
    {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 < A₂) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ p : ℝ, 3 / 2 ≤ p → p < 2 →
        (p * (2 * A₁ / (p - 1) + 4 * A₂ ^ 2 / (2 - p))) ^ (1 / p) ≤ C := by
  rintro ⟨C, hCpos, hCbound⟩
  let M : ℝ := max (C ^ 2 + 1) 1
  have hM_ge_one : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hM_gt_Csq : C ^ 2 < M := by
    have : C ^ 2 + 1 ≤ M := le_max_left _ _
    linarith
  let δ : ℝ := min (1 / 2) (4 * A₂ ^ 2 / M)
  have hA2sq_pos : 0 < A₂ ^ 2 := by positivity
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδM : δ * M ≤ 4 * A₂ ^ 2 := by
    have hle : δ ≤ 4 * A₂ ^ 2 / M := min_le_right _ _
    have h := (le_div_iff₀ hM_pos).mp hle
    linarith
  have hM_le : M ≤ 4 * A₂ ^ 2 / δ := by
    rw [le_div_iff₀ hδpos]
    linarith
  let p : ℝ := 2 - δ
  have hp_ge : 3 / 2 ≤ p := by
    dsimp [p]
    linarith
  have hp_lt : p < 2 := by
    dsimp [p]
    linarith
  have hp_pos : 0 < p := by linarith
  have hp_gt_one : 1 < p := by linarith
  have hp_sub_pos : 0 < p - 1 := by linarith
  have htwo_sub : 2 - p = δ := by
    dsimp [p]
    ring
  let inner : ℝ := p * (2 * A₁ / (p - 1) + 4 * A₂ ^ 2 / (2 - p))
  have hterm1_nonneg : 0 ≤ 2 * A₁ / (p - 1) := by positivity
  have hterm2_nonneg : 0 ≤ 4 * A₂ ^ 2 / (2 - p) := by positivity
  have hsecond_eq : 4 * A₂ ^ 2 / (2 - p) = 4 * A₂ ^ 2 / δ := by
    rw [htwo_sub]
  have hbase_ge_M : M ≤ inner := by
    have h1 : 1 ≤ p := hp_gt_one.le
    have h2 : 4 * A₂ ^ 2 / δ ≤ p * (4 * A₂ ^ 2 / (2 - p)) := by
      rw [hsecond_eq]
      nlinarith [hterm2_nonneg, hp_gt_one, hM_le]
    have h3 : p * (4 * A₂ ^ 2 / (2 - p)) ≤ inner := by
      dsimp [inner]
      nlinarith [hterm1_nonneg, hp_pos]
    exact le_trans hM_le (le_trans h2 h3)
  have hinner_ge_one : 1 ≤ inner := le_trans hM_ge_one hbase_ge_M
  have hone_div_le : (1 : ℝ) / 2 ≤ 1 / p := by
    have hp_le_two : p ≤ 2 := hp_lt.le
    have h := one_div_le_one_div_of_le hp_pos hp_le_two
    simpa using h
  have hsqrt_gt : C < Real.sqrt M := by
    exact Real.lt_sqrt_of_sq_lt hM_gt_Csq
  have hsqrt_le : Real.sqrt M ≤ inner ^ (1 / p) := by
    have h1 : Real.sqrt M ≤ Real.sqrt inner := Real.sqrt_le_sqrt hbase_ge_M
    have h2 : Real.sqrt inner = inner ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow inner
    have h3 : inner ^ ((1 : ℝ) / 2) ≤ inner ^ ((1 : ℝ) / p) :=
      Real.rpow_le_rpow_of_exponent_le hinner_ge_one hone_div_le
    calc Real.sqrt M ≤ Real.sqrt inner := h1
      _ = inner ^ ((1 : ℝ) / 2) := h2
      _ ≤ inner ^ ((1 : ℝ) / p) := h3
  have hlt : C < inner ^ (1 / p) := lt_of_lt_of_le hsqrt_gt hsqrt_le
  have hle := hCbound p hp_ge hp_lt
  exact (not_lt_of_ge hle) hlt

end VPFPChaos.Tracking.A2

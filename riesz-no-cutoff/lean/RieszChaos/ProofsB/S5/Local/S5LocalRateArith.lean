module

public import RieszChaos.ProofsB.S5.Local.S5LocalFiniteStep

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- The coarse good-event target is dominated by `N^{-predictionDelta}`,
because `-a_0 + κ ≤ -(a_0 - a_1 - 3κ)`. -/
lemma predictionTarget_zero_le_rpow_delta
    (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    predictionTarget row N 0 ≤ (N : ℝ) ^ (-(predictionDelta row)) := by
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold predictionTarget
  simp only [↓reduceIte]
  refine Real.rpow_le_rpow_of_exponent_le hN' ?_
  have ha1 : 0 < predictionA1 row := predictionA1_pos row hrow
  have hκ : 0 < predictionKappa := predictionKappa_pos
  have hδ : predictionDelta row = predictionA0 row - predictionA1 row - 3 * predictionKappa := rfl
  rw [hδ]
  linarith

lemma tendsto_predictionTarget_zero_zero
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ => predictionTarget row N 0) atTop (𝓝 0) := by
  have hexp : -predictionA0 row + predictionKappa < 0 := by
    linarith [predictionKappa_lt_A0 row hrow]
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun N : ℕ => (N : ℝ) ^ (-predictionA0 row + predictionKappa))
      atTop (𝓝 0) := by
    have hexp' : -(-predictionA0 row + predictionKappa) > 0 := by linarith
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop hexp').comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [predictionTarget] using h'

lemma tendsto_rpow_delta_zero
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-(predictionDelta row))) atTop (𝓝 0) := by
  have hδpos : 0 < predictionDelta row := predictionDelta_pos row hrow
  have h := (tendsto_rpow_neg_atTop hδpos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def] using h

/-- **Rate compatibility of the local good-event contraction with the exact
`N^{-1000}` determinant condition.**
The local recurrence factor `Kloc = 9 C_1 (C+1) N^{-a_0+κ}` is eventually
`< 1`, bounded by `C0 N^{-δ}` for any fixed `C0 ≥ max 1 (9 C_1 (C+1))`, and
the `n`-th power of that rate is `≤ C0^n N^{-1000}` once `n δ > 1000`. -/
theorem local_contraction_rate_compatible_det
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {C1 C : ℝ} (hC1 : 0 ≤ C1) (hC : 0 ≤ C)
    {C0 : ℝ} (hC0 : max 1 (9 * C1 * (C + 1)) ≤ C0)
    {n : ℕ} (_hn : 1 ≤ n) (hn1000 : 1000 < (n : ℝ) * predictionDelta row) :
    ∀ᶠ N : ℕ in atTop,
      (9 * C1 * ((C + 1) * predictionTarget row N 0) < 1) ∧
      (9 * C1 * ((C + 1) * predictionTarget row N 0) ≤
        C0 * (N : ℝ) ^ (-(predictionDelta row))) ∧
      ((C0 * (N : ℝ) ^ (-(predictionDelta row))) ^ n ≤
        C0 ^ n * (N : ℝ) ^ (-1000 : ℝ)) := by
  have hδpos : 0 < predictionDelta row := predictionDelta_pos row hrow
  have hC0nonneg : 0 ≤ C0 := le_trans (by positivity) hC0
  have hconst_nonneg : 0 ≤ 9 * C1 * (C + 1) := by positivity
  have hKtend : Tendsto (fun N : ℕ =>
      9 * C1 * ((C + 1) * predictionTarget row N 0)) atTop (𝓝 0) := by
    have h := (tendsto_predictionTarget_zero_zero row hrow).const_mul
      (9 * C1 * (C + 1))
    have h' : (fun N : ℕ => 9 * C1 * (C + 1) * predictionTarget row N 0) =
        fun N : ℕ => 9 * C1 * ((C + 1) * predictionTarget row N 0) := by
      funext N; ring
    rw [← h']
    simpa using h
  have hKsmall : ∀ᶠ N : ℕ in atTop,
      9 * C1 * ((C + 1) * predictionTarget row N 0) < 1 :=
    hKtend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hLtend : Tendsto (fun N : ℕ => C0 * (N : ℝ) ^ (-(predictionDelta row)))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_delta_zero row hrow).const_mul C0
    simpa using h
  have hLhalf : ∀ᶠ N : ℕ in atTop,
      C0 * (N : ℝ) ^ (-(predictionDelta row)) < 1 / 2 :=
    hLtend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hNge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have hKle : ∀ᶠ N : ℕ in atTop,
      9 * C1 * ((C + 1) * predictionTarget row N 0) ≤
        C0 * (N : ℝ) ^ (-(predictionDelta row)) := by
    filter_upwards [hNge1] with N hN1
    have ht := predictionTarget_zero_le_rpow_delta row hrow hN1
    have htarget_nonneg : 0 ≤ predictionTarget row N 0 :=
      (predictionTarget_pos row hrow hN1 0).le
    have hconst_le : 9 * C1 * (C + 1) ≤ C0 :=
      le_trans (le_max_right _ _) hC0
    calc 9 * C1 * ((C + 1) * predictionTarget row N 0)
        = (9 * C1 * (C + 1)) * predictionTarget row N 0 := by ring
      _ ≤ (9 * C1 * (C + 1)) * (N : ℝ) ^ (-(predictionDelta row)) :=
          mul_le_mul_of_nonneg_left ht hconst_nonneg
      _ ≤ C0 * (N : ℝ) ^ (-(predictionDelta row)) :=
          mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg (by positivity) _)
  have hpow1000 : ∀ᶠ N : ℕ in atTop,
      ((C0 * (N : ℝ) ^ (-(predictionDelta row))) ^ n ≤
        C0 ^ n * (N : ℝ) ^ (-1000 : ℝ)) := by
    filter_upwards [hNge1] with N hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hrew : (C0 * (N : ℝ) ^ (-(predictionDelta row))) ^ n =
        C0 ^ n * (N : ℝ) ^ (-((n : ℝ) * predictionDelta row)) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(predictionDelta row))) n,
        ← Real.rpow_mul hNpos.le]
      congr 1
      ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC0nonneg n)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
  filter_upwards [hKsmall, hKle, hpow1000] with N h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- For every fixed `Kj`, the product rate/small-base condition of
`final_one_particle_det_bound` is eventually satisfied by the rate
`L = C0 N^{-predictionDelta}`. -/
theorem eventually_smallBase_of_rate
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {C0 : ℝ} (hC0 : 0 ≤ C0) {n : ℕ} (_hn : 1 ≤ n) (Kj : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (max 1 (Kj / (1 - C0 * (N : ℝ) ^ (-(predictionDelta row)))) *
        C0 * (N : ℝ) ^ (-(predictionDelta row))) ^ n ≤ 1 := by
  have hLtend : Tendsto (fun N : ℕ => C0 * (N : ℝ) ^ (-(predictionDelta row)))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_delta_zero row hrow).const_mul C0
    simpa using h
  have hLhalf : ∀ᶠ N : ℕ in atTop,
      C0 * (N : ℝ) ^ (-(predictionDelta row)) < 1 / 2 :=
    hLtend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hLnonneg : ∀ᶠ N : ℕ in atTop,
      0 ≤ C0 * (N : ℝ) ^ (-(predictionDelta row)) :=
    Filter.Eventually.of_forall fun N =>
      mul_nonneg hC0 (Real.rpow_nonneg (by positivity) _)
  let M : ℝ := max 1 (2 * max Kj 0)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  have hsmall : ∀ᶠ N : ℕ in atTop,
      M * C0 * (N : ℝ) ^ (-(predictionDelta row)) < 1 := by
    have htend : Tendsto (fun N : ℕ => M * C0 * (N : ℝ) ^ (-(predictionDelta row)))
        atTop (𝓝 0) := by
      have h := (tendsto_rpow_delta_zero row hrow).const_mul (M * C0)
      simpa [mul_assoc] using h
    exact htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hLhalf, hLnonneg, hsmall] with N hLh hLn hMs
  let L : ℝ := C0 * (N : ℝ) ^ (-(predictionDelta row))
  have hden : 1 / 2 ≤ 1 - L := by linarith
  have hdenpos : 0 < 1 - L := by linarith
  have hKj_le : Kj / (1 - L) ≤ 2 * max Kj 0 := by
    have hKj_le_max : Kj ≤ max Kj 0 := le_max_left _ _
    have h1 : Kj / (1 - L) ≤ max Kj 0 / (1 - L) :=
      div_le_div_of_nonneg_right hKj_le_max hdenpos.le
    have h2 : max Kj 0 / (1 - L) ≤ max Kj 0 / (1 / 2) := by
      have hmax0 : 0 ≤ max Kj 0 := le_max_right Kj 0
      exact div_le_div_of_nonneg_left hmax0 (by norm_num) hden
    have h3 : max Kj 0 / (1 / 2) = 2 * max Kj 0 := by field_simp
    linarith
  have hmax_le : max 1 (Kj / (1 - L)) ≤ M := by
    refine max_le ?_ ?_
    · exact le_max_left _ _
    · exact hKj_le.trans (le_max_right _ _)
  have hbase_nonneg : 0 ≤ max 1 (Kj / (1 - L)) * C0 *
      (N : ℝ) ^ (-(predictionDelta row)) := by
    have hmax0 : 0 ≤ max 1 (Kj / (1 - L)) := le_trans zero_le_one (le_max_left _ _)
    have hNpow : 0 ≤ (N : ℝ) ^ (-(predictionDelta row)) :=
      Real.rpow_nonneg (by positivity) _
    positivity
  have hbase_le1 : max 1 (Kj / (1 - L)) * C0 *
      (N : ℝ) ^ (-(predictionDelta row)) ≤ 1 := by
    have hprod : max 1 (Kj / (1 - L)) * C0 *
        (N : ℝ) ^ (-(predictionDelta row)) ≤ M * C0 *
          (N : ℝ) ^ (-(predictionDelta row)) := by
      have hNpow : 0 ≤ (N : ℝ) ^ (-(predictionDelta row)) :=
        Real.rpow_nonneg (by positivity) _
      have h1 : max 1 (Kj / (1 - L)) * C0 ≤ M * C0 :=
        mul_le_mul_of_nonneg_right hmax_le hC0
      exact mul_le_mul_of_nonneg_right h1 hNpow
    exact hprod.trans hMs.le
  exact pow_le_one₀ hbase_nonneg hbase_le1

end RieszChaos

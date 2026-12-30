module

public import RieszChaos.Setting.Prelude

@[expose] public section

open Set Filter Topology

namespace RieszChaos.ProofsB

/-!
# Step 3 of the induction (`IndBExp`): the exponents of `eq:affine`

For `α < 9 - √51` we exhibit `d, ξ, γ, δ` and `y(z) = (1 - (2ξ+d) z)/(1+d) + δ` (affine in `z`)
such that, for every `z ∈ [0, γ]`, with `r = N^{-z}`, `h = r^ξ`, `b = N^{-y(z)}`:
* the exponent of `N h² r^d b^{1+d}` is `1 - (2ξ+d) z - (1+d) y(z) = -(1+d) δ ≤ -c`;
* the exponent of `N^{-1/2} h^{3/2} r^{-1+d} b^{-1/2+d}` is
  `-1/2 + (1 - d - 3ξ/2) z + (1/2 - d) y(z) ≤ -c`;
* the exponent of `h^{-1/2} r^d` is `d - ξ/2 > 0` (the power of `r` that is summed over shells).

The threshold: the endpoint `z = γ = 1/(1+d)` of the second exponent equals
`-(d² + 14 d - 2)/(2 (1+d)²)`, which is negative iff `d > √51 - 7`.
-/

/-- **Exponents of `eq:affine`.** Under `α < 9 - √51` there are `d, ξ, γ, δ, c` with the strict
inequalities of `eq:affine` on `[0, γ]` for the affine choice `y(z) = (1-(2ξ+d)z)/(1+d) + δ`. -/
theorem indb_exponents {α : ℝ} (hα' : α < 9 - Real.sqrt 51) :
    ∃ d ξ γ δ c : ℝ, 0 < d ∧ d ≤ 2 - α ∧ d ≤ 3 / 20 ∧ d < 1 / 2 ∧
      0 < ξ ∧ ξ < 2 * d ∧ 1 / (1 + d) < γ ∧ 0 < δ ∧ 0 < c ∧
      ∀ z ∈ Set.Icc (0 : ℝ) γ,
        1 - (2 * ξ + d) * z - (1 + d) * ((1 - (2 * ξ + d) * z) / (1 + d) + δ) ≤ -c ∧
        -1 / 2 + (1 - d - 3 * ξ / 2) * z + (1 / 2 - d) * ((1 - (2 * ξ + d) * z) / (1 + d) + δ)
          ≤ -c := by
  -- the root `r0 = √51 - 7` of `r² + 14 r - 2 = 0`
  have h51 : Real.sqrt 51 ^ 2 = 51 := Real.sq_sqrt (by norm_num)
  have hsq0 : 0 ≤ Real.sqrt 51 := Real.sqrt_nonneg _
  have hr0pos : 0 < Real.sqrt 51 - 7 := by nlinarith
  have hr0q : (Real.sqrt 51 - 7) ^ 2 + 14 * (Real.sqrt 51 - 7) - 2 = 0 := by
    linear_combination h51
  have hr0lt : Real.sqrt 51 - 7 < 3 / 20 := by nlinarith
  set r0 : ℝ := Real.sqrt 51 - 7 with hr0def
  set m : ℝ := min (2 - α) (3 / 20) with hmdef
  have hm : r0 < m := lt_min (by linarith) hr0lt
  set d : ℝ := (r0 + m) / 2 with hddef
  have hd1 : r0 < d := by rw [hddef]; linarith
  have hd2 : d < m := by rw [hddef]; linarith
  have hdm1 : d ≤ 2 - α := le_trans hd2.le (min_le_left _ _)
  have hdm2 : d ≤ 3 / 20 := le_trans hd2.le (min_le_right _ _)
  have hd0 : 0 < d := lt_trans hr0pos hd1
  have hdhalf : d < 1 / 2 := by linarith
  have hP : 0 < d ^ 2 + 14 * d - 2 := by
    nlinarith [mul_pos (sub_pos.2 hd1) (by linarith : (0 : ℝ) < d + r0 + 14)]
  -- endpoint functions of the parameter `t` (the shift in `ξ`, `γ`, `δ`)
  set G0 : ℝ → ℝ := fun t => -1 / 2 + (1 / 2 - d) * (1 / (1 + d) + t) with hG0def
  set G1 : ℝ → ℝ := fun t => -1 / 2 + (1 - d - 3 * (2 * d - t) / 2) * (1 / (1 + d) + t)
    + (1 / 2 - d) * ((1 - (2 * (2 * d - t) + d) * (1 / (1 + d) + t)) / (1 + d) + t) with hG1def
  have hG0c : Continuous G0 := by rw [hG0def]; fun_prop
  have hG1c : Continuous G1 := by rw [hG1def]; fun_prop
  have hG0neg : G0 0 < 0 := by
    show -1 / 2 + (1 / 2 - d) * (1 / (1 + d) + 0) < 0
    have h1 : (0 : ℝ) < 1 + d := by linarith
    have : -1 / 2 + (1 / 2 - d) * (1 / (1 + d) + 0) = -(3 * d / 2) / (1 + d) := by
      field_simp
      ring
    rw [this]
    have : 0 < 3 * d / 2 / (1 + d) := by positivity
    linarith [show -(3 * d / 2) / (1 + d) = -(3 * d / 2 / (1 + d)) by ring]
  have hG1neg : G1 0 < 0 := by
    show -1 / 2 + (1 - d - 3 * (2 * d - 0) / 2) * (1 / (1 + d) + 0)
        + (1 / 2 - d) * ((1 - (2 * (2 * d - 0) + d) * (1 / (1 + d) + 0)) / (1 + d) + 0) < 0
    have h1 : (0 : ℝ) < 1 + d := by linarith
    have : -1 / 2 + (1 - d - 3 * (2 * d - 0) / 2) * (1 / (1 + d) + 0)
        + (1 / 2 - d) * ((1 - (2 * (2 * d - 0) + d) * (1 / (1 + d) + 0)) / (1 + d) + 0)
        = -(d ^ 2 + 14 * d - 2) / (2 * (1 + d) ^ 2) := by
      field_simp
      ring
    rw [this]
    apply div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 2 * d ∧ G0 t < 0 ∧ G1 t < 0 := by
    have hA : ∀ᶠ t in 𝓝 (0 : ℝ), G0 t < 0 :=
      hG0c.continuousAt.eventually_lt continuousAt_const hG0neg
    have hB : ∀ᶠ t in 𝓝 (0 : ℝ), G1 t < 0 :=
      hG1c.continuousAt.eventually_lt continuousAt_const hG1neg
    have hC : ∀ᶠ t in 𝓝 (0 : ℝ), t < 2 * d := eventually_lt_nhds (by linarith)
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds hA,
      nhdsWithin_le_nhds hB, nhdsWithin_le_nhds hC] with t ht hAt hBt hCt
    exact ⟨ht, hCt, hAt, hBt⟩
  obtain ⟨t, ht0, ht2d, hGt0, hGt1⟩ := hev.exists
  refine ⟨d, 2 * d - t, 1 / (1 + d) + t, t,
    min ((1 + d) * t) (min (-G0 t) (-G1 t)), hd0, hdm1, hdm2, hdhalf, by linarith, by linarith,
    by linarith, ht0, ?_, ?_⟩
  · exact lt_min (mul_pos (by linarith) ht0) (lt_min (by linarith) (by linarith))
  · rintro z ⟨hz0, hzγ⟩
    have h1 : (0 : ℝ) < 1 + d := by linarith
    have hγpos : 0 < 1 / (1 + d) + t := by positivity
    have hc1 : min ((1 + d) * t) (min (-G0 t) (-G1 t)) ≤ (1 + d) * t := min_le_left _ _
    have hc2 : min ((1 + d) * t) (min (-G0 t) (-G1 t)) ≤ -G0 t :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hc3 : min ((1 + d) * t) (min (-G0 t) (-G1 t)) ≤ -G1 t :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    constructor
    · have : 1 - (2 * (2 * d - t) + d) * z - (1 + d) * ((1 - (2 * (2 * d - t) + d) * z) / (1 + d) + t)
          = -((1 + d) * t) := by
        field_simp
        ring
      rw [this]
      linarith
    · -- the second exponent is affine in `z`; compare with its endpoint values
      set E : ℝ := -1 / 2 + (1 - d - 3 * (2 * d - t) / 2) * z
        + (1 / 2 - d) * ((1 - (2 * (2 * d - t) + d) * z) / (1 + d) + t) with hEdef
      have hE0 : G0 t = -1 / 2 + (1 / 2 - d) * (1 / (1 + d) + t) := rfl
      have hid : E * (1 / (1 + d) + t) = G0 t * ((1 / (1 + d) + t) - z)
          + G1 t * z := by
        rw [hEdef, hG0def, hG1def]
        field_simp
        ring
      have hEγ : E * (1 / (1 + d) + t) ≤ -(min ((1 + d) * t) (min (-G0 t) (-G1 t)))
          * (1 / (1 + d) + t) := by
        have hz' : 0 ≤ (1 / (1 + d) + t) - z := by linarith [hzγ]
        nlinarith [mul_le_mul_of_nonneg_right (show G0 t ≤ -(min ((1 + d) * t)
          (min (-G0 t) (-G1 t))) by linarith) hz',
          mul_le_mul_of_nonneg_right (show G1 t ≤ -(min ((1 + d) * t)
          (min (-G0 t) (-G1 t))) by linarith) hz0]
      have hEle : E ≤ -(min ((1 + d) * t) (min (-G0 t) (-G1 t))) := by
        exact le_of_mul_le_mul_right (by linarith [hEγ]) hγpos
      exact hEle

end RieszChaos.ProofsB

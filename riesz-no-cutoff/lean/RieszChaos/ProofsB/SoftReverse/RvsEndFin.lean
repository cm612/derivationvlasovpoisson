module

public import RieszChaos.ProofsB.SoftReverse.RvsAsmFin
public import RieszChaos.ProofsB.SoftReverse.RvsEndD

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set RieszChaos

namespace RieszChaos.ProofsB

/-- Finite-case operator limits (real form): from `p² D → 4a²` (via `x² ≈ D`), `p‖h‖ → 0`,
the bound `|Hq - p² D| ≤ 6 p‖h‖ p² D` and `‖hp‖ ≤ (8/7) p ‖h‖`. -/
theorem rvsEnd_fin_lim (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (hφ1 : ∀ j, 1 ≤ φ j)
    (p tt x D Hq nh np : ℕ → ℝ) (a C : ℝ) (hC : 0 ≤ C)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (hpt : Tendsto (fun j => p j * tt j) atTop (𝓝 0))
    (hx0 : ∀ j, 0 ≤ x j) (hxsq : ∀ j, x j ^ 2 ≤ (1 / 20000) * Real.log (φ j))
    (hH2 : Tendsto (fun j => p j ^ 2 * x j ^ 2) atTop (𝓝 (4 * a ^ 2)))
    (hD0 : ∀ j, 0 ≤ D j) (hu : ∀ j, |Real.sqrt (D j) - x j| ≤ 1 / (φ j : ℝ))
    (hnh0 : ∀ j, 0 ≤ nh j) (hnh : ∀ j, nh j ≤ C * tt j + 1 / (φ j : ℝ))
    (hHq : ∀ j, |Hq j - p j ^ 2 * D j| ≤ 6 * p j * nh j * (p j ^ 2 * D j))
    (hnp0 : ∀ j, 0 ≤ np j) (hnp : ∀ j, np j ≤ (8 / 7) * p j * nh j) :
    Tendsto Hq atTop (𝓝 (4 * a ^ 2)) ∧ Tendsto np atTop (𝓝 0) := by
  have hφR : Tendsto (fun j => (φ j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ
  have hδ : Tendsto (fun j => 1 / (φ j : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hφR
  have hδx : Tendsto (fun j => 1 / (φ j : ℝ) * x j) atTop (𝓝 0) :=
    rvsEnd_delta_x φ hφ hφ1 x hx0 hxsq
  -- step 1: `p² D - p² x² → 0`
  have hdiff : ∀ j, |p j ^ 2 * D j - p j ^ 2 * x j ^ 2|
      ≤ 2 * (1 / (φ j : ℝ) * x j) + (1 / (φ j : ℝ)) * (1 / (φ j : ℝ)) := by
    intro j
    have hsq : Real.sqrt (D j) ^ 2 = D j := Real.sq_sqrt (hD0 j)
    have hsd := rvsEnd_sq_diff (Real.sqrt (D j)) (x j) (1 / (φ j : ℝ))
      (Real.sqrt_nonneg _) (hx0 j) (by positivity) (hu j)
    rw [hsq] at hsd
    have hp2 : p j ^ 2 ≤ 1 := by nlinarith [hp0 j, hp1 j]
    have hp2' : 0 ≤ p j ^ 2 := sq_nonneg _
    have e : p j ^ 2 * D j - p j ^ 2 * x j ^ 2 = p j ^ 2 * (D j - x j ^ 2) := by ring
    rw [e, abs_mul, abs_of_nonneg hp2']
    have hb : |D j - x j ^ 2| ≤ (1 / (φ j : ℝ)) * (2 * x j + 1 / (φ j : ℝ)) := hsd
    calc p j ^ 2 * |D j - x j ^ 2| ≤ 1 * |D j - x j ^ 2| :=
          mul_le_mul_of_nonneg_right hp2 (abs_nonneg _)
      _ ≤ (1 / (φ j : ℝ)) * (2 * x j + 1 / (φ j : ℝ)) := by linarith
      _ = 2 * (1 / (φ j : ℝ) * x j) + (1 / (φ j : ℝ)) * (1 / (φ j : ℝ)) := by ring
  have hbound : Tendsto (fun j => 2 * (1 / (φ j : ℝ) * x j)
      + (1 / (φ j : ℝ)) * (1 / (φ j : ℝ))) atTop (𝓝 0) := by
    have := (hδx.const_mul 2).add (hδ.mul hδ)
    simpa using this
  have hdiff0 : Tendsto (fun j => p j ^ 2 * D j - p j ^ 2 * x j ^ 2) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact hdiff j) hbound
  have hPD : Tendsto (fun j => p j ^ 2 * D j) atTop (𝓝 (4 * a ^ 2)) := by
    have := hdiff0.add hH2
    simp only [zero_add, sub_add_cancel] at this
    exact this
  -- step 2: `p ‖h‖ → 0`
  have hpnh : Tendsto (fun j => p j * nh j) atTop (𝓝 0) := by
    have hup : Tendsto (fun j => C * (p j * tt j) + 1 / (φ j : ℝ)) atTop (𝓝 0) := by
      have := (hpt.const_mul C).add hδ
      simpa using this
    refine squeeze_zero (fun j => mul_nonneg (hp0 j) (hnh0 j)) (fun j => ?_) hup
    have h1 : p j * nh j ≤ p j * (C * tt j + 1 / (φ j : ℝ)) :=
      mul_le_mul_of_nonneg_left (hnh j) (hp0 j)
    have h2 : p j * (C * tt j + 1 / (φ j : ℝ)) ≤ C * (p j * tt j) + 1 / (φ j : ℝ) := by
      have hδ0 : (0 : ℝ) ≤ 1 / (φ j : ℝ) := by
        have : (0 : ℝ) < φ j := by exact_mod_cast (show 0 < φ j from by have := hφ1 j; omega)
        positivity
      have hpδ : p j * (1 / (φ j : ℝ)) ≤ 1 / (φ j : ℝ) :=
        mul_le_of_le_one_left hδ0 (hp1 j)
      nlinarith
    linarith
  -- step 3: `Hq → 4a²`
  have hHqdiff : Tendsto (fun j => Hq j - p j ^ 2 * D j) atTop (𝓝 0) := by
    have hr : Tendsto (fun j => 6 * (p j * nh j) * (p j ^ 2 * D j)) atTop (𝓝 0) := by
      have := ((hpnh.const_mul 6).mul hPD)
      simpa using this
    exact squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact (hHq j).trans_eq (by ring)) hr
  have hHqlim : Tendsto Hq atTop (𝓝 (4 * a ^ 2)) := by
    have := hHqdiff.add hPD
    simp only [zero_add, sub_add_cancel] at this
    exact this
  -- step 4: `‖hp‖ → 0`
  have hnplim : Tendsto np atTop (𝓝 0) := by
    have hup : Tendsto (fun j => (8 / 7 : ℝ) * (p j * nh j)) atTop (𝓝 0) := by
      simpa using hpnh.const_mul (8 / 7 : ℝ)
    refine squeeze_zero hnp0 (fun j => ?_) hup
    have := hnp j
    linarith [this]
  exact ⟨hHqlim, hnplim⟩

/-- Each term of `RvsSamErr` is bounded by the whole, when `A² ≥ 1`. -/
lemma rvsEnd_err_lower (A R L : ℝ) (M n : ℕ) (hA : 1 ≤ A ^ 2) (hR : 0 ≤ R) :
    0 ≤ (M : ℝ) * ((n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2) ^ (3 / 4 : ℝ) ∧
    (M : ℝ) * ((n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2) ^ (3 / 4 : ℝ)
      ≤ RvsSamErr A R L M n ∧
    R * (Real.sqrt (n : ℝ))⁻¹ ≤ RvsSamErr A R L M n := by
  have hbase : 0 ≤ (n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2 := by
    have h1 := Real.rpow_nonneg (Nat.cast_nonneg n) (-2 : ℝ)
    have h2 := Real.rpow_nonneg (Nat.cast_nonneg n) (-3 : ℝ)
    positivity
  set X := ((n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2) ^ (3 / 4 : ℝ)
    with hXdef
  have hX0 : 0 ≤ X := Real.rpow_nonneg hbase _
  have hMX : 0 ≤ (M : ℝ) * X := mul_nonneg (Nat.cast_nonneg M) hX0
  have hY0 : 0 ≤ R * (Real.sqrt (n : ℝ))⁻¹ :=
    mul_nonneg hR (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hE : RvsSamErr A R L M n = A ^ 2 * ((M : ℝ) * X) + A ^ 2 * (R * (Real.sqrt (n : ℝ))⁻¹) := by
    unfold RvsSamErr
    rw [hXdef]
    ring
  refine ⟨hMX, ?_, ?_⟩
  · rw [hE]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) hMX, mul_nonneg (sub_nonneg.mpr hA) hY0]
  · rw [hE]
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) hMX, mul_nonneg (sub_nonneg.mpr hA) hY0]

/-- Replacement convergence conditions from `rvsAsm_err_tendsto`, with `M = n = k`. -/
theorem rvsEnd_repl_conv (c1 c2 σ : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 1 / 2) (φ k : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (hφ1 : ∀ j, 1 ≤ φ j)
    (hkφ : ∀ j, k j ≤ φ j)
    (hkN : ∀ j, (φ j : ℝ) / Real.log (φ j) ≤ (k j : ℝ)) :
    Tendsto (fun j => (k j : ℝ) * (((k j : ℝ)) ^ (-2 : ℝ) * (Real.sqrt (c1 * Real.log (φ j))) ^ 4
        + ((k j : ℝ)) ^ (-3 : ℝ) * (Real.sqrt (c1 * Real.log (φ j))) ^ 2
          * (c2 * (φ j : ℝ) ^ σ + c1 * Real.log (φ j)) ^ 2) ^ (3 / 4 : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun j => Real.sqrt (c1 * Real.log (φ j)) / Real.sqrt (k j : ℝ)) atTop (𝓝 0) := by
  have hφR : Tendsto (fun j => ((φ j : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ
  have hT : Tendsto (fun j => RvsSamErr (rvsAsmA ((φ j : ℕ) : ℝ))
      (Real.sqrt (c1 * Real.log ((φ j : ℕ) : ℝ))) (c2 * ((φ j : ℕ) : ℝ) ^ σ
        + c1 * Real.log ((φ j : ℕ) : ℝ)) (k j) (k j)) atTop (𝓝 0) :=
    rvsAsm_err_tendsto c1 c2 σ hc1 hc2 hσ0 hσ (fun j => ((φ j : ℕ) : ℝ)) hφR k k
      (Eventually.of_forall fun j => by
        have : (k j : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hkφ j
        linarith)
      (Eventually.of_forall fun j => hkN j)
  have hA2 : ∀ j, 1 ≤ rvsAsmA ((φ j : ℕ) : ℝ) ^ 2 := fun j => by
    have h1 : (1 : ℝ) ≤ rvsAsmA ((φ j : ℕ) : ℝ) := by
      unfold rvsAsmA
      exact Real.one_le_rpow (by exact_mod_cast hφ1 j) (by norm_num)
    nlinarith
  have hL := fun j => rvsEnd_err_lower (rvsAsmA ((φ j : ℕ) : ℝ))
    (Real.sqrt (c1 * Real.log ((φ j : ℕ) : ℝ))) (c2 * ((φ j : ℕ) : ℝ) ^ σ
      + c1 * Real.log ((φ j : ℕ) : ℝ)) (k j) (k j) (hA2 j) (Real.sqrt_nonneg _)
  refine ⟨squeeze_zero (fun j => (hL j).1) (fun j => (hL j).2.1) hT, ?_⟩
  refine squeeze_zero (fun j => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (fun j => ?_) hT
  rw [div_eq_mul_inv]
  exact (hL j).2.2

end RieszChaos.ProofsB

module

public import ChaosF.Final.Proofs.TrjDefs

/-! # Part F, `trj_small`: numerics (brief item (3), part (d); prefix `trj_`)

Per step the pairs outside the list contribute `Λ' p p₊`; over the `≤ 3T/h` inner steps this is
`Λ' p p₊ / h` in total, which is `≤ N² ε²` for `N` large: with `p = N^{100315η}`, `h = N^{-260880η}`
and `ε = N^{-β}`, `β ∈ [7/10, 739/1000]`, the exponent gap is `2 - 2β - (100315 + 260880)η > 0`.
Statement only; the proof is open. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

/-- (d) The numerics: `Λ' p p₊ / h ≤ N² ε²` for all large `N`. -/
theorem trj_numerics (Λ' β : ℝ) (hβ : 7 / 10 ≤ β ∧ β ≤ 739 / 1000) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Λ' * ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N ≤ (N : ℝ) ^ 2 * ChaosF.coreRadius β N ^ 2 := by
  -- pointwise bound: `p₊ / h ≤ 3 N^{2/5}`, from `p = N^{100315 η}`, `h = N^{-260880 η}`,
  -- `h / hc ≤ 1 + h/X` and `h/X = N^{e}` with `e ≤ 1/50`
  have key : ∀ N : ℕ, 2 ≤ N →
      0 ≤ ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N ∧
      ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N ≤ 3 * (N : ℝ) ^ (2 / 5 : ℝ) := by
    intro N hN
    have hx1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hx0 : (0 : ℝ) < (N : ℝ) := by linarith
    have hH : ChaosF.scH N = (N : ℝ) ^ (-260880 * ChaosF.eta) := by
      unfold ChaosF.scH ChaosF.powScale; congr 1; push_cast; ring
    have hA : ChaosF.likelihoodScale N = (N : ℝ) ^ (100315 * ChaosF.eta) := rfl
    have hD : ChaosF.scD N = (N : ℝ) ^ (-(1 / 3) : ℝ) := rfl
    have hW : ChaosF.scW N = (N : ℝ) ^ (-80276 * ChaosF.eta) := by
      unfold ChaosF.scW ChaosF.powScale; congr 1; push_cast; ring
    have hHpos : 0 < ChaosF.scH N := by rw [hH]; exact Real.rpow_pos_of_pos hx0 _
    have hApos : 0 < ChaosF.likelihoodScale N := by rw [hA]; exact Real.rpow_pos_of_pos hx0 _
    have hX : ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ) =
        (N : ℝ) ^ (-(1 / 3) + (2 / 3) * 80276 * ChaosF.eta) := by
      rw [hD, hW, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 1; ring
    have hXpos : 0 < ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ) := by
      rw [hX]; exact Real.rpow_pos_of_pos hx0 _
    have hP : ChaosF.pPlus (ChaosF.scH N) N =
        ChaosF.likelihoodScale N * (1 + ChaosF.scH N / min (ChaosF.scH N)
          (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ))) := rfl
    have hHX : ChaosF.scH N / (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ)) ≤ (N : ℝ) ^ (1 / 50 : ℝ) := by
      rw [hH, hX, ← Real.rpow_sub hx0]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      unfold ChaosF.eta; norm_num
    have hq0 : 0 ≤ ChaosF.scH N / min (ChaosF.scH N) (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ)) := by
      apply div_nonneg hHpos.le
      exact le_min hHpos.le hXpos.le
    have hq1 : ChaosF.scH N / min (ChaosF.scH N) (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ)) ≤
        1 + ChaosF.scH N / (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ)) := by
      have hnn : 0 ≤ ChaosF.scH N / (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ)) :=
        (div_pos hHpos hXpos).le
      rcases le_total (ChaosF.scH N) (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ)) with h | h
      · rw [min_eq_left h, div_self hHpos.ne']; linarith
      · rw [min_eq_right h]; linarith
    have hAH : ChaosF.likelihoodScale N / ChaosF.scH N = (N : ℝ) ^ (361195 * ChaosF.eta) := by
      rw [hA, hH, ← Real.rpow_sub hx0]; congr 1; ring
    have hone : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 50 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hdiv : ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N =
        (ChaosF.likelihoodScale N / ChaosF.scH N) *
          (1 + ChaosF.scH N / min (ChaosF.scH N) (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ))) := by
      rw [hP, mul_div_right_comm]
    have hnonneg : 0 ≤ ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N := by
      rw [hdiv, hAH]
      exact mul_nonneg (Real.rpow_nonneg hx0.le _) (by linarith)
    refine ⟨hnonneg, ?_⟩
    rw [hdiv, hAH]
    have hc2 : (N : ℝ) ^ (361195 * ChaosF.eta) * (1 + ChaosF.scH N / min (ChaosF.scH N)
        (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ))) ≤
        (N : ℝ) ^ (361195 * ChaosF.eta) * (3 * (N : ℝ) ^ (1 / 50 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx0.le _)
    have hc3 : (N : ℝ) ^ (361195 * ChaosF.eta) * (3 * (N : ℝ) ^ (1 / 50 : ℝ)) ≤
        3 * (N : ℝ) ^ (2 / 5 : ℝ) := by
      have hsum : (N : ℝ) ^ (361195 * ChaosF.eta) * (N : ℝ) ^ (1 / 50 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_add hx0]
        apply Real.rpow_le_rpow_of_exponent_le hx1
        unfold ChaosF.eta; norm_num
      nlinarith [hsum]
    linarith
  have hev : ∀ᶠ N : ℕ in Filter.atTop, 3 * |Λ'| ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N₀, fun N hNN₀ hN2 => ?_⟩
  obtain ⟨hk0, hk1⟩ := key N hN2
  have hx1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlam := hN₀ N hNN₀
  have h1 : Λ' * (ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N) ≤ (3 * |Λ'|) * (N : ℝ) ^ (2 / 5 : ℝ) := by
    calc Λ' * (ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N)
        ≤ |Λ'| * (ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hk0
      _ ≤ |Λ'| * (3 * (N : ℝ) ^ (2 / 5 : ℝ)) := mul_le_mul_of_nonneg_left hk1 (abs_nonneg _)
      _ = (3 * |Λ'|) * (N : ℝ) ^ (2 / 5 : ℝ) := by ring
  have h2 : (3 * |Λ'|) * (N : ℝ) ^ (2 / 5 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) :=
    mul_le_mul_of_nonneg_right hlam (Real.rpow_nonneg hx0.le _)
  have h3 : (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have h4 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (2 - 2 * β) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hβ.2])
  have h5 : (N : ℝ) ^ 2 * ChaosF.coreRadius β N ^ 2 = (N : ℝ) ^ (2 - 2 * β) := by
    unfold ChaosF.coreRadius
    rw [← Real.rpow_two (N : ℝ), ← Real.rpow_two ((N : ℝ) ^ (-β)), ← Real.rpow_mul hx0.le,
      ← Real.rpow_add hx0]
    congr 1; ring
  rw [h5, mul_div_assoc]
  linarith [h1, h2, h3, h4]

end ChaosF.Proofs

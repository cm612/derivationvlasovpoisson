module

public import RieszChaos.ProofsB.S5.Normalization.NormalizedRecurrence

/-!
# Tested-particle reductions and good-event form for the parameterized family

This file completes the parameterized S10 chain:

* `trpred_of_S5_addC_tail`: the explicit `N^{-100}` tail form;
* `eq_trpred_good_addC` and `eq_trpred_good_addC_tail`: the good-event form
  with `PredictionGood` and `S9JInput`;
* the reductions at `c = 1`: the old `S10.trpred_of_S5` and
  `S10.eq_trpred_good` statements are the `c = 1` zero-remainder instances;
* the migration at `c = 2`: from a corrected zero-remainder input the old
  `S10` conclusion holds with an extra factor `2` in front of the source and
  propagated term (constant only, no power of `N`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S5AdditiveNorm

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive

/-! ## Tail form -/

theorem trpred_of_S5_addC_tail
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' c : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInputAddC c α T f χ row flow n s N i j Z C0 C0')
    (hC0' : 0 < C0')
    (hrowJ_le : predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i ≤ 1 / 2)
    (htail : C0' * (predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i) ^ n ≤ ((N : ℝ) ^ (-100 : ℝ))) :
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u ≤
        2 * (predictionSource α χ row N i j Z +
          ∑ k ∈ predictionIndexSet i j,
            predictionJ row N (signB row N) flow.Φ s i k Z *
              predictionVerrAddC c α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k)
        + ((N : ℝ) ^ (-100 : ℝ)) * ‖predictionDelta α f s N Z i‖
        + ((N : ℝ) ^ (-100 : ℝ) / C0') * hS5.Rtau := by
  have h := trpred_of_S5_addC hrow hN hn hS5 hrowJ_le htail
  have hrem := tested_remainder_tail_le (rowJ := predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i) (n := n) (R := hS5.Rtau)
    hC0' hS5.Rtau_nonneg htail
  intro u hu
  have hu' := h u hu
  linarith

/-! ## Good-event form -/

/-- Additive counterpart of `S10.eq_trpred_good` for the parameterized
source constant `c`. -/
theorem eq_trpred_good_addC
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {c : ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hS9 : S9JInput α T f χ flow s)
    {r : Fin 2} {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 (signRowOf r) + predictionKappa +
      (-predictionA0 (signRowOf r) + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C0 C0' : ℝ, 0 ≤ C0' → ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N) (Z : Config N),
        PredictionGood C α T f χ flow s N Z →
        ∀ (hS5 : S5VariationInputAddC c α T f χ (signRowOf r) flow n s N i j Z C0 C0'),
        ∀ u ∈ Set.Icc (0 : ℝ) (signH (signRowOf r) N),
          variationSize
              (testedVariation α χ (signRowOf r) flow.Φ n s N i j i n u Z) u ≤
            2 * (predictionSource α χ (signRowOf r) N i j Z +
              ∑ k ∈ predictionIndexSet i j,
                predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z *
                  predictionVerrAddC c α f χ (signRowOf r) N flow.Φ s n i j Z C0
                    hS5.Rdelta k)
            + ((N : ℝ) ^ (-100 : ℝ)) *
                ‖predictionDelta α f s N Z i‖
            + (predictionRowSum
                (fun k p => predictionJ (signRowOf r) N (signB (signRowOf r) N)
                  flow.Φ s k p Z)
                (predictionIndexSet i j) i) ^ n * hS5.Rtau := by
  intro C0 C0' hC0'
  have hrow : IsSignScaleRow (signRowOf r) := by
    fin_cases r
    · simp [signRowOf, IsSignScaleRow]
    · simp [signRowOf, IsSignScaleRow]
  filter_upwards [eventually_good_row_control hC hS9 hn hexp C0' hC0',
    eventually_ge_atTop (1 : ℕ)] with N hctrl hN
  intro i j Z hgood hS5 u hu
  have hcond := hctrl i j Z hgood
  exact trpred_of_S5_addC hrow hN hn hS5 hcond.1 hcond.2 u hu

/-- Good-event bound in the explicit `N^{-100}` tail form. -/
theorem eq_trpred_good_addC_tail
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {c : ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hS9 : S9JInput α T f χ flow s)
    {r : Fin 2} {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 (signRowOf r) + predictionKappa +
      (-predictionA0 (signRowOf r) + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C0 C0' : ℝ, 0 < C0' → ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N) (Z : Config N),
        PredictionGood C α T f χ flow s N Z →
        ∀ (hS5 : S5VariationInputAddC c α T f χ (signRowOf r) flow n s N i j Z C0 C0'),
        ∀ u ∈ Set.Icc (0 : ℝ) (signH (signRowOf r) N),
          variationSize
              (testedVariation α χ (signRowOf r) flow.Φ n s N i j i n u Z) u ≤
            2 * (predictionSource α χ (signRowOf r) N i j Z +
              ∑ k ∈ predictionIndexSet i j,
                predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z *
                  predictionVerrAddC c α f χ (signRowOf r) N flow.Φ s n i j Z C0
                    hS5.Rdelta k)
            + ((N : ℝ) ^ (-100 : ℝ)) *
                ‖predictionDelta α f s N Z i‖
            + ((N : ℝ) ^ (-100 : ℝ) / C0') * hS5.Rtau := by
  intro C0 C0' hC0'
  have hrow : IsSignScaleRow (signRowOf r) := by
    fin_cases r
    · simp [signRowOf, IsSignScaleRow]
    · simp [signRowOf, IsSignScaleRow]
  filter_upwards [eventually_good_row_control hC hS9 hn hexp C0' hC0'.le,
    eventually_ge_atTop (1 : ℕ)] with N hctrl hN
  intro i j Z hgood hS5 u hu
  have hcond := hctrl i j Z hgood
  exact trpred_of_S5_addC_tail hrow hN hn hS5 hC0' hcond.1 hcond.2 u hu

/-! ## Reductions at `c = 1` -/

/-- The `c = 1` zero-remainder instance of `trpred_of_S5_addC` is exactly the
old `S10.trpred_of_S5` conclusion. -/
theorem trpred_of_S5_of_zeroC_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInputAddC 1 α T f χ row flow n s N i j Z C0 C0')
    (hRd : hS5.Rdelta = fun _ => 0) (hRt : hS5.Rtau = 0)
    (hrowJ_le : predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i ≤ 1 / 2)
    (htail : C0' * (predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i) ^ n ≤ ((N : ℝ) ^ (-100 : ℝ))) :
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u ≤
        2 * (predictionSource α χ row N i j Z +
          ∑ k ∈ predictionIndexSet i j,
            predictionJ row N (signB row N) flow.Φ s i k Z *
              predictionVerr α f χ row N flow.Φ s n i j Z C0 k)
        + ((N : ℝ) ^ (-100 : ℝ)) * ‖predictionDelta α f s N Z i‖ := by
  have h := trpred_of_S5_addC hrow hN hn hS5 hrowJ_le htail
  have hfun : predictionVerrAddC 1 α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta =
      predictionVerr α f χ row N flow.Φ s n i j Z C0 := by
    rw [hRd, predictionVerrAddC_one_zero]
  have hsum : ∑ k ∈ predictionIndexSet i j,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrAddC 1 α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k =
      ∑ k ∈ predictionIndexSet i j,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerr α f χ row N flow.Φ s n i j Z C0 k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfun]
  intro u hu
  have hu' := h u hu
  rw [hsum, hRt, mul_zero, add_zero] at hu'
  exact hu'

/-- The `c = 1` zero-remainder good-event theorem is the old
`S10.eq_trpred_good` conclusion. -/
theorem eq_trpred_good_of_zeroC_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hS9 : S9JInput α T f χ flow s)
    {r : Fin 2} {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 (signRowOf r) + predictionKappa +
      (-predictionA0 (signRowOf r) + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C0 C0' : ℝ, 0 ≤ C0' → ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N) (Z : Config N),
        PredictionGood C α T f χ flow s N Z →
        S5VariationInput α T f χ (signRowOf r) flow n s N i j Z C0 C0' →
        ∀ u ∈ Set.Icc (0 : ℝ) (signH (signRowOf r) N),
          variationSize
              (testedVariation α χ (signRowOf r) flow.Φ n s N i j i n u Z) u ≤
            2 * (predictionSource α χ (signRowOf r) N i j Z +
              ∑ k ∈ predictionIndexSet i j,
                predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z *
                  predictionVerr α f χ (signRowOf r) N flow.Φ s n i j Z C0 k)
            + ((N : ℝ) ^ (-100 : ℝ)) *
                ‖predictionDelta α f s N Z i‖ := by
  intro C0 C0' hC0'
  have h := eq_trpred_good_addC (c := 1) hC hS9 hn hexp C0 C0' hC0'
  filter_upwards [h] with N hNok
  intro i j Z hgood hS5 u hu
  have hu' := hNok i j Z hgood (S5VariationInput.toAddC_one hS5) u hu
  simpa [S5VariationInput.toAddC_one, predictionVerrAddC_one_zero] using hu'

/-! ## Migration at `c = 2`: the old S10 conclusion with one extra factor 2 -/

/-- From a corrected zero-remainder input (`c = 2`) the pointwise `eq:trpred`
bound of the old `S10.trpred_of_S5` holds with an extra factor `2` on the
source/propagated term. -/
theorem trpred_of_S5_two_of_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n) (hC0 : 0 ≤ C0)
    (hS5 : S5VariationInputAddC 2 α T f χ row flow n s N i j Z C0 C0')
    (hRd : hS5.Rdelta = fun _ => 0) (hRt : hS5.Rtau = 0)
    (hrowJ_le : predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i ≤ 1 / 2)
    (htail : C0' * (predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i) ^ n ≤ ((N : ℝ) ^ (-100 : ℝ))) :
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u ≤
        4 * (predictionSource α χ row N i j Z +
          ∑ k ∈ predictionIndexSet i j,
            predictionJ row N (signB row N) flow.Φ s i k Z *
              predictionVerr α f χ row N flow.Φ s n i j Z C0 k)
        + ((N : ℝ) ^ (-100 : ℝ)) * ‖predictionDelta α f s N Z i‖ := by
  have h := trpred_of_S5_addC hrow hN hn hS5 hrowJ_le htail
  have hfun : predictionVerrAddC 2 α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta =
      predictionVerrC 2 α f χ row N flow.Φ s n i j Z C0 := by
    rw [hRd, predictionVerrAddC_zero]
  have hsource_nn : 0 ≤ predictionSource α χ row N i j Z := by
    unfold predictionSource
    positivity
  intro u hu
  have hu' := h u hu
  rw [hfun, hRt, mul_zero, add_zero] at hu'
  refine le_trans hu' ?_
  have hsum_le : ∑ k ∈ predictionIndexSet i j,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrC 2 α f χ row N flow.Φ s n i j Z C0 k ≤
      ∑ k ∈ predictionIndexSet i j,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          (2 * predictionVerr α f χ row N flow.Φ s n i j Z C0 k) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hJnn : 0 ≤ predictionJ row N (signB row N) flow.Φ s i k Z :=
      predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
    have hcmp := (predictionVerrC_one_le_and_le_mul (α := α) (T := T) (f := f)
      (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N)
      (i := i) (j := j) (Z := Z) hrow hN hC0 (by norm_num : (1 : ℝ) ≤ 2) k hk).2
    rw [predictionVerrC_one] at hcmp
    exact mul_le_mul_of_nonneg_left hcmp hJnn
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)
  have htwo : ∑ k ∈ predictionIndexSet i j,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          (2 * predictionVerr α f χ row N flow.Φ s n i j Z C0 k) =
      2 * ∑ k ∈ predictionIndexSet i j,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerr α f χ row N flow.Φ s n i j Z C0 k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [htwo] at hmul
  nlinarith [hsource_nn, hmul]

/-- From a corrected zero-remainder input (`c = 2`) the old
`S10.eq_trpred_good` conclusion holds on the good event with an extra
factor `2` on the source/propagated term. -/
theorem eq_trpred_good_two_of_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hS9 : S9JInput α T f χ flow s)
    {r : Fin 2} {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 (signRowOf r) + predictionKappa +
      (-predictionA0 (signRowOf r) + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C0 C0' : ℝ, 0 ≤ C0' → 0 ≤ C0 → ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N) (Z : Config N),
        PredictionGood C α T f χ flow s N Z →
        ∀ (hS5 : S5VariationInputAddC 2 α T f χ (signRowOf r) flow n s N i j Z C0 C0'),
        (hS5.Rdelta = fun _ => (0 : ℝ)) → hS5.Rtau = 0 →
        ∀ u ∈ Set.Icc (0 : ℝ) (signH (signRowOf r) N),
          variationSize
              (testedVariation α χ (signRowOf r) flow.Φ n s N i j i n u Z) u ≤
            4 * (predictionSource α χ (signRowOf r) N i j Z +
              ∑ k ∈ predictionIndexSet i j,
                predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z *
                  predictionVerr α f χ (signRowOf r) N flow.Φ s n i j Z C0 k)
            + ((N : ℝ) ^ (-100 : ℝ)) *
                ‖predictionDelta α f s N Z i‖ := by
  intro C0 C0' hC0' hC0
  have hrow : IsSignScaleRow (signRowOf r) := by
    fin_cases r
    · simp [signRowOf, IsSignScaleRow]
    · simp [signRowOf, IsSignScaleRow]
  filter_upwards [eventually_good_row_control hC hS9 hn hexp C0' hC0',
    eventually_ge_atTop (1 : ℕ)] with N hctrl hN
  intro i j Z hgood hS5 hRd hRt u hu
  have hcond := hctrl i j Z hgood
  exact trpred_of_S5_two_of_zero hrow hN hn hC0 hS5 hRd hRt hcond.1 hcond.2 u hu

end RieszChaos.ProofsB.S5AdditiveNorm

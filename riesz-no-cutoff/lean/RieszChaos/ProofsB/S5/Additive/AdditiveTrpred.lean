module

public import RieszChaos.ProofsB.S5.Additive.AdditiveRecurrence

/-!
# Reductions and good-event form of the additive `trpred`

This file records:

* the exact reduction of the generalized bounds to the old
  `S10.background_bound_of_S5`, `S10.trpred_of_S5` and `S10.eq_trpred_good`
  when the remainders vanish (`Rdelta = 0`, `Rtau = 0`);
* the explicit tail form `rowJ^n Rtau ≤ (N^{-100}/C0') Rtau` under the
  existing `C0' rowJ^n ≤ N^{-100}` tail condition;
* the good-event additive `eq_trpred_good_add` with `PredictionGood` and
  `S9JInput`, uniform both in the configuration and in the centre.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Reduction to the old results at zero remainder -/

theorem background_bound_of_S5_of_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInput α T f χ row flow n s N i j Z C0 C0') :
    ∀ k ∈ predictionIndexSet i j,
      hS5.delta n k ≤
        predictionVerr α f χ row N flow.Φ s n i j Z C0 k := by
  have h := background_bound_of_S5_add hrow hN hn (S5VariationInput.toAdd hS5)
  intro k hk
  have hk' := h k hk
  simpa [S5VariationInput.toAdd, predictionVerrAdd_zero] using hk'

theorem trpred_of_S5_of_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInput α T f χ row flow n s N i j Z C0 C0')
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
  have h := trpred_of_S5_add hrow hN hn (S5VariationInput.toAdd hS5) hrowJ_le htail
  intro u hu
  have hu' := h u hu
  simpa [S5VariationInput.toAdd, predictionVerrAdd_zero] using hu'

/-! ## Tail form of the tested remainder -/

lemma tested_remainder_tail_le {rowJ C0' R : ℝ} {N : ℕ} {n : ℕ}
    (hC0' : 0 < C0') (hR : 0 ≤ R)
    (htail : C0' * rowJ ^ n ≤ (N : ℝ) ^ (-100 : ℝ)) :
    rowJ ^ n * R ≤ ((N : ℝ) ^ (-100 : ℝ) / C0') * R := by
  have h1 : C0' * (rowJ ^ n * R) ≤ (N : ℝ) ^ (-100 : ℝ) * R := by
    have := mul_le_mul_of_nonneg_right htail hR
    nlinarith
  rw [← mul_assoc] at h1
  have h2 : rowJ ^ n * R ≤ ((N : ℝ) ^ (-100 : ℝ) * R) / C0' :=
    (le_div_iff₀ hC0').mpr (by nlinarith)
  calc rowJ ^ n * R ≤ ((N : ℝ) ^ (-100 : ℝ) * R) / C0' := h2
    _ = ((N : ℝ) ^ (-100 : ℝ) / C0') * R := by ring

theorem trpred_of_S5_add_tail
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInputAdd α T f χ row flow n s N i j Z C0 C0')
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
              predictionVerrAdd α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k)
        + ((N : ℝ) ^ (-100 : ℝ)) * ‖predictionDelta α f s N Z i‖
        + ((N : ℝ) ^ (-100 : ℝ) / C0') * hS5.Rtau := by
  have h := trpred_of_S5_add hrow hN hn hS5 hrowJ_le htail
  have hrem := tested_remainder_tail_le (rowJ := predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i) (n := n) (R := hS5.Rtau)
    hC0' hS5.Rtau_nonneg htail
  intro u hu
  have hu' := h u hu
  linarith

/-! ## Uniform good-row control and the additive `eq_trpred_good` -/

/-- The eventual row control used by `eq_trpred_good`, extracted as a
standalone lemma. -/
lemma eventually_good_row_control
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hS9 : S9JInput α T f χ flow s)
    {r : Fin 2} {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 (signRowOf r) + predictionKappa +
      (-predictionA0 (signRowOf r) + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C0' : ℝ, 0 ≤ C0' → ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N) (Z : Config N),
        PredictionGood C α T f χ flow s N Z →
        predictionRowSum
            (fun k p => predictionJ (signRowOf r) N (signB (signRowOf r) N)
              flow.Φ s k p Z)
            (predictionIndexSet i j) i ≤ 1 / 2 ∧
          C0' * (predictionRowSum
            (fun k p => predictionJ (signRowOf r) N (signB (signRowOf r) N)
              flow.Φ s k p Z)
            (predictionIndexSet i j) i) ^ n ≤ ((N : ℝ) ^ (-100 : ℝ)) := by
  intro C0' hC0'
  obtain ⟨K, hK0, hK⟩ := hS9.le_H
  have hrow : IsSignScaleRow (signRowOf r) := by
    fin_cases r
    · simp [signRowOf, IsSignScaleRow]
    · simp [signRowOf, IsSignScaleRow]
  have hKC : 0 ≤ K * C := mul_nonneg hK0 hC
  filter_upwards [eventually_rowJ_le_half_and_tail (row := signRowOf r) hrow hKC hC0' hn hexp,
    eventually_ge_atTop (1 : ℕ)] with N hrowtail hN
  intro i j Z hgood
  have hrow0' : predictionRowSum
      (fun k p => predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s k p Z)
      (predictionIndexSet i j) i ≤ K * (C * predictionTarget (signRowOf r) N 0) := by
    have hset : predictionRadii (signRowOf r) N 0 = signB (signRowOf r) N :=
      predictionRadii_zero (signRowOf r) N
    have hsum : ∑ k ∈ predictionIndexSet i j,
          predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z ≤
        ∑ k ∈ predictionIndexSet i j,
          K * predictionH (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact hK (signRowOf r) hrow N hN (signB (signRowOf r) N) (by
        rw [← hset]
        exact (isS2Radius_iff_exists_fin2 (signRowOf r) N _).mpr ⟨0, rfl⟩) i k Z
    unfold predictionRowSum
    calc ∑ k ∈ predictionIndexSet i j,
          predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z
        ≤ ∑ k ∈ predictionIndexSet i j,
            K * predictionH (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z := hsum
      _ = K * (∑ k ∈ predictionIndexSet i j,
            predictionH (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z) := by
            rw [Finset.mul_sum]
      _ ≤ K * (C * predictionTarget (signRowOf r) N 0) := by
            refine mul_le_mul_of_nonneg_left ?_ hK0
            have hsetidx : predictionIndexSet i j = predictionOmitIndex i j j := by
              ext l
              simp only [predictionIndexSet, predictionOmitIndex, Finset.mem_erase,
                Finset.mem_filter, Finset.mem_univ, true_and]
              tauto
            have hH := prediction_good_row_bound hC flow s N Z hgood r 0 i j j
            have heq : predictionHSum (signRowOf r) N (predictionRadii (signRowOf r) N 0)
                flow.Φ s i j j Z =
                ∑ k ∈ predictionIndexSet i j,
                  predictionH (signRowOf r) N (predictionRadii (signRowOf r) N 0)
                    flow.Φ s i k Z := by
              unfold predictionHSum; rw [hsetidx]
            rw [heq, hset] at hH
            exact hH
  have hrowJ_nn : 0 ≤ predictionRowSum
      (fun k p => predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s k p Z)
      (predictionIndexSet i j) i := by
    unfold predictionRowSum
    refine Finset.sum_nonneg fun k _ => ?_
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
  exact hrowtail _ hrowJ_nn hrow0'

/-- Additive counterpart of `S10.eq_trpred_good`: on the good event, the
tested variation is bounded by the propagated background error
`predictionVerrAdd` and the explicit tested remainder `rowJ^n Rtau`. -/
theorem eq_trpred_good_add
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
        ∀ (hS5 : S5VariationInputAdd α T f χ (signRowOf r) flow n s N i j Z C0 C0'),
        ∀ u ∈ Set.Icc (0 : ℝ) (signH (signRowOf r) N),
          variationSize
              (testedVariation α χ (signRowOf r) flow.Φ n s N i j i n u Z) u ≤
            2 * (predictionSource α χ (signRowOf r) N i j Z +
              ∑ k ∈ predictionIndexSet i j,
                predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z *
                  predictionVerrAdd α f χ (signRowOf r) N flow.Φ s n i j Z C0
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
  exact trpred_of_S5_add hrow hN hn hS5 hcond.1 hcond.2 u hu

/-- Good-event additive bound in the explicit `N^{-100}` tail form. -/
theorem eq_trpred_good_add_tail
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hS9 : S9JInput α T f χ flow s)
    {r : Fin 2} {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 (signRowOf r) + predictionKappa +
      (-predictionA0 (signRowOf r) + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C0 C0' : ℝ, 0 < C0' → ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N) (Z : Config N),
        PredictionGood C α T f χ flow s N Z →
        ∀ (hS5 : S5VariationInputAdd α T f χ (signRowOf r) flow n s N i j Z C0 C0'),
        ∀ u ∈ Set.Icc (0 : ℝ) (signH (signRowOf r) N),
          variationSize
              (testedVariation α χ (signRowOf r) flow.Φ n s N i j i n u Z) u ≤
            2 * (predictionSource α χ (signRowOf r) N i j Z +
              ∑ k ∈ predictionIndexSet i j,
                predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z *
                  predictionVerrAdd α f χ (signRowOf r) N flow.Φ s n i j Z C0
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
  exact trpred_of_S5_add_tail hrow hN hn hS5 hC0' hcond.1 hcond.2 u hu

/-- The additive good-event bound at zero remainder is exactly the old
`S10.eq_trpred_good` conclusion. -/
theorem eq_trpred_good_of_zero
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
  have h := eq_trpred_good_add hC hS9 hn hexp C0 C0' hC0'
  filter_upwards [h] with N hNok
  intro i j Z hgood hS5 u hu
  have hu' := hNok i j Z hgood (S5VariationInput.toAdd hS5) u hu
  simpa [S5VariationInput.toAdd, predictionVerrAdd_zero] using hu'

end RieszChaos.ProofsB.S5Additive

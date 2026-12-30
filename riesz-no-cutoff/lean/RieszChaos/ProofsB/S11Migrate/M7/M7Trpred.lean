module

public import RieszChaos.ProofsB.S11Migrate.M7.M7VariationCore
public import RieszChaos.ProofsB.S10.Corrected.Defs

/-!
# m7: corrected `eq:trpred` from the corrected variation structure

This is the corrected-space-time analogue of `S10.trpred_of_S5` for the
corrected interface `M7VariationInputJK c K`: the source term in the tested
recurrence carries the factor `c`, so the geometric-series factor `2` of
`trpred_of_S5` yields the constant `2` in front of
`m7TrpredRHSJK c K := c * predictionSource + ∑_k J^K_{ik} Verr^K_k`.
For the minimal choice `c = 2` the coefficient on `predictionSource` is `4`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- The `J^K`-analogue of `predictionVerr` with source constant `c`. -/
noncomputable def m7PredictionVerrJK (c K : ℝ) (α : ℝ) (f : ℝ → Phase → ℝ)
    (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (n : ℕ) (i j : Fin N) (Z : Config N) (C0 : ℝ) : Fin N → ℝ :=
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := fun k p => predictionJK K row N (signB row N) Φ s k p Z
  let J1 : Fin N → Fin N → ℝ := fun k p => predictionJK K row N (signBPrime row N) Φ s k p Z
  let Wb : Fin N → ℝ := fun k => predictionW α χ row N (signB row N) i j k Z
  let Wbp : Fin N → ℝ := fun k => predictionW α χ row N (signBPrime row N) i j k Z
  let Δ : Fin N → ℝ := fun k => ‖predictionDelta α f s N Z k‖
  fun k => c * (Wbp k +
      predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k)
    + C0 * predictionBStar J1 I
        (predictionBStarPow J0 I (n - 1) Δ) k

/-- The corrected `trpredRHS`: `c * predictionSource` plus the propagated
background error with `J^K`. -/
noncomputable def m7TrpredRHSJK (c K : ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ)
    (χ : ℝ → ℝ) (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) (Z : Config N) (C0 : ℝ) : ℝ :=
  c * predictionSource α χ row N i j Z +
    ∑ k ∈ predictionIndexSet i j,
      predictionJK K row N (signB row N) flow.Φ s i k Z *
        m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k

lemma m7_predictionBStarPow_const_mul {N : ℕ} (J : Fin N → Fin N → ℝ)
    (I : Finset (Fin N)) (c : ℝ) (v : Fin N → ℝ) (r : ℕ) :
    predictionBStarPow J I r (fun k => c * v k) =
      fun k => c * predictionBStarPow J I r v k := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change predictionBStar J I (predictionBStarPow J I r (fun k => c * v k)) = _
      rw [ih, predictionBStar_smul]
      funext k
      rfl

/-- Background recurrence with `J^K` and source factor `c`. -/
theorem m7_background_bound_of_variation
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {c K C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n) (hK : 0 ≤ K)
    (hS5 : M7VariationInputJK c K α T f χ row flow n s N i j Z C0 C0') :
    ∀ k ∈ predictionIndexSet i j,
      hS5.delta n k ≤
        m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k := by
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ :=
    fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z
  let J1 : Fin N → Fin N → ℝ :=
    fun k p => predictionJK K row N (signBPrime row N) flow.Φ s k p Z
  let Wb : Fin N → ℝ :=
    fun k => predictionW α χ row N (signB row N) i j k Z
  let Wbp : Fin N → ℝ :=
    fun k => predictionW α χ row N (signBPrime row N) i j k Z
  let Δ : Fin N → ℝ := fun k => ‖predictionDelta α f s N Z k‖
  have hJ0nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p := by
    intro k p hk hp
    exact predictionJK_nonneg hK hrow hN (Or.inl rfl) flow.Φ s k p Z
  have hJ1nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p := by
    intro k p hk hp
    exact predictionJK_nonneg hK hrow hN (Or.inr rfl) flow.Φ s k p Z
  have hzero : ∀ k ∈ I, hS5.delta 0 k ≤ C0 * Δ k := by
    intro k hk
    simpa [Δ] using hS5.delta_zero k hk
  have hcoarse : ∀ t < n - 1, ∀ k ∈ I,
      hS5.delta (t + 1) k ≤ c * Wb k + predictionBStar J0 I (hS5.delta t) k := by
    intro t ht k hk
    simpa [Wb, J0, I] using hS5.delta_coarse t ht k hk
  have hfinal : ∀ k ∈ I,
      hS5.delta n k ≤ c * Wbp k + predictionBStar J1 I (hS5.delta (n - 1)) k := by
    intro k hk
    simpa [Wbp, J1, I] using hS5.delta_final k hk
  have hbd := background_bound_of_iterate (J0 := J0) (J1 := J1) (I := I)
    hJ0nn hJ1nn (fun p => c * Wb p) (fun k => c * Wbp k) Δ C0 hS5.delta n hn
    hzero hcoarse hfinal
  have hpull : (fun p => ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow J0 I r (fun q => c * Wb q) p) =
      fun p => c * ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r Wb p := by
    funext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h := congrFun (m7_predictionBStarPow_const_mul J0 I c Wb r) p
    simpa using h
  have hBpull : predictionBStar J1 I
      (fun p => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow J0 I r (fun q => c * Wb q) p) =
      fun k => c * predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1),
          predictionBStarPow J0 I r Wb p) k := by
    rw [hpull, predictionBStar_smul]
  intro k hk
  have hkbd := hbd k hk
  have hfun := congrFun hBpull k
  unfold m7PredictionVerrJK
  dsimp only [I, J0, J1, Wb, Wbp, Δ]
  rw [hfun] at hkbd
  linarith

/-- Pointwise bound on the actual background `mathcalTs` variation at the
final background iterate, with `J^K`. -/
theorem m7_background_variation_le_Verr
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {c K C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n) (hK : 0 ≤ K)
    (hS5 : M7VariationInputJK c K α T f χ row flow n s N i j Z C0 C0') :
    ∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize
          (backgroundVariationTs α T χ row flow.Φ n s N i j n k u Z) u ≤
        m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k := by
  intro k hk u hu
  exact le_trans (hS5.delta_bounds n k hk u hu)
    (m7_background_bound_of_variation hrow hN hn hK hS5 k hk)

/-- Corrected space-time `eq:trpred` from `M7VariationInputJK c K`. -/
theorem m7_trpred_of_variation
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {c K C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n) (hK : 0 ≤ K)
    (hc : 0 ≤ c)
    (hS5 : M7VariationInputJK c K α T f χ row flow n s N i j Z C0 C0')
    (hrowJ_le : predictionRowSum
      (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i ≤ 1 / 2)
    (htail : C0' * (predictionRowSum
      (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i) ^ n ≤ ((N : ℝ) ^ (-100 : ℝ))) :
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize
          (testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u ≤
        2 * m7TrpredRHSJK c K α T f χ row flow n s N i j Z C0 +
          ((N : ℝ) ^ (-100 : ℝ)) * ‖predictionDelta α f s N Z i‖ := by
  let I := predictionIndexSet i j
  let Jb : Fin N → Fin N → ℝ :=
    fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z
  let rowJ : ℝ := predictionRowSum Jb I i
  let Δi : ℝ := ‖predictionDelta α f s N Z i‖
  have hJrow_nn : 0 ≤ rowJ := by
    unfold rowJ predictionRowSum
    refine Finset.sum_nonneg fun k hk => ?_
    exact predictionJK_nonneg hK hrow hN (Or.inl rfl) flow.Φ s i k Z
  have hgeom : (∑ r ∈ Finset.range n, rowJ ^ r) ≤ 2 :=
    geom_sum_le_two hJrow_nn hrowJ_le n
  have hsum_delta_nn : 0 ≤ ∑ k ∈ I,
      predictionJK K row N (signB row N) flow.Φ s i k Z * hS5.delta n k := by
    refine Finset.sum_nonneg fun k hk => ?_
    exact mul_nonneg (predictionJK_nonneg hK hrow hN (Or.inl rfl) flow.Φ s i k Z)
      (hS5.delta_nonneg n k hk)
  have hsource_nn : 0 ≤ predictionSource α χ row N i j Z := by
    unfold predictionSource
    positivity
  have hS_nn : 0 ≤ c * predictionSource α χ row N i j Z +
      ∑ k ∈ I, predictionJK K row N (signB row N) flow.Φ s i k Z *
        hS5.delta n k := by
    exact add_nonneg (mul_nonneg hc hsource_nn) hsum_delta_nn
  have hit := tested_recurrence_iterate
    (c * predictionSource α χ row N i j Z +
      ∑ k ∈ I, predictionJK K row N (signB row N) flow.Φ s i k Z *
        hS5.delta n k)
    (C0' * Δi) rowJ n hS5.tau hJrow_nn
    (by simpa [Δi] using hS5.tau_zero)
    (fun t ht => by
      simpa [rowJ, Jb, I] using hS5.tau_step t ht)
    n le_rfl
  have hdelta_le_verr : ∀ k ∈ I, hS5.delta n k ≤
      m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k :=
    m7_background_bound_of_variation hrow hN hn hK hS5
  have hsum_le : ∑ k ∈ I,
        predictionJK K row N (signB row N) flow.Φ s i k Z * hS5.delta n k ≤
      ∑ k ∈ I,
        predictionJK K row N (signB row N) flow.Φ s i k Z *
          m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k := by
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_left (hdelta_le_verr k hk)
      (predictionJK_nonneg hK hrow hN (Or.inl rfl) flow.Φ s i k Z)
  have hS_le : c * predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJK K row N (signB row N) flow.Φ s i k Z *
          hS5.delta n k ≤
      c * predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJK K row N (signB row N) flow.Φ s i k Z *
          m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k := by
    linarith [hsum_le]
  have hfirst : (∑ r ∈ Finset.range n, rowJ ^ r) *
        (c * predictionSource α χ row N i j Z +
          ∑ k ∈ I, predictionJK K row N (signB row N) flow.Φ s i k Z *
            hS5.delta n k) ≤
      2 * (c * predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJK K row N (signB row N) flow.Φ s i k Z *
          hS5.delta n k) := by
    have hm := mul_le_mul_of_nonneg_right hgeom hS_nn
    linarith
  have hsecond : rowJ ^ n * (C0' * Δi) ≤
      ((N : ℝ) ^ (-100 : ℝ)) * Δi := by
    have hDelta_nn : 0 ≤ Δi := norm_nonneg _
    calc rowJ ^ n * (C0' * Δi)
        = (C0' * rowJ ^ n) * Δi := by ring_nf
      _ ≤ ((N : ℝ) ^ (-100 : ℝ)) * Δi :=
          mul_le_mul_of_nonneg_right (by simpa [rowJ, Jb, I] using htail)
            hDelta_nn
  have hbound_tau : hS5.tau n ≤
      2 * (c * predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJK K row N (signB row N) flow.Φ s i k Z *
          m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k)
        + ((N : ℝ) ^ (-100 : ℝ)) * Δi := by
    calc hS5.tau n
        ≤ (∑ r ∈ Finset.range n, rowJ ^ r) *
            (c * predictionSource α χ row N i j Z +
              ∑ k ∈ I, predictionJK K row N (signB row N) flow.Φ s i k Z *
                hS5.delta n k) + rowJ ^ n * (C0' * Δi) := by
              simpa [Δi] using hit
      _ ≤ 2 * (c * predictionSource α χ row N i j Z +
            ∑ k ∈ I, predictionJK K row N (signB row N) flow.Φ s i k Z *
              hS5.delta n k) + ((N : ℝ) ^ (-100 : ℝ)) * Δi := by
            linarith [hfirst, hsecond]
      _ ≤ 2 * (c * predictionSource α χ row N i j Z +
            ∑ k ∈ I, predictionJK K row N (signB row N) flow.Φ s i k Z *
              m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k)
            + ((N : ℝ) ^ (-100 : ℝ)) * Δi := by
            have : 2 * (c * predictionSource α χ row N i j Z +
                ∑ k ∈ I, predictionJK K row N (signB row N) flow.Φ s i k Z *
                  hS5.delta n k) ≤
                2 * (c * predictionSource α χ row N i j Z +
                  ∑ k ∈ I, predictionJK K row N (signB row N) flow.Φ s i k Z *
                    m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k) :=
              mul_le_mul_of_nonneg_left hS_le (by norm_num)
            linarith
  intro u hu
  have htau := hS5.tau_bounds n u hu
  have hrhs : 2 * (c * predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJK K row N (signB row N) flow.Φ s i k Z *
          m7PredictionVerrJK c K α f χ row N flow.Φ s n i j Z C0 k) +
        ((N : ℝ) ^ (-100 : ℝ)) * Δi =
      2 * m7TrpredRHSJK c K α T f χ row flow n s N i j Z C0 +
        ((N : ℝ) ^ (-100 : ℝ)) * ‖predictionDelta α f s N Z i‖ := by
    unfold m7TrpredRHSJK
    dsimp only [I, Δi]
  exact le_trans htau (le_trans hbound_tau hrhs.le)

end RieszChaos.ProofsB.S11Migrate.M7

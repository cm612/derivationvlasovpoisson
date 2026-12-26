module

public import RieszChaos.ProofsB.S5.Additive.AdditiveTrpred
public import RieszChaos.ProofsB.S5.Normalization.NormalizedCompare

/-!
# Generalized S10 recurrence for the parameterized source constant

This file repeats the additive recurrence algebra of
`ProofsB/S5/Additive/AdditiveRecurrence.lean` with the source constant `c`:

* `background_bound_of_iterate_addC`: unrolling of
  `seq (t+1) ≤ c W + B_0^* seq t`, `seq n ≤ c W' + B_1^* seq (n-1)`
  with initial datum `D0 Δ + R`;
* `background_bound_of_S5_addC` and `background_variation_le_Verr_addC`:
  the propagated error `predictionVerrAddC c` dominates the final
  background variation of `S5VariationInputAddC c`;
* `trpred_of_S5_addC`: the tested-particle bound `eq:trpred` in its
  remainder form.

Nothing here is specific to `c = 2`; `c = 1` reproduces the old statements
definitionally (see `NormalizedTrpred.lean`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S5AdditiveNorm

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive

/-! ## Pushing a scalar through `B^*` and its powers -/

/-- `B_1^* (∑_r (B_0^*)^r (c • W)) = c • B_1^* (∑_r (B_0^*)^r W)`. -/
lemma bstar_sum_pow_smul {N : ℕ} (J0 J1 : Fin N → Fin N → ℝ) (I : Finset (Fin N))
    (c : ℝ) (W : Fin N → ℝ) (m : ℕ) (k : Fin N) :
    predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range m, predictionBStarPow J0 I r (fun q => c * W q) p) k =
      c * predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range m, predictionBStarPow J0 I r W p) k := by
  have hfun : (fun p => ∑ r ∈ Finset.range m,
        predictionBStarPow J0 I r (fun q => c * W q) p) =
      fun p => c * (∑ r ∈ Finset.range m, predictionBStarPow J0 I r W p) := by
    funext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact congrFun (predictionBStarPow_smul_vec J0 I r c W) p
  rw [hfun]
  exact congrFun (predictionBStar_smul J1 I c
    (fun p => ∑ r ∈ Finset.range m, predictionBStarPow J0 I r W p)) k

/-! ## Unrolling the background recurrence -/

/-- Unrolling of the background recurrence with source constant `c`. -/
theorem background_bound_of_iterate_addC
    {N : ℕ} {J0 J1 : Fin N → Fin N → ℝ} {I : Finset (Fin N)}
    (hJ0 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p)
    (hJ1 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p)
    (Wb Wbp Δ R : Fin N → ℝ) (D0 c : ℝ) (seq : ℕ → Fin N → ℝ) (n : ℕ) (hn : 2 ≤ n)
    (hzero : ∀ k ∈ I, seq 0 k ≤ D0 * Δ k + R k)
    (hstep : ∀ t < n - 1, ∀ k ∈ I,
      seq (t + 1) k ≤ c * Wb k + predictionBStar J0 I (seq t) k)
    (hfinal : ∀ k ∈ I, seq n k ≤ c * Wbp k + predictionBStar J1 I (seq (n - 1)) k) :
    ∀ k ∈ I, seq n k ≤
      c * (Wbp k + predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k)
      + D0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k
      + predictionBStar J1 I (predictionBStarPow J0 I (n - 1) R) k := by
  have h := background_bound_of_iterate_add (J0 := J0) (J1 := J1) (I := I)
    hJ0 hJ1 (fun k => c * Wb k) (fun k => c * Wbp k) Δ R D0 seq n hn hzero
    (fun t ht k hk => hstep t ht k hk)
    (fun k hk => hfinal k hk)
  intro k hk
  have hk' := h k hk
  have hbr := bstar_sum_pow_smul (J0 := J0) (J1 := J1) (I := I) (c := c) (W := Wb)
    (m := n - 1) (k := k)
  rw [hbr] at hk'
  calc seq n k
      ≤ c * Wbp k + c * predictionBStar J1 I
            (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k
          + D0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k
          + predictionBStar J1 I (predictionBStarPow J0 I (n - 1) R) k := hk'
    _ = c * (Wbp k + predictionBStar J1 I
            (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k)
          + D0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k
          + predictionBStar J1 I (predictionBStarPow J0 I (n - 1) R) k := by ring

/-- The propagated background error with constant `c` dominates the final
background variation of `S5VariationInputAddC c`. -/
theorem background_bound_of_S5_addC
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' c : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInputAddC c α T f χ row flow n s N i j Z C0 C0') :
    ∀ k ∈ predictionIndexSet i j,
      hS5.delta n k ≤
        predictionVerrAddC c α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k := by
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ :=
    fun k p => predictionJ row N (signB row N) flow.Φ s k p Z
  let J1 : Fin N → Fin N → ℝ :=
    fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z
  let Wb : Fin N → ℝ :=
    fun k => predictionW α χ row N (signB row N) i j k Z
  let Wbp : Fin N → ℝ :=
    fun k => predictionW α χ row N (signBPrime row N) i j k Z
  let Δ : Fin N → ℝ := fun k => ‖predictionDelta α f s N Z k‖
  have hJ0nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p := by
    intro k p hk hp
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z
  have hJ1nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p := by
    intro k p hk hp
    exact predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k p Z
  have hzero : ∀ k ∈ I, hS5.delta 0 k ≤ C0 * Δ k + hS5.Rdelta k := by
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
  have hbd := background_bound_of_iterate_addC hJ0nn hJ1nn Wb Wbp Δ hS5.Rdelta C0 c
    hS5.delta n hn hzero hcoarse hfinal
  intro k hk
  have hkbd := hbd k hk
  unfold predictionVerrAddC predictionVerrC
  simpa [I, J0, J1, Wb, Wbp, Δ] using hkbd

/-- Pointwise bound on the actual final background variation with the
additive remainder. -/
theorem background_variation_le_Verr_addC
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' c : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInputAddC c α T f χ row flow n s N i j Z C0 C0') :
    ∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariation α χ row flow.Φ n s N i j n k u Z) u ≤
        predictionVerrAddC c α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k := by
  intro k hk u hu
  exact le_trans (hS5.delta_bounds n k hk u hu)
    (background_bound_of_S5_addC hrow hN hn hS5 k hk)

/-! ## The tested-particle recurrence with constant `c` -/

/-- The generalized tested-particle variation bound `eq:trpred` with the
initial remainder `Rtau` propagated as `rowJ^n Rtau`, and the background
remainder propagated in `predictionVerrAddC c`. -/
theorem trpred_of_S5_addC
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' c : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInputAddC c α T f χ row flow n s N i j Z C0 C0')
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
        + (predictionRowSum
            (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) i) ^ n * hS5.Rtau := by
  let I := predictionIndexSet i j
  let Jb : Fin N → Fin N → ℝ :=
    fun k p => predictionJ row N (signB row N) flow.Φ s k p Z
  let rowJ : ℝ := predictionRowSum Jb I i
  let Δi : ℝ := ‖predictionDelta α f s N Z i‖
  have hJrow_nn : 0 ≤ rowJ := by
    unfold rowJ predictionRowSum
    refine Finset.sum_nonneg fun k hk => ?_
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
  have hgeom : (∑ r ∈ Finset.range n, rowJ ^ r) ≤ 2 :=
    geom_sum_le_two hJrow_nn hrowJ_le n
  have hsum_delta_nn : 0 ≤ ∑ k ∈ I,
      predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k := by
    refine Finset.sum_nonneg fun k hk => ?_
    exact mul_nonneg (predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z)
      (hS5.delta_nonneg n k hk)
  have hsource_nn : 0 ≤ predictionSource α χ row N i j Z := by
    unfold predictionSource
    positivity
  have hS_nn : 0 ≤ predictionSource α χ row N i j Z +
      ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k :=
    add_nonneg hsource_nn hsum_delta_nn
  have hit := tested_recurrence_iterate_add
    (predictionSource α χ row N i j Z +
      ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k)
    (C0' * Δi) hS5.Rtau rowJ n hS5.tau hJrow_nn
    (by simpa [Δi] using hS5.tau_zero)
    (fun t ht => by
      simpa [rowJ, Jb, I] using hS5.tau_step t ht)
    n le_rfl
  have hdelta_le_verr : ∀ k ∈ I, hS5.delta n k ≤
      predictionVerrAddC c α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k :=
    background_bound_of_S5_addC hrow hN hn hS5
  have hsum_le : ∑ k ∈ I,
        predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k ≤
      ∑ k ∈ I,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrAddC c α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k := by
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_left (hdelta_le_verr k hk)
      (predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z)
  have hS_le : predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k ≤
      predictionSource α χ row N i j Z +
        ∑ k ∈ I,
          predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrAddC c α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k := by
    linarith [hsum_le]
  have hfirst : (∑ r ∈ Finset.range n, rowJ ^ r) *
        (predictionSource α χ row N i j Z +
          ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k) ≤
      2 * (predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k) := by
    have hm := mul_le_mul_of_nonneg_right hgeom hS_nn
    linarith
  have hsecond : rowJ ^ n * (C0' * Δi) ≤ ((N : ℝ) ^ (-100 : ℝ)) * Δi := by
    have hDelta_nn : 0 ≤ Δi := norm_nonneg _
    calc rowJ ^ n * (C0' * Δi)
        = (C0' * rowJ ^ n) * Δi := by ring_nf
      _ ≤ ((N : ℝ) ^ (-100 : ℝ)) * Δi :=
          mul_le_mul_of_nonneg_right (by simpa [rowJ, Jb, I] using htail) hDelta_nn
  have hbound_tau : hS5.tau n ≤
      2 * (predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrAddC c α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k)
        + ((N : ℝ) ^ (-100 : ℝ)) * Δi + rowJ ^ n * hS5.Rtau := by
    calc hS5.tau n
        ≤ (∑ r ∈ Finset.range n, rowJ ^ r) *
            (predictionSource α χ row N i j Z +
              ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
                hS5.delta n k) + rowJ ^ n * (C0' * Δi) +
            rowJ ^ n * hS5.Rtau := hit
      _ ≤ 2 * (predictionSource α χ row N i j Z +
            ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
              hS5.delta n k) + ((N : ℝ) ^ (-100 : ℝ)) * Δi +
            rowJ ^ n * hS5.Rtau := by linarith [hfirst, hsecond]
      _ ≤ 2 * (predictionSource α χ row N i j Z +
            ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
              predictionVerrAddC c α f χ row N flow.Φ s n i j Z C0 hS5.Rdelta k)
            + ((N : ℝ) ^ (-100 : ℝ)) * Δi + rowJ ^ n * hS5.Rtau := by
            have h2 := mul_le_mul_of_nonneg_left hS_le (by norm_num : (0 : ℝ) ≤ 2)
            linarith
  intro u hu
  exact le_trans (hS5.tau_bounds n u hu) hbound_tau

end RieszChaos.ProofsB.S5AdditiveNorm

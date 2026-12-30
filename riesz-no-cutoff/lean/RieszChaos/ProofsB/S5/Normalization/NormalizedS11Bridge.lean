module

public import RieszChaos.ProofsB.S11Det
public import RieszChaos.ProofsB.S5.Normalization.NormalizedCompare

/-!
# Bridge to the S11 decomposition

The corrected propagated error `predictionVerrC 2` differs from the old
`predictionVerr` by one extra copy of its two source terms.  This file shows
that the S11 decomposition survives with the expected constant:

* `predictionVerrC_two_le_two_mul_soft_add_bare`:
  `predictionVerrC 2 ≤ 2 * (predictionVerrSoft + predictionVerrBare)`
  on the prediction set (from `S11.predictionVerr_le_soft_add_bare`);
* `trpredRHSC` is the `eq:trpred` right hand side built from
  `predictionVerrC`; at `c = 1` it is the S11 `trpredRHS`, and at `c = 2` it
  is bounded by `2 * (trpredSoft + trpredBare)`;
* `predictionVerrNoJ` (the `j`-independent propagated error used by
  `eq:row`) gets its `NoJ` analogue `predictionVerrNoJC`, with the same
  factor-two comparison.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S5AdditiveNorm

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive
open RieszChaos.ProofsB.S11

/-- The corrected error is dominated by twice the soft plus bare parts. -/
theorem predictionVerrC_two_le_two_mul_soft_add_bare
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) (hij : i ≠ j) :
    ∀ k ∈ predictionIndexSet i j,
      predictionVerrC 2 α f χ row N flow.Φ s n i j Z C0 k ≤
        2 * (predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k +
             predictionVerrBare α χ row N flow.Φ s n i j Z C0 k) := by
  intro k hk
  have hcomp := (predictionVerrC_one_le_and_le_mul (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N)
    (i := i) (j := j) (Z := Z) hrow hN hC0 (by norm_num : (1 : ℝ) ≤ 2) k hk).2
  rw [predictionVerrC_one] at hcomp
  have hdet := predictionVerr_le_soft_add_bare (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N)
    (i := i) (j := j) (Z := Z) (C0 := C0) hrow hN hC0 hij k hk
  have hmul := mul_le_mul_of_nonneg_left hdet (by norm_num : (0 : ℝ) ≤ 2)
  exact le_trans hcomp hmul

/-- The `eq:trpred` right hand side with source constant `c`. -/
noncomputable def trpredRHSC (c : ℝ) (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (C0 : ℝ) : ℝ :=
  predictionSource α χ row N i j Z +
    ∑ k ∈ predictionIndexSet i j,
      predictionJ row N (signB row N) Φ s i k Z *
        predictionVerrC c α f χ row N Φ s n i j Z C0 k

lemma trpredRHSC_one {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ} :
    trpredRHSC 1 α f χ row N flow.Φ s n i j Z C0 =
      trpredRHS α T f χ row flow n s N i j Z C0 := by
  unfold trpredRHSC trpredRHS
  simp only [predictionVerrC_one]

/-- At `c = 2` the corrected `eq:trpred` right hand side is at most twice the
soft plus bare parts. -/
theorem trpredRHSC_two_le_two_mul_soft_add_bare
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) (hij : i ≠ j) :
    trpredRHSC 2 α f χ row N flow.Φ s n i j Z C0 ≤
      2 * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
           trpredBare α f χ row N flow.Φ s n i j Z C0) := by
  have hEq := trpredRHSC_one (α := α) (T := T) (f := f) (χ := χ) (row := row)
    (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j) (Z := Z) (C0 := C0)
  have hsource_nn : 0 ≤ predictionSource α χ row N i j Z := by
    unfold predictionSource
    positivity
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
  have htwo : ∑ k ∈ predictionIndexSet i j,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          (2 * predictionVerr α f χ row N flow.Φ s n i j Z C0 k) =
      2 * ∑ k ∈ predictionIndexSet i j,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerr α f χ row N flow.Φ s n i j Z C0 k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h1 : trpredRHSC 2 α f χ row N flow.Φ s n i j Z C0 ≤
      2 * trpredRHS α T f χ row flow n s N i j Z C0 := by
    unfold trpredRHSC
    rw [← hEq]
    unfold trpredRHSC
    simp only [predictionVerrC_one]
    rw [htwo] at hsum_le
    nlinarith [hsource_nn, hsum_le]
  have h2 := trpredRHS_le_soft_add_bare (α := α) (T := T) (f := f) (χ := χ)
    (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
    (Z := Z) (C0 := C0) hrow hN hC0 hij
  have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
  exact le_trans h1 h3

/-- The `j`-independent propagated error with source constant `c`. -/
noncomputable def predictionVerrNoJC (c : ℝ) (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (Cdelta : ℝ) : Fin N → ℝ :=
  let I := predictionIndexSet i j
  let J0 := predictionJMatrix row N (signB row N) Φ s Z
  let J1 := predictionJMatrix row N (signBPrime row N) Φ s Z
  let Wb : Fin N → ℝ := fun k => predictionWNoJ α χ row N (signB row N) i j k Z
  let Wbp : Fin N → ℝ := fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z
  let Δ : Fin N → ℝ := fun k => ‖predictionDelta α f s N Z k‖
  fun k => c * (Wbp k +
      predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k)
    + Cdelta * predictionBStar J1 I
        (predictionBStarPow J0 I (n - 1) Δ) k

lemma predictionVerrNoJC_one (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (Cdelta : ℝ) :
    predictionVerrNoJC 1 α f χ row N Φ s n i j Z Cdelta =
      predictionVerrNoJ α f χ row N Φ s n i j Z Cdelta := by
  funext k
  simp [predictionVerrNoJC, predictionVerrNoJ, one_mul]

/-- The corrected `NoJ` error is at most twice the old one. -/
theorem predictionVerrNoJC_two_le_two_mul
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) :
    ∀ k ∈ predictionIndexSet i j,
      predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k ≤
        2 * predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k := by
  classical
  intro k hk
  let I := predictionIndexSet i j
  let J0 := predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 := predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Wb : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signB row N) i j p Z
  let Wbp : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signBPrime row N) i j p Z
  let Δ : Fin N → ℝ := fun p => ‖predictionDelta α f s N Z p‖
  have hJ0 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p := by
    intro k p _ _
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z
  have hJ1 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p := by
    intro k p _ _
    exact predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k p Z
  have hWNoJnn : ∀ p : Fin N, 0 ≤ predictionWNoJ α χ row N (signB row N) i j p Z := by
    intro p
    unfold predictionWNoJ
    refine mul_nonneg (by positivity) ?_
    exact add_nonneg (Finset.sum_nonneg fun q _ => norm_nonneg _) (norm_nonneg _)
  have hWb : ∀ p ∈ I, 0 ≤ Wb p := fun p _ => hWNoJnn p
  have hWbp : 0 ≤ Wbp k := by
    unfold Wbp predictionWNoJ
    refine mul_nonneg (by positivity) ?_
    exact add_nonneg (Finset.sum_nonneg fun q _ => norm_nonneg _) (norm_nonneg _)
  have hΔ : ∀ p ∈ I, 0 ≤ Δ p := fun p _ => norm_nonneg _
  have hsum : ∀ p ∈ I, 0 ≤ ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow J0 I r Wb p := by
    intro p hp
    exact Finset.sum_nonneg fun r _ => predictionBStarPow_nonneg hJ0 hWb r p hp
  have hA : 0 ≤ Wbp k + predictionBStar J1 I
      (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k :=
    add_nonneg hWbp (predictionBStar_nonneg hJ1 hsum k hk)
  have hD : 0 ≤ predictionBStar J1 I
      (predictionBStarPow J0 I (n - 1) Δ) k :=
    predictionBStar_nonneg hJ1 (fun p hp => predictionBStarPow_nonneg hJ0 hΔ (n - 1) p hp) k hk
  have e2 : predictionVerrNoJC 2 α f χ row N flow.Φ s n i j Z C0 k =
      2 * (Wbp k + predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k)
      + C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k := rfl
  have e1 : predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k =
      (Wbp k + predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k)
      + C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k := rfl
  rw [e2, e1]
  nlinarith [mul_nonneg hC0 hD]

end RieszChaos.ProofsB.S5AdditiveNorm

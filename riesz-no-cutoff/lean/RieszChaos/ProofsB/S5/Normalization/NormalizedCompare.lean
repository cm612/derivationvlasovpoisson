module

public import RieszChaos.ProofsB.S5.Additive.AdditiveRecurrence
public import RieszChaos.ProofsB.S5.Normalization.NormalizedDefs

/-!
# Comparison of the parameterized propagated errors

Nonnegativity of the two pieces of `predictionVerrC` and the comparison
`predictionVerrC 1 ≤ predictionVerrC c ≤ c * predictionVerrC 1` for
`1 ≤ c`, plus the corresponding comparison for `predictionVerrAddC`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S5AdditiveNorm

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive

/-! ## Comparison of the propagated errors -/

/-- Nonnegativity of the `W`-part of `predictionVerrC` on the prediction set. -/
lemma predictionVerrC_Wpart_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    {c : ℝ} (hc : 0 ≤ c) (k : Fin N) (hk : k ∈ predictionIndexSet i j) :
    0 ≤ c * (predictionW α χ row N (signBPrime row N) i j k Z +
      predictionBStar
        (fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z)
        (predictionIndexSet i j)
        (fun p => ∑ r ∈ Finset.range (n - 1),
          predictionBStarPow
            (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) r
            (fun q => predictionW α χ row N (signB row N) i j q Z) p) k) := by
  classical
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ :=
    fun k p => predictionJ row N (signB row N) flow.Φ s k p Z
  let J1 : Fin N → Fin N → ℝ :=
    fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z
  let Wb : Fin N → ℝ := fun q => predictionW α χ row N (signB row N) i j q Z
  have hWb : ∀ q ∈ I, 0 ≤ Wb q := fun q _ => predictionW_nonneg χ row hN _ i j q Z
  have hJ0 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p := fun k p _ _ =>
    predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z
  have hJ1 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p := fun k p _ _ =>
    predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k p Z
  have hWbp : 0 ≤ predictionW α χ row N (signBPrime row N) i j k Z :=
    predictionW_nonneg χ row hN _ i j k Z
  have hsum : ∀ p ∈ I, 0 ≤ ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p :=
    fun p hp => Finset.sum_nonneg fun r _ => predictionBStarPow_nonneg hJ0 hWb r p hp
  have hbs : 0 ≤ predictionBStar J1 I
      (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k :=
    predictionBStar_nonneg hJ1 hsum k hk
  exact mul_nonneg hc (add_nonneg hWbp hbs)

/-- Nonnegativity of the `C delta` part of `predictionVerrC`. -/
lemma predictionVerrC_deltaPart_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    {Cdelta : ℝ} (hC : 0 ≤ Cdelta) (k : Fin N) (hk : k ∈ predictionIndexSet i j) :
    0 ≤ Cdelta * predictionBStar
      (fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z)
      (predictionIndexSet i j)
      (predictionBStarPow
        (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
        (predictionIndexSet i j) (n - 1)
        (fun p => ‖predictionDelta α f s N Z p‖)) k := by
  classical
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ :=
    fun k p => predictionJ row N (signB row N) flow.Φ s k p Z
  let J1 : Fin N → Fin N → ℝ :=
    fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z
  let Δ : Fin N → ℝ := fun p => ‖predictionDelta α f s N Z p‖
  have hΔ : ∀ p ∈ I, 0 ≤ Δ p := fun p _ => norm_nonneg _
  have hJ0 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p := fun k p _ _ =>
    predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z
  have hJ1 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p := fun k p _ _ =>
    predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k p Z
  have hpow : ∀ p ∈ I, 0 ≤ predictionBStarPow J0 I (n - 1) Δ p :=
    fun p hp => predictionBStarPow_nonneg hJ0 hΔ (n - 1) p hp
  exact mul_nonneg hC (predictionBStar_nonneg hJ1 hpow k hk)

/-- The unfolded formula for `predictionVerrC` at a single coordinate. -/
lemma predictionVerrC_eq (c : ℝ) (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (Cdelta : ℝ) (k : Fin N) :
    predictionVerrC c α f χ row N Φ s n i j Z Cdelta k =
      c * (predictionW α χ row N (signBPrime row N) i j k Z +
        predictionBStar
          (fun k p => predictionJ row N (signBPrime row N) Φ s k p Z)
          (predictionIndexSet i j)
          (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow
              (fun k p => predictionJ row N (signB row N) Φ s k p Z)
              (predictionIndexSet i j) r
              (fun q => predictionW α χ row N (signB row N) i j q Z) p) k)
      + Cdelta * predictionBStar
          (fun k p => predictionJ row N (signBPrime row N) Φ s k p Z)
          (predictionIndexSet i j)
          (predictionBStarPow
            (fun k p => predictionJ row N (signB row N) Φ s k p Z)
            (predictionIndexSet i j) (n - 1)
            (fun p => ‖predictionDelta α f s N Z p‖)) k := rfl

/-- At `c = 1` the parameterized error is the old one; for `1 ≤ c` it lies
between the old error and `c` times the old error on the prediction set. -/
theorem predictionVerrC_one_le_and_le_mul {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    {Cdelta c : ℝ} (hC : 0 ≤ Cdelta) (hc1 : 1 ≤ c) :
    ∀ k ∈ predictionIndexSet i j,
      predictionVerrC 1 α f χ row N flow.Φ s n i j Z Cdelta k ≤
        predictionVerrC c α f χ row N flow.Φ s n i j Z Cdelta k ∧
      predictionVerrC c α f χ row N flow.Φ s n i j Z Cdelta k ≤
        c * predictionVerrC 1 α f χ row N flow.Φ s n i j Z Cdelta k := by
  intro k hk
  have hc0 : 0 ≤ c := by linarith
  set A : ℝ := predictionW α χ row N (signBPrime row N) i j k Z +
      predictionBStar
        (fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z)
        (predictionIndexSet i j)
        (fun p => ∑ r ∈ Finset.range (n - 1),
          predictionBStarPow
            (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) r
            (fun q => predictionW α χ row N (signB row N) i j q Z) p) k
  have hA0 : 0 ≤ A := by
    have := predictionVerrC_Wpart_nonneg (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j) (Z := Z)
      hrow hN (c := 1) (by norm_num) k hk
    simpa [A, one_mul] using this
  have hD0 : 0 ≤ Cdelta * predictionBStar
      (fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z)
      (predictionIndexSet i j)
      (predictionBStarPow
        (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
        (predictionIndexSet i j) (n - 1)
        (fun p => ‖predictionDelta α f s N Z p‖)) k :=
    predictionVerrC_deltaPart_nonneg (α := α) (T := T) (f := f)
      (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j) (Z := Z)
      (Cdelta := Cdelta) hrow hN hC k hk
  have e1 := predictionVerrC_eq (c := 1) α f χ row N flow.Φ s n i j Z Cdelta k
  have ec := predictionVerrC_eq (c := c) α f χ row N flow.Φ s n i j Z Cdelta k
  constructor
  · rw [e1, ec, one_mul]
    have hm := mul_le_mul_of_nonneg_right hc1 hA0
    linarith
  · rw [e1, ec]
    have hm : (1 : ℝ) * (Cdelta * predictionBStar
        (fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z)
        (predictionIndexSet i j)
        (predictionBStarPow
          (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
          (predictionIndexSet i j) (n - 1)
          (fun p => ‖predictionDelta α f s N Z p‖)) k) ≤
        c * (Cdelta * predictionBStar
          (fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z)
          (predictionIndexSet i j)
          (predictionBStarPow
            (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) (n - 1)
            (fun p => ‖predictionDelta α f s N Z p‖)) k) :=
      mul_le_mul_of_nonneg_right hc1 hD0
    rw [one_mul] at hm
    nlinarith

/-- Comparison for the error with propagated remainder, assuming nonnegative
remainder on the prediction set. -/
theorem predictionVerrAddC_two_le_two_mul_one {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) {Cdelta : ℝ} (hC : 0 ≤ Cdelta)
    {R : Fin N → ℝ} (hR : ∀ k ∈ predictionIndexSet i j, 0 ≤ R k) :
    ∀ k ∈ predictionIndexSet i j,
      predictionVerrAddC 2 α f χ row N flow.Φ s n i j Z Cdelta R k ≤
        2 * predictionVerrAddC 1 α f χ row N flow.Φ s n i j Z Cdelta R k := by
  intro k hk
  have hcomp := (predictionVerrC_one_le_and_le_mul (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N)
    (i := i) (j := j) (Z := Z) hrow hN hC (by norm_num : (1 : ℝ) ≤ 2) k hk).2
  have hRpart : 0 ≤ predictionBStar
      (fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z)
      (predictionIndexSet i j)
      (predictionBStarPow
        (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
        (predictionIndexSet i j) (n - 1) R) k := by
    classical
    let I := predictionIndexSet i j
    let J0 : Fin N → Fin N → ℝ :=
      fun k p => predictionJ row N (signB row N) flow.Φ s k p Z
    let J1 : Fin N → Fin N → ℝ :=
      fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z
    have hJ0 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p := fun k p _ _ =>
      predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z
    have hJ1 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p := fun k p _ _ =>
      predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k p Z
    have hpow : ∀ p ∈ I, 0 ≤ predictionBStarPow J0 I (n - 1) R p :=
      fun p hp => predictionBStarPow_nonneg hJ0 hR (n - 1) p hp
    exact predictionBStar_nonneg hJ1 hpow k hk
  unfold predictionVerrAddC
  nlinarith

end RieszChaos.ProofsB.S5AdditiveNorm

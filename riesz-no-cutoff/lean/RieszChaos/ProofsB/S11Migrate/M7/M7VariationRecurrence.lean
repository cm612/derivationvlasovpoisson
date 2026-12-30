module

public import RieszChaos.ProofsB.S11Migrate.M7.M7VariationCore
public import RieszChaos.ProofsB.S10.S10Recurrence

/-!
# m7: explicit recurrence sequences and induction for the variation input

Given the actual-path step bounds (B3) for the background and tested
variations under `mathcalTs`, the explicit majorants `m7Delta` and `m7Tau`
satisfy all fields of `M7VariationInputJK c K`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-! ## The explicit recurrence sequences -/

section Recurrence

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
  {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
  {i j : Fin N} {Z : Config N} {c K C0 C0' : ℝ}

/-- The explicit background variation majorant defined by the corrected
recurrence, with `signBPrime` at the final step `t + 1 = n`. -/
noncomputable def m7Delta : ℕ → Fin N → ℝ
  | 0, k => C0 * ‖predictionDelta α f s N Z k‖
  | t + 1, k =>
      if t + 1 = n then
        c * predictionW α χ row N (signBPrime row N) i j k Z +
          predictionBStar
            (fun k p => predictionJK K row N (signBPrime row N) flow.Φ s k p Z)
            (predictionIndexSet i j) (m7Delta t) k
      else
        c * predictionW α χ row N (signB row N) i j k Z +
          predictionBStar
            (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) (m7Delta t) k

/-- The explicit tested variation majorant defined by the corrected
recurrence; the source term carries the factor `c`. -/
noncomputable def m7Tau : ℕ → ℝ
  | 0 => C0' * ‖predictionDelta α f s N Z i‖
  | t + 1 =>
      c * predictionSource α χ row N i j Z +
        (∑ k ∈ predictionIndexSet i j,
          predictionJK K row N (signB row N) flow.Φ s i k Z *
            m7Delta (α := α) (T := T) (f := f) (χ := χ) (row := row)
              (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
              (Z := Z) (c := c) (K := K) (C0 := C0) n k) +
        (predictionRowSum
          (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
          (predictionIndexSet i j) i) * m7Tau t

local notation "Δ7" => m7Delta (α := α) (T := T) (f := f) (χ := χ)
  (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
  (Z := Z) (c := c) (K := K) (C0 := C0)
local notation "τ7" => m7Tau (α := α) (T := T) (f := f) (χ := χ)
  (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
  (Z := Z) (c := c) (K := K) (C0 := C0) (C0' := C0')

lemma m7Delta_nonneg (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hC0 : 0 ≤ C0) :
    ∀ t k, k ∈ predictionIndexSet i j → 0 ≤ Δ7 t k := by
  intro t
  induction t with
  | zero =>
      intro k _hk
      change 0 ≤ C0 * ‖predictionDelta α f s N Z k‖
      exact mul_nonneg hC0 (norm_nonneg _)
  | succ t ih =>
      intro k hk
      change 0 ≤ (if t + 1 = n then
        c * predictionW α χ row N (signBPrime row N) i j k Z +
          predictionBStar
            (fun k p => predictionJK K row N (signBPrime row N) flow.Φ s k p Z)
            (predictionIndexSet i j) (Δ7 t) k
        else
        c * predictionW α χ row N (signB row N) i j k Z +
          predictionBStar
            (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) (Δ7 t) k)
      split_ifs with htn
      · refine add_nonneg
          (mul_nonneg hc (m7_predictionW_nonneg α χ row N (signBPrime row N) i j k Z)) ?_
        exact predictionBStar_nonneg
          (fun k p _ _ => predictionJK_nonneg hK hrow hN (Or.inr rfl) flow.Φ s k p Z)
          (fun p hp => ih p hp) k hk
      · refine add_nonneg
          (mul_nonneg hc (m7_predictionW_nonneg α χ row N (signB row N) i j k Z)) ?_
        exact predictionBStar_nonneg
          (fun k p _ _ => predictionJK_nonneg hK hrow hN (Or.inl rfl) flow.Φ s k p Z)
          (fun p hp => ih p hp) k hk

lemma m7Tau_nonneg (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hC0 : 0 ≤ C0) (hC0' : 0 ≤ C0') :
    ∀ t, 0 ≤ τ7 t := by
  intro t
  induction t with
  | zero =>
      change 0 ≤ C0' * ‖predictionDelta α f s N Z i‖
      exact mul_nonneg hC0' (norm_nonneg _)
  | succ t ih =>
      change 0 ≤ c * predictionSource α χ row N i j Z +
        (∑ k ∈ predictionIndexSet i j,
          predictionJK K row N (signB row N) flow.Φ s i k Z * Δ7 n k) +
        (predictionRowSum
          (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
          (predictionIndexSet i j) i) * τ7 t
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · exact mul_nonneg hc (m7_predictionSource_nonneg α χ row N i j Z)
      · refine Finset.sum_nonneg fun k hk => ?_
        exact mul_nonneg
          (predictionJK_nonneg hK hrow hN (Or.inl rfl) flow.Φ s i k Z)
          (m7Delta_nonneg (hrow := hrow) hN hK hc hC0 n k hk)
      · refine mul_nonneg ?_ ih
        unfold predictionRowSum
        exact Finset.sum_nonneg fun k _ =>
          predictionJK_nonneg hK hrow hN (Or.inl rfl) flow.Φ s i k Z

theorem m7_delta_bounds_of_step (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hC0 : 0 ≤ C0)
    (hinit : ∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j 0 k u Z) u ≤
        C0 * ‖predictionDelta α f s N Z k‖)
    (hstep : ∀ (t : ℕ) (delta : Fin N → ℝ),
      (∀ k ∈ predictionIndexSet i j, 0 ≤ delta k) →
      (∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j t k u Z) u ≤
          delta k) →
      ∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize
            (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) u ≤
          c * predictionW α χ row N
              (if t + 1 = n then signBPrime row N else signB row N) i j k Z +
            predictionBStar
              (fun k p => predictionJK K row N
                (if t + 1 = n then signBPrime row N else signB row N) flow.Φ s k p Z)
              (predictionIndexSet i j) delta k) :
    ∀ t k, k ∈ predictionIndexSet i j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j t k u Z) u ≤
        Δ7 t k := by
  intro t
  induction t with
  | zero =>
      intro k hk u hu
      change variationSize
          (backgroundVariationTs α T χ row flow.Φ n s N i j 0 k u Z) u ≤
        C0 * ‖predictionDelta α f s N Z k‖
      exact hinit k hk u hu
  | succ t ih =>
      intro k hk u hu
      have hnn := m7Delta_nonneg (α := α) (T := T) (f := f) (χ := χ)
        (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
        (Z := Z) (c := c) (K := K) (C0 := C0) hrow hN hK hc hC0 t
      have h := hstep t (Δ7 t) hnn ih k hk u hu
      change variationSize
          (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) u ≤
        (if t + 1 = n then
          c * predictionW α χ row N (signBPrime row N) i j k Z +
            predictionBStar
              (fun k p => predictionJK K row N (signBPrime row N) flow.Φ s k p Z)
              (predictionIndexSet i j) (Δ7 t) k
          else
          c * predictionW α χ row N (signB row N) i j k Z +
            predictionBStar
              (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
              (predictionIndexSet i j) (Δ7 t) k)
      split_ifs with htn
      · simpa [htn] using h
      · simpa [htn] using h

theorem m7_tau_bounds_of_step (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hC0 : 0 ≤ C0) (hC0' : 0 ≤ C0')
    (hdelta : ∀ t k, k ∈ predictionIndexSet i j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j t k u Z) u ≤
          Δ7 t k)
    (hinit : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariationTs α T χ row flow.Φ n s N i j i 0 u Z) u ≤
        C0' * ‖predictionDelta α f s N Z i‖)
    (hstep : ∀ (t : ℕ) (delta : Fin N → ℝ) (tau : ℝ),
      (∀ k ∈ predictionIndexSet i j, 0 ≤ delta k) → 0 ≤ tau →
      (∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j n k u Z) u ≤
          delta k) →
      (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (testedVariationTs α T χ row flow.Φ n s N i j i t u Z) u ≤
          tau) →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize
            (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z) u ≤
          c * predictionSource α χ row N i j Z +
            (∑ k ∈ predictionIndexSet i j,
              predictionJK K row N (signB row N) flow.Φ s i k Z * delta k) +
            (predictionRowSum
              (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
              (predictionIndexSet i j) i) * tau) :
    ∀ t, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariationTs α T χ row flow.Φ n s N i j i t u Z) u ≤
        τ7 t := by
  intro t
  induction t with
  | zero =>
      intro u hu
      change variationSize
          (testedVariationTs α T χ row flow.Φ n s N i j i 0 u Z) u ≤
        C0' * ‖predictionDelta α f s N Z i‖
      exact hinit u hu
  | succ t ih =>
      intro u hu
      have hnnD := m7Delta_nonneg (α := α) (T := T) (f := f) (χ := χ)
        (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
        (Z := Z) (c := c) (K := K) (C0 := C0) hrow hN hK hc hC0 n
      have hnnT := m7Tau_nonneg (α := α) (T := T) (f := f) (χ := χ)
        (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
        (Z := Z) (c := c) (K := K) (C0 := C0) (C0' := C0')
        hrow hN hK hc hC0 hC0' t
      have h := hstep t (Δ7 n) (τ7 t) hnnD hnnT (hdelta n) ih u hu
      change variationSize
          (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z) u ≤
        c * predictionSource α χ row N i j Z +
          (∑ k ∈ predictionIndexSet i j,
            predictionJK K row N (signB row N) flow.Φ s i k Z * Δ7 n k) +
          (predictionRowSum
            (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) i) * τ7 t
      exact h

/-- Assemble the corrected `S11Migrate.M7.M7VariationInputJK c K` from the initial bounds
and the actual-path step bounds (B3). -/
noncomputable def m7_variationInputJK_of_steps (hrow : IsSignScaleRow row) (hN : 2 ≤ N)
    (hn : 1 ≤ n) (hK : 0 ≤ K) (hc : 0 ≤ c) (hC0 : 0 ≤ C0) (hC0' : 0 ≤ C0')
    (hinit_bg : ∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j 0 k u Z) u ≤
        C0 * ‖predictionDelta α f s N Z k‖)
    (hinit_tau : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariationTs α T χ row flow.Φ n s N i j i 0 u Z) u ≤
        C0' * ‖predictionDelta α f s N Z i‖)
    (hstep_bg : ∀ (t : ℕ) (delta : Fin N → ℝ),
      (∀ k ∈ predictionIndexSet i j, 0 ≤ delta k) →
      (∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j t k u Z) u ≤
          delta k) →
      ∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize
            (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) u ≤
          c * predictionW α χ row N
              (if t + 1 = n then signBPrime row N else signB row N) i j k Z +
            predictionBStar
              (fun k p => predictionJK K row N
                (if t + 1 = n then signBPrime row N else signB row N) flow.Φ s k p Z)
              (predictionIndexSet i j) delta k)
    (hstep_tau : ∀ (t : ℕ) (delta : Fin N → ℝ) (tau : ℝ),
      (∀ k ∈ predictionIndexSet i j, 0 ≤ delta k) → 0 ≤ tau →
      (∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j n k u Z) u ≤
          delta k) →
      (∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (testedVariationTs α T χ row flow.Φ n s N i j i t u Z) u ≤
          tau) →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize
            (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z) u ≤
          c * predictionSource α χ row N i j Z +
            (∑ k ∈ predictionIndexSet i j,
              predictionJK K row N (signB row N) flow.Φ s i k Z * delta k) +
            (predictionRowSum
              (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
              (predictionIndexSet i j) i) * tau) :
    M7VariationInputJK c K α T f χ row flow n s N i j Z C0 C0' where
  delta := Δ7
  tau := τ7
  delta_nonneg := m7Delta_nonneg (hrow := hrow) (by omega) hK hc hC0
  tau_nonneg := m7Tau_nonneg (hrow := hrow) (by omega) hK hc hC0 hC0'
  delta_bounds := m7_delta_bounds_of_step (hrow := hrow) (by omega) hK hc hC0
    hinit_bg hstep_bg
  tau_bounds := m7_tau_bounds_of_step (hrow := hrow) (by omega) hK hc hC0 hC0'
    (m7_delta_bounds_of_step (hrow := hrow) (by omega) hK hc hC0 hinit_bg hstep_bg)
    hinit_tau hstep_tau
  delta_zero := fun k _hk => le_rfl
  delta_coarse := fun t ht k hk => by
    have hne : t + 1 ≠ n := by omega
    change (if t + 1 = n then
      c * predictionW α χ row N (signBPrime row N) i j k Z +
        predictionBStar
          (fun k p => predictionJK K row N (signBPrime row N) flow.Φ s k p Z)
          (predictionIndexSet i j) (Δ7 t) k
      else
      c * predictionW α χ row N (signB row N) i j k Z +
        predictionBStar
          (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
          (predictionIndexSet i j) (Δ7 t) k) ≤ _
    rw [if_neg hne]
  delta_final := fun k _hk => by
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hEq : Δ7 (n - 1 + 1) k =
        c * predictionW α χ row N (signBPrime row N) i j k Z +
          predictionBStar
            (fun k p => predictionJK K row N (signBPrime row N) flow.Φ s k p Z)
            (predictionIndexSet i j) (Δ7 (n - 1)) k := by
      change (if n - 1 + 1 = n then
        c * predictionW α χ row N (signBPrime row N) i j k Z +
          predictionBStar
            (fun k p => predictionJK K row N (signBPrime row N) flow.Φ s k p Z)
            (predictionIndexSet i j) (m7Delta (n - 1)) k
        else
        c * predictionW α χ row N (signB row N) i j k Z +
          predictionBStar
            (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) (m7Delta (n - 1)) k) = _
      rw [if_pos hn1]
    nth_rewrite 2 [← hn1]
    exact le_of_eq hEq
  tau_zero := by
    change C0' * ‖predictionDelta α f s N Z i‖ ≤
      C0' * ‖predictionDelta α f s N Z i‖
    exact le_rfl
  tau_step := fun t _ht => le_rfl

end Recurrence

end RieszChaos.ProofsB.S11Migrate.M7

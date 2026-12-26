module

public import RieszChaos.ProofsB.S5.Normalization.NormalizedZthree

/-!
# The delta half of the corrected structure at `Zthree` is inhabited

The accepted counterexample refuted the old normalization through its
`delta` constraints only.  Here we prove that at the minimal source constant
`c = 2` the delta half `S5VariationDeltaCore 2` of the corrected structure is
inhabited at `N = 3`, `i = 0`, `j = 1`, `Zthree`, for every `n ≥ 1` and every
nonnegative `C0`:

* `delta 0 2 := C1 |Δ_2| + C2 (1 + |v_2|)` (the unconditional additive initial
  bound of `initialVariationBounds_le`);
* `delta t 2 := 2 * predictionW` for `t ≥ 1` (the exact value of the
  variation size of the `k = 2` background iterate, see `NormalizedZthree`);
* `Rdelta 2 := delta 0 2`;
* `delta_coarse` and `delta_final` hold because `predictionBStar` at the
  singleton `predictionIndexSet 0 1 = {2}` vanishes on the diagonal.

The tested-particle (`tau`) fields are *not* asserted here: they encode the
actual tested-variation recurrence over all `t`, which is the open S5(ii)
content.  What is proved is that the obstruction which refuted the old
structure is gone.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S5AdditiveNorm

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive

/-- Inhabitation of the delta half of `S5VariationInputAddC 2` at `Zthree`. -/
theorem exists_S5VariationDeltaCore_two_Zthree
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f) (hrow : IsSignScaleRow row)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) {C0 : ℝ} (hC0 : 0 ≤ C0) :
    Nonempty (S5VariationDeltaCore 2 α T f χ row flow.Φ n s 3 0 1 Zthree C0) := by
  classical
  obtain ⟨C1, C2, hC1, hC2, hbg, _hti, _htj⟩ :=
    initialVariationBounds_le (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (Φ := flow.Φ) (n := n) (s := s) (N := 3) (i := 0) (j := 1)
      hα hf flow.characteristic hrow (by norm_num) hs hT Zthree
  let W0 : ℝ := predictionW α χ row 3 (signB row 3) 0 1 2 Zthree
  let B0 : ℝ := C1 * ‖predictionDelta α f s 3 Zthree 2‖ +
    C2 * (1 + ‖velocity (Zthree 2)‖)
  have hWpos : 0 < W0 := predictionW_Zthree_row_pos (α := α) χ row (signB row 3)
  have hB0_nonneg : 0 ≤ B0 := by
    have hΔ0 : 0 ≤ ‖predictionDelta α f s 3 Zthree 2‖ := norm_nonneg _
    have hv0 : 0 ≤ ‖velocity (Zthree 2)‖ := norm_nonneg _
    have : 0 ≤ 1 + ‖velocity (Zthree 2)‖ := by linarith
    exact add_nonneg (mul_nonneg hC1 hΔ0) (mul_nonneg hC2 this)
  have hk : (2 : Fin 3) ∈ predictionIndexSet (0 : Fin 3) 1 := by decide
  have hmem_two : ∀ k : Fin 3, k ∈ predictionIndexSet (0 : Fin 3) 1 → k = 2 := by
    intro k hk'
    have h1 : k ≠ 0 ∧ k ≠ 1 := by simpa using hk'
    fin_cases k <;> simp_all
  have hWp : predictionW α χ row 3 (signBPrime row 3) 0 1 2 Zthree = W0 := by
    simp only [W0, predictionW_Zthree]
  have hbs_zero : ∀ (lval : ℝ) (v : Fin 3 → ℝ),
      predictionBStar
        (fun k p => predictionJ row 3 lval flow.Φ s k p Zthree)
        (predictionIndexSet (0 : Fin 3) 1) v 2 = 0 := by
    intro lval v
    rw [predictionIndexSet_zero_one_three]
    simp [predictionBStar, predictionJ]
  refine ⟨{
    delta := fun t k => if k = 2 then (if t = 0 then B0 else 2 * W0) else 0
    Rdelta := fun k => if k = 2 then B0 else 0
    delta_nonneg := ?_
    Rdelta_nonneg := ?_
    delta_bounds := ?_
    delta_zero := ?_
    delta_coarse := ?_
    delta_final := ?_ }⟩
  · intro t k hk'
    have hk2 : k = 2 := hmem_two k hk'
    subst hk2
    by_cases ht : t = 0
    · simp only [ht, ↓reduceIte]
      exact hB0_nonneg
    · simp only [ht, ↓reduceIte]
      linarith [hWpos]
  · intro k hk'
    have hk2 : k = 2 := hmem_two k hk'
    subst hk2
    simpa using hB0_nonneg
  · intro t k hk' u hu
    have hk2 : k = 2 := hmem_two k hk'
    subst hk2
    cases t with
    | zero =>
        have h0 := hbg 2 hk u hu
        simpa [B0] using h0
    | succ m =>
        have hm := variationSize_backgroundVariation_Zthree_ge_one_le
          (α := α) (χ := χ) (row := row) (Φ := flow.Φ) (n := n) (s := s)
          (m := m) (u := u) hu.1
        simpa [W0] using hm
  · intro k hk'
    have hk2 : k = 2 := hmem_two k hk'
    subst hk2
    have hΔ0 : 0 ≤ ‖predictionDelta α f s 3 Zthree 2‖ := norm_nonneg _
    simp only [↓reduceIte]
    nlinarith [mul_nonneg hC0 hΔ0]
  · intro t ht k hk'
    have hk2 : k = 2 := hmem_two k hk'
    subst hk2
    have hL : (if (2 : Fin 3) = 2 then (if t + 1 = 0 then B0 else 2 * W0) else 0) =
        2 * W0 := by simp
    rw [hL, hbs_zero (signB row 3) (fun k : Fin 3 => if k = 2 then
      (if t = 0 then B0 else 2 * W0) else 0)]
    simp only [W0, add_zero, le_refl]
  · intro k hk'
    have hk2 : k = 2 := hmem_two k hk'
    subst hk2
    have hL : (if (2 : Fin 3) = 2 then (if n = 0 then B0 else 2 * W0) else 0) =
        2 * W0 := by
      have hn0 : n ≠ 0 := by omega
      simp [hn0]
    rw [hL, hbs_zero (signBPrime row 3) (fun k : Fin 3 => if k = 2 then
      (if (n - 1) = 0 then B0 else 2 * W0) else 0)]
    rw [hWp]
    simp only [add_zero, le_refl]

end RieszChaos.ProofsB.S5AdditiveNorm

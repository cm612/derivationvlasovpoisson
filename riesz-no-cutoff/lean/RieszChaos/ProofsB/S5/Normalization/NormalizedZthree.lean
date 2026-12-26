module

public import RieszChaos.ProofsB.S5.Counterexample.NormalizedBackgroundStep
public import RieszChaos.ProofsB.S5.Normalization.NormalizedCompare

/-!
# The explicit `N = 3` configuration under the parameterized normalization

We extend the accepted counterexample computation
(`ProofsB/S5/Counterexample/NormalizedBackgroundStep.lean`) to all background
steps `t ≥ 1` and to the parameterized structure `S5VariationInputAddC c`.

* `backgroundPath_succ_Zthree`: for every `t ≥ 1` the second background
  iterate at `k = 2` is the free flow, because `(predictionIndexSet 0 1).erase 2`
  is empty;
* `variationSize_backgroundVariation_Zthree_ge_one`: hence for every `t ≥ 1`
  and `u > 0` the variation size is exactly `2 * predictionW`, independent of
  `t`;
* `not_nonempty_S5VariationInputAddC_Zthree_of_lt_two`: any source constant
  `c < 2` is refuted at `Zthree` (the old `c = 1` obstruction), so `c = 2` is
  the minimal constant;
* `delta_eq_two_W_of_S5VariationInputAddC_two_Zthree`: at `c = 2` every
  inhabitant has `delta t 2 = 2 * predictionW` for all `1 ≤ t ≤ n`, i.e. the
  two previously conflicting bounds meet at equality.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S5AdditiveNorm

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive

/-! ## The background path at `Zthree` for every `t ≥ 1` -/

/-- For `t ≥ 1` the `k = 2` background iterate at `Zthree` is the free flow:
the update sum is over the empty set. -/
lemma backgroundPath_succ_Zthree
    {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    {n : ℕ} {s : ℝ} (m : ℕ) (u : ℝ) (Z' : Config 3) :
    backgroundPath α χ row Φ n s 3 0 1 (m + 1) 2 u Z' =
      (position (Z' 2) + u • velocity (Z' 2), velocity (Z' 2)) := by
  rw [backgroundPath]
  have hk : ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1) := by decide
  rw [dite_eq_right hk]
  have hempty : (predictionIndexSet (0 : Fin 3) 1).erase 2 = ∅ :=
    predictionIndexSet_zero_one_three_erase
  simp only [hempty, Finset.sum_empty, smul_zero]
  exact integralUpdate_zero_rhs (Z' 2) u

/-- The background variation of the `k = 2` iterate at `Zthree` is
`(u • a, a)` for every `t ≥ 1`. -/
lemma backgroundVariation_succ_Zthree
    {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    {n : ℕ} {s : ℝ} (m : ℕ) (u : ℝ) :
    backgroundVariation α χ row Φ n s 3 0 1 (m + 1) 2 u Zthree =
      (u • newtonAccel α 3 Zthree 2, newtonAccel α 3 Zthree 2) := by
  unfold backgroundVariation mathcalT
  have hF : (fun Z' : Config 3 =>
        backgroundPath α χ row Φ n s 3 0 1 (m + 1) 2 u Z') =
      fun Z' => (fun z : Phase => (position z + u • velocity z, velocity z)) (Z' 2) := by
    funext Z'
    exact backgroundPath_succ_Zthree χ row Φ m u Z'
  rw [hF, phaseNewtonGenerator_single_local (α := α) (N := 3) (Z := Zthree)
    (F := fun z : Phase => (position z + u • velocity z, velocity z)) (k := 2)]
  have hder : fderiv ℝ (fun z : Phase => (position z + u • velocity z, velocity z))
      (Zthree 2) (velocity (Zthree 2), newtonAccel α 3 Zthree 2) =
      (velocity (Zthree 2) + u • newtonAccel α 3 Zthree 2,
        newtonAccel α 3 Zthree 2) := by
    rw [(hasFDerivAt_freeFlow u (Zthree 2)).fderiv]
    exact freeFlowCLM_apply_pair u (velocity (Zthree 2)) (newtonAccel α 3 Zthree 2)
  rw [hder]
  have hpath : (fun r : ℝ => backgroundPath α χ row Φ n s 3 0 1 (m + 1) 2 r Zthree) =
      fun r : ℝ => (position (Zthree 2) + r • velocity (Zthree 2), velocity (Zthree 2)) := by
    funext r
    exact backgroundPath_succ_Zthree χ row Φ m r Zthree
  rw [hpath, (hasDerivAt_freeFlow u (Zthree 2)).deriv]
  ext
  · simp
  · simp

/-- For every `t ≥ 1` and `u > 0` the variation size of the `k = 2`
background iterate at `Zthree` equals `2 * predictionW`. -/
lemma variationSize_backgroundVariation_Zthree_ge_one
    {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    {n : ℕ} {s : ℝ} (m : ℕ) {u : ℝ} (hu : 0 < u) :
    variationSize (backgroundVariation α χ row Φ n s 3 0 1 (m + 1) 2 u Zthree) u =
      2 * predictionW α χ row 3 (signB row 3) 0 1 2 Zthree := by
  rw [backgroundVariation_succ_Zthree χ row Φ m u,
    variationSize_smul_accel hu, norm_newtonAccel_Zthree_two, predictionW_Zthree]

/-- For every `t ≥ 1` and `u ≥ 0` the variation size of the `k = 2`
background iterate at `Zthree` is at most `2 * predictionW`. -/
lemma variationSize_backgroundVariation_Zthree_ge_one_le
    {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    {n : ℕ} {s : ℝ} (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    variationSize (backgroundVariation α χ row Φ n s 3 0 1 (m + 1) 2 u Zthree) u ≤
      2 * predictionW α χ row 3 (signB row 3) 0 1 2 Zthree := by
  rcases eq_or_lt_of_le hu with rfl | hu
  · rw [backgroundVariation_succ_Zthree χ row Φ m 0]
    have hK : 0 ≤ ‖rieszKernel α eThree‖ := norm_nonneg _
    simp only [variationSize, velocity, position, norm_smul, zero_mul, zero_div,
      add_zero, norm_zero, norm_newtonAccel_Zthree_two, predictionW_Zthree]
    nlinarith
  · exact le_of_eq (variationSize_backgroundVariation_Zthree_ge_one χ row Φ m hu)

/-- Positivity of `predictionW` at `Zthree`. -/
lemma predictionW_Zthree_row_pos {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow) (lval : ℝ) :
    0 < predictionW α χ row 3 lval 0 1 2 Zthree := by
  rw [predictionW_Zthree]
  exact mul_pos (by norm_num) (norm_rieszKernel_eThree_pos α)

/-- `1 < 2 * predictionW` is not needed; the key positivity at `Zthree`. -/
lemma two_mul_predictionW_Zthree_row_pos {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    (lval : ℝ) :
    0 < 2 * predictionW α χ row 3 lval 0 1 2 Zthree := by
  have h := predictionW_Zthree_row_pos (α := α) χ row lval
  linarith

/-! ## Minimality of the source constant `c = 2` -/

/-- Any source constant `c < 2` is refuted at `Zthree`: `delta_bounds` forces
`delta 1 2 ≥ 2 W` while the recurrence allows at most `c W`. -/
theorem not_nonempty_S5VariationInputAddC_Zthree_of_lt_two
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 1 ≤ n) (s : ℝ)
    (C0 C0' c : ℝ) (hc : c < 2) :
    ¬ Nonempty (S5VariationInputAddC c α T f χ row flow n s 3 0 1 Zthree C0 C0') := by
  rintro ⟨h⟩
  let u : ℝ := signH row 3
  have hu_pos : 0 < u := by
    unfold u signH
    exact lengthScale_pos (row.h : ℝ) (by norm_num)
  have hk : (2 : Fin 3) ∈ predictionIndexSet (0 : Fin 3) 1 := by decide
  have hbound := h.delta_bounds 1 2 hk u ⟨hu_pos.le, le_rfl⟩
  have hvar : variationSize
      (backgroundVariation α χ row flow.Φ n s 3 0 1 1 2 u Zthree) u =
      2 * predictionW α χ row 3 (signB row 3) 0 1 2 Zthree := by
    have := variationSize_backgroundVariation_Zthree_ge_one (α := α) (χ := χ)
      (row := row) (Φ := flow.Φ) (n := n) (s := s) (m := 0) (u := u) hu_pos
    simpa using this
  rw [hvar] at hbound
  have hWpos : 0 < predictionW α χ row 3 (signB row 3) 0 1 2 Zthree :=
    predictionW_Zthree_row_pos (α := α) χ row (signB row 3)
  have hle : h.delta 1 2 ≤ c * predictionW α χ row 3 (signB row 3) 0 1 2 Zthree := by
    cases n with
    | zero => omega
    | succ m =>
        cases m with
        | zero =>
            have hfin := h.delta_final 2 hk
            rw [predictionIndexSet_zero_one_three] at hfin
            simp [predictionBStar, predictionJ] at hfin
            rw [predictionW_Zthree] at hfin ⊢
            exact hfin
        | succ m' =>
            have ht : 0 < (m' + 1 + 1) - 1 := by omega
            have hcoarse := h.delta_coarse 0 ht 2 hk
            rw [predictionIndexSet_zero_one_three] at hcoarse
            simp [predictionBStar, predictionJ] at hcoarse
            rw [predictionW_Zthree] at hcoarse ⊢
            exact hcoarse
  have hle2 : 2 * predictionW α χ row 3 (signB row 3) 0 1 2 Zthree ≤
      c * predictionW α χ row 3 (signB row 3) 0 1 2 Zthree :=
    le_trans hbound hle
  have h2c : (2 : ℝ) ≤ c := by
    by_contra hnot
    have hc2 : c < 2 := lt_of_not_ge hnot
    nlinarith [hle2, hWpos]
  linarith

/-- The old additive obstruction is the `c = 1` case. -/
theorem not_nonempty_S5VariationInputAddC_one_Zthree
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 1 ≤ n) (s : ℝ)
    (C0 C0' : ℝ) :
    ¬ Nonempty (S5VariationInputAddC 1 α T f χ row flow n s 3 0 1 Zthree C0 C0') :=
  not_nonempty_S5VariationInputAddC_Zthree_of_lt_two hn s C0 C0' 1 (by norm_num)

/-! ## The forced value at `c = 2` -/

/-- At the minimal constant `c = 2`, every inhabitant of the structure at
`Zthree` has `delta t 2 = 2 * predictionW` for all `1 ≤ t ≤ n`.  In
particular the two previously conflicting bounds (one forcing `≥ 2W`, the
other `≤ W`) now coincide. -/
theorem delta_eq_two_W_of_S5VariationInputAddC_two_Zthree
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 1 ≤ n) (s : ℝ)
    (C0 C0' : ℝ)
    (h : S5VariationInputAddC 2 α T f χ row flow n s 3 0 1 Zthree C0 C0') :
    ∀ t : ℕ, 1 ≤ t → t ≤ n →
      h.delta t 2 = 2 * predictionW α χ row 3 (signB row 3) 0 1 2 Zthree := by
  intro t ht1 htn
  have hk : (2 : Fin 3) ∈ predictionIndexSet (0 : Fin 3) 1 := by decide
  let u : ℝ := signH row 3
  have hu_pos : 0 < u := by
    unfold u signH
    exact lengthScale_pos (row.h : ℝ) (by norm_num)
  have hlow : 2 * predictionW α χ row 3 (signB row 3) 0 1 2 Zthree ≤ h.delta t 2 := by
    have hb := h.delta_bounds t 2 hk u ⟨hu_pos.le, le_rfl⟩
    rcases t with _ | m
    · omega
    · have hv := variationSize_backgroundVariation_Zthree_ge_one (α := α) (χ := χ)
        (row := row) (Φ := flow.Φ) (n := n) (s := s) (m := m) (u := u) hu_pos
      rw [hv] at hb
      exact hb
  have hhigh : h.delta t 2 ≤ 2 * predictionW α χ row 3 (signB row 3) 0 1 2 Zthree := by
    by_cases hlt : t < n
    · have ht' : t - 1 < n - 1 := by omega
      have hc := h.delta_coarse (t - 1) ht' 2 hk
      rw [Nat.sub_add_cancel ht1] at hc
      rw [predictionIndexSet_zero_one_three] at hc
      simp [predictionBStar, predictionJ] at hc
      rw [predictionW_Zthree] at hc ⊢
      exact hc
    · have htn' : t = n := by omega
      subst htn'
      have hf := h.delta_final 2 hk
      rw [predictionIndexSet_zero_one_three] at hf
      simp [predictionBStar, predictionJ] at hf
      rw [predictionW_Zthree] at hf ⊢
      exact hf
  exact le_antisymm hhigh hlow

end RieszChaos.ProofsB.S5AdditiveNorm

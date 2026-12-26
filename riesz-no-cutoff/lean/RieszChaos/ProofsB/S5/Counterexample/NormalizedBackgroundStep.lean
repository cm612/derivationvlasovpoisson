module

public import RieszChaos.ProofsB.S5.Additive.AdditiveDefs

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos
open RieszChaos.ProofsB.S10

lemma integralUpdate_zero_rhs (z0 : Phase) (u : ℝ) :
    integralUpdate (fun _ : ℝ => (0 : Pos)) z0 u =
      (position z0 + u • velocity z0, velocity z0) := by
  rcases z0 with ⟨x, v⟩
  apply Prod.ext
  · simp only [integralUpdate, position, velocity]
    have h1 : (∫ r in (0 : ℝ)..u, (v + ∫ q in (0 : ℝ)..r, (0 : Pos))) =
        ∫ r in (0 : ℝ)..u, v := by
      apply intervalIntegral.integral_congr
      intro r _
      simp
    rw [h1, intervalIntegral.integral_const]
    simp [sub_eq_add_neg]
  · simp [integralUpdate, position, velocity]

lemma backgroundPath_one_eq_free
    {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    {n : ℕ} {s : ℝ} {N : ℕ} {i j k : Fin N} (Z : Config N)
    (hk : k ∈ predictionIndexSet i j)
    (hempty : (predictionIndexSet i j).erase k = ∅) :
    ∀ u : ℝ, backgroundPath α χ row Φ n s N i j 1 k u Z =
      (position (Z k) + u • velocity (Z k), velocity (Z k)) := by
  intro u
  have hk' : ¬ (k = i ∨ k = j) := by
    rw [mem_predictionIndexSet] at hk
    intro h
    rcases h with h' | h'
    · exact hk.1 h'
    · exact hk.2 h'
  simp [backgroundPath, hk', hempty, integralUpdate_zero_rhs]


/-! ## Free phase flow and its derivatives -/

noncomputable def freeFlowCLM (u : ℝ) : Phase →L[ℝ] Phase :=
  ((ContinuousLinearMap.fst ℝ Pos Pos) + u • (ContinuousLinearMap.snd ℝ Pos Pos)).prod
    (ContinuousLinearMap.snd ℝ Pos Pos)

lemma freeFlowCLM_apply_pair (u : ℝ) (x v : Pos) :
    freeFlowCLM u (x, v) = (x + u • v, v) := by
  simp [freeFlowCLM]

lemma hasFDerivAt_freeFlow (u : ℝ) (z : Phase) :
    HasFDerivAt (fun z' : Phase => (position z' + u • velocity z', velocity z'))
      (freeFlowCLM u) z := by
  have hfun : (fun z' : Phase => (position z' + u • velocity z', velocity z')) =
      fun z' : Phase => freeFlowCLM u z' := by
    funext z'
    exact (freeFlowCLM_apply_pair u (position z') (velocity z')).symm
  rw [hfun]
  exact (freeFlowCLM u).hasFDerivAt

lemma hasDerivAt_freeFlow (u : ℝ) (z : Phase) :
    HasDerivAt (fun r : ℝ => (position z + r • velocity z, velocity z))
      (velocity z, (0 : Pos)) u := by
  have hsm : HasDerivAt (fun r : ℝ => r • velocity z) ((1 : ℝ) • velocity z) u :=
    (hasDerivAt_id u).smul_const (velocity z)
  have hpos : HasDerivAt (fun r : ℝ => position z + r • velocity z)
      (velocity z) u := by
    simpa using hsm.const_add (position z)
  have hvel : HasDerivAt (fun _ : ℝ => velocity z) (0 : Pos) u :=
    hasDerivAt_const u (velocity z)
  exact hpos.prodMk hvel

lemma phaseNewtonGenerator_single_local
    (α : ℝ) {N : ℕ} (Z : Config N) (F : Phase → Phase) (k : Fin N) :
    phaseNewtonGenerator α N Z (fun Z' => F (Z' k)) =
      fderiv ℝ F (Z k) (velocity (Z k), newtonAccel α N Z k) := by
  classical
  unfold phaseNewtonGenerator
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    have hconst : (fun z : Phase => F ((Function.update Z l z) k)) =
        fun _ => F (Z k) := by
      funext z
      rw [Function.update_of_ne (Ne.symm hl)]
    simp [hconst]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

lemma backgroundVariation_one_eq_free
    {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    {n : ℕ} {s : ℝ} {N : ℕ} {i j k : Fin N} (Z : Config N)
    (hk : k ∈ predictionIndexSet i j)
    (hempty : (predictionIndexSet i j).erase k = ∅) (u : ℝ) :
    backgroundVariation α χ row Φ n s N i j 1 k u Z =
      (u • newtonAccel α N Z k, newtonAccel α N Z k) := by
  unfold backgroundVariation mathcalT
  have hF : (fun Z' : Config N => backgroundPath α χ row Φ n s N i j 1 k u Z') =
      fun Z' => (fun z : Phase => (position z + u • velocity z, velocity z)) (Z' k) := by
    funext Z'
    exact backgroundPath_one_eq_free (α := α) (n := n) (s := s) (N := N)
      (i := i) (j := j) (k := k) χ row Φ Z' hk hempty u
  rw [hF, phaseNewtonGenerator_single_local (α := α) (N := N) (Z := Z)
    (F := fun z : Phase => (position z + u • velocity z, velocity z)) (k := k)]
  have hder : fderiv ℝ (fun z : Phase => (position z + u • velocity z, velocity z))
      (Z k) (velocity (Z k), newtonAccel α N Z k) =
      (velocity (Z k) + u • newtonAccel α N Z k, newtonAccel α N Z k) := by
    rw [(hasFDerivAt_freeFlow u (Z k)).fderiv]
    exact freeFlowCLM_apply_pair u (velocity (Z k)) (newtonAccel α N Z k)
  rw [hder]
  have hpath : (fun r : ℝ => backgroundPath α χ row Φ n s N i j 1 k r Z) =
      fun r : ℝ => (position (Z k) + r • velocity (Z k), velocity (Z k)) := by
    funext r
    exact backgroundPath_one_eq_free (α := α) (n := n) (s := s) (N := N)
      (i := i) (j := j) (k := k) χ row Φ Z hk hempty r
  rw [hpath, (hasDerivAt_freeFlow u (Z k)).deriv]
  ext
  · simp
  · simp

lemma variationSize_smul_accel {u : ℝ} (hu : 0 < u) (a : Pos) :
    variationSize (u • a, a) u = 2 * ‖a‖ := by
  have hnorm : ‖u • a‖ = u * ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu]
  unfold variationSize
  change ‖a‖ + ‖u • a‖ / u = 2 * ‖a‖
  rw [hnorm]
  field_simp [hu.ne']
  ring

lemma predictionIndexSet_zero_one_three : predictionIndexSet (0 : Fin 3) 1 = {2} := by
  decide

lemma predictionIndexSet_zero_one_three_erase :
    (predictionIndexSet (0 : Fin 3) 1).erase 2 = ∅ := by
  decide

noncomputable def eThree : Pos := sureBasis (0 : Fin 3)

lemma eThree_ne_zero : eThree ≠ 0 := by
  intro h
  have h1 : (eThree : Fin 3 → ℝ) 0 = 1 := by
    simp [eThree, sureBasis]
  rw [h] at h1
  simp at h1

lemma norm_rieszKernel_eThree_pos (α : ℝ) : 0 < ‖rieszKernel α eThree‖ := by
  rw [norm_rieszKernel α eThree_ne_zero]
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr eThree_ne_zero) _

noncomputable def Zthree : Config 3 := fun l =>
  if l = 2 then ((0 : Pos), (0 : Pos)) else (eThree, (0 : Pos))

lemma Zthree_zero : Zthree 0 = (eThree, (0 : Pos)) := by
  simp [Zthree]

lemma Zthree_one : Zthree 1 = (eThree, (0 : Pos)) := by
  simp [Zthree]

lemma Zthree_two : Zthree 2 = ((0 : Pos), (0 : Pos)) := by
  simp [Zthree]

lemma newtonAccel_Zthree_two (α : ℝ) :
    newtonAccel α 3 Zthree 2 = ((-2 / 3 : ℝ) • rieszKernel α eThree) := by
  unfold newtonAccel
  rw [show Finset.univ.erase (2 : Fin 3) = ({0, 1} : Finset (Fin 3)) by decide]
  ext i
  simp [Zthree, eThree, rieszKernel_neg, position]
  ring

lemma norm_newtonAccel_Zthree_two (α : ℝ) :
    ‖newtonAccel α 3 Zthree 2‖ = (2 / 3 : ℝ) * ‖rieszKernel α eThree‖ := by
  rw [newtonAccel_Zthree_two, norm_smul, Real.norm_eq_abs]
  norm_num [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / 3)]

lemma predictionW_Zthree (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (lval : ℝ) :
    predictionW α χ row 3 lval 0 1 2 Zthree =
      (2 / 3 : ℝ) * ‖rieszKernel α eThree‖ := by
  unfold predictionW
  rw [predictionIndexSet_zero_one_three_erase]
  simp [Zthree, rieszKernel_neg, position]
  ring

lemma variationSize_backgroundVariation_one_Zthree
    (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    {n : ℕ} {s : ℝ} {u : ℝ} (hu : 0 < u) :
    variationSize (backgroundVariation α χ row Φ n s 3 0 1 1 2 u Zthree) u =
      2 * ‖newtonAccel α 3 Zthree 2‖ := by
  have hk : (2 : Fin 3) ∈ predictionIndexSet (0 : Fin 3) 1 := by decide
  rw [backgroundVariation_one_eq_free (α := α) (n := n) (s := s) (N := 3)
    (i := 0) (j := 1) (k := 2) χ row Φ Zthree hk
    predictionIndexSet_zero_one_three_erase u]
  exact variationSize_smul_accel hu _

lemma variationSize_backgroundVariation_one_Zthree_eq_W
    (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    {n : ℕ} {s : ℝ} {u : ℝ} (hu : 0 < u) :
    variationSize (backgroundVariation α χ row Φ n s 3 0 1 1 2 u Zthree) u =
      2 * predictionW α χ row 3 (signB row 3) 0 1 2 Zthree := by
  rw [variationSize_backgroundVariation_one_Zthree α χ row Φ hu,
    norm_newtonAccel_Zthree_two, predictionW_Zthree]

theorem not_nonempty_S5VariationInputAdd_Zthree
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn : 1 ≤ n) (s : ℝ)
    (C0 C0' : ℝ) :
    ¬ Nonempty (RieszChaos.ProofsB.S5Additive.S5VariationInputAdd
      α T f χ row flow n s 3 0 1 Zthree C0 C0') := by
  rintro ⟨h⟩
  let u : ℝ := signH row 3
  have hu_pos : 0 < u := by
    unfold u signH
    exact lengthScale_pos (row.h : ℝ) (by norm_num)
  have hk : (2 : Fin 3) ∈ predictionIndexSet (0 : Fin 3) 1 := by decide
  have hbound := h.delta_bounds 1 2 hk u ⟨hu_pos.le, le_rfl⟩
  have hvar := variationSize_backgroundVariation_one_Zthree_eq_W
    (α := α) (n := n) (s := s) (u := u) χ row flow.Φ hu_pos
  rw [hvar] at hbound
  have hWpos : 0 < predictionW α χ row 3 (signB row 3) 0 1 2 Zthree := by
    rw [predictionW_Zthree]
    exact mul_pos (by norm_num) (norm_rieszKernel_eThree_pos α)
  have hle : h.delta 1 2 ≤
      predictionW α χ row 3 (signB row 3) 0 1 2 Zthree := by
    cases n with
    | zero => omega
    | succ m =>
        cases m with
        | zero =>
            have hfin := h.delta_final 2 hk
            rw [predictionIndexSet_zero_one_three] at hfin
            simp [predictionBStar, predictionJ] at hfin
            simpa [predictionW_Zthree] using hfin
        | succ m' =>
            have ht : 0 < (m' + 1 + 1) - 1 := by omega
            have hcoarse := h.delta_coarse 0 ht 2 hk
            rw [predictionIndexSet_zero_one_three] at hcoarse
            simp [predictionBStar, predictionJ] at hcoarse
            simpa [predictionW_Zthree] using hcoarse
  linarith

end RieszChaos

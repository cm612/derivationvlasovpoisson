module

public import VPFPChaos.Tracking.H3P1Support

/-!
# P1 kernel: almost-everywhere comparison of `Hk` along `Fin.append`

For fixed retained phases and `j = 1` or `j = 2`, outside a null set of
projected phases the cross terms in `Hk (k + j) (Fin.append z y)` are
nonnegative by A1 (`g >= 0`).  Hence the extra kinetic energy of the projected
variables separates:
`Hk k z + ∑ |v_y|² <= Hk (k + j) (Fin.append z y)`.
Since `lam` is antitone, this yields the exponential comparison with weight
`exp (-(lam T * ∑ |v_y|²))`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The internal `Hk` on one coordinate is its kinetic energy. -/
lemma trkH3_p1_Hk_one (φ : Pos → ℝ) (N : ℕ) (y : Fin 1 → Phase) :
    trkH3_Hk φ N 1 y = ∑ l : Fin 1, ‖(y l).2‖ ^ 2 := by
  unfold trkH3_Hk
  have hzero : (∑ i : Fin 1, ∑ j : Fin 1,
      if i < j then trkH3_g φ (trkH3_a N) ((y i).1 - (y j).1) else 0) = 0 := by
    simp
  rw [hzero]
  ring

/-- The internal `Hk` on two coordinates is kinetic energy plus the pair term. -/
lemma trkH3_p1_Hk_two (φ : Pos → ℝ) (N : ℕ) (y : Fin 2 → Phase) :
    trkH3_Hk φ N 2 y = (∑ l : Fin 2, ‖(y l).2‖ ^ 2)
      + (2 / (N : ℝ)) * trkH3_g φ (trkH3_a N) ((y 0).1 - (y 1).1) := by
  unfold trkH3_Hk
  rw [Fin.sum_univ_two]
  have h2 : (∑ i : Fin 2, ∑ j : Fin 2,
      if i < j then trkH3_g φ (trkH3_a N) ((y i).1 - (y j).1) else 0) =
      trkH3_g φ (trkH3_a N) ((y 0).1 - (y 1).1) := by
    rw [Fin.sum_univ_two]
    simp
  rw [h2]

/-- Almost-everywhere lower bound for the `j = 1` projection. -/
lemma trkH3_p1_Hk_append_lower_ae_one {φ : Pos → ℝ}
    (hφ : trkH3_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (z : Fin k → Phase) :
    ∀ᵐ y ∂(volume : Measure (Fin 1 → Phase)),
      trkH3_Hk φ N k z + (∑ l : Fin 1, ‖(y l).2‖ ^ 2) ≤
        trkH3_Hk φ N (k + 1) (Fin.append z y) := by
  have ha : 0 < trkH3_a N := trkH3_p1_a_pos (by omega : 1 ≤ N)
  have hg := trkH3_p1_g_nonneg hφ ha
  let B : Set (Fin 1 → Phase) :=
    ⋃ i : Fin k, {y : Fin 1 → Phase | (y 0).1 = (z i).1}
  have hB : (volume : Measure (Fin 1 → Phase)) B = 0 := by
    refine measure_iUnion_null fun i => ?_
    simpa using trkH3_p1_volume_coord_position_eq_null (0 : Fin 1) (z i).1
  have hae : ∀ᵐ y ∂(volume : Measure (Fin 1 → Phase)), y ∉ B := by
    rw [MeasureTheory.ae_iff]
    have hcompl : {y : Fin 1 → Phase | ¬ y ∉ B} = B := by
      ext y; simp only [Set.mem_ofPred_eq, not_not]
    rw [hcompl]
    exact hB
  filter_upwards [hae] with y hy
  have hcross_nn : ∀ i : Fin k,
      0 ≤ trkH3_g φ (trkH3_a N) ((z i).1 - (y 0).1) := by
    intro i
    have hne : (y 0).1 ≠ (z i).1 := by
      intro heq
      exact hy (Set.mem_iUnion.mpr ⟨i, heq⟩)
    refine hg _ ?_
    exact sub_ne_zero.mpr (Ne.symm hne)
  have hdecomp := trkH3_p1_Hk_append_decomp φ N k 1 z y
  rw [trkH3_p1_Hk_one] at hdecomp
  rw [hdecomp]
  have hinner_nn : ∀ i : Fin k, 0 ≤ ∑ l : Fin 1,
      trkH3_g φ (trkH3_a N) ((z i).1 - (y l).1) := by
    intro i
    rw [Fin.sum_univ_one]
    exact hcross_nn i
  have hsum_nn : 0 ≤ ∑ i : Fin k, ∑ l : Fin 1,
      trkH3_g φ (trkH3_a N) ((z i).1 - (y l).1) :=
    Finset.sum_nonneg fun i _ => hinner_nn i
  have hcoef : 0 ≤ 2 / (N : ℝ) := by positivity
  have hprod : 0 ≤ (2 / (N : ℝ)) * ∑ i : Fin k, ∑ l : Fin 1,
      trkH3_g φ (trkH3_a N) ((z i).1 - (y l).1) :=
    mul_nonneg hcoef hsum_nn
  linarith

/-- Almost-everywhere lower bound for the `j = 2` projection. -/
lemma trkH3_p1_Hk_append_lower_ae_two {φ : Pos → ℝ}
    (hφ : trkH3_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) (z : Fin k → Phase) :
    ∀ᵐ y ∂(volume : Measure (Fin 2 → Phase)),
      trkH3_Hk φ N k z + (∑ l : Fin 2, ‖(y l).2‖ ^ 2) ≤
        trkH3_Hk φ N (k + 2) (Fin.append z y) := by
  have ha : 0 < trkH3_a N := trkH3_p1_a_pos (by omega : 1 ≤ N)
  have hg := trkH3_p1_g_nonneg hφ ha
  let Bc : Set (Fin 2 → Phase) :=
    ⋃ i : Fin k, ⋃ l : Fin 2, {y : Fin 2 → Phase | (y l).1 = (z i).1}
  let Bi : Set (Fin 2 → Phase) := {y : Fin 2 → Phase | (y 0).1 = (y 1).1}
  have hBc : (volume : Measure (Fin 2 → Phase)) Bc = 0 := by
    refine measure_iUnion_null fun i => ?_
    refine measure_iUnion_null fun l => ?_
    simpa using trkH3_p1_volume_coord_position_eq_null l (z i).1
  have hBi : (volume : Measure (Fin 2 → Phase)) Bi = 0 :=
    trkH3_p1_volume_pair_position_eq_null_fin2
  have hB : (volume : Measure (Fin 2 → Phase)) (Bc ∪ Bi) = 0 :=
    measure_union_null hBc hBi
  have hae : ∀ᵐ y ∂(volume : Measure (Fin 2 → Phase)), y ∉ Bc ∪ Bi := by
    rw [MeasureTheory.ae_iff]
    have hcompl : {y : Fin 2 → Phase | ¬ y ∉ Bc ∪ Bi} = Bc ∪ Bi := by
      ext y; simp only [Set.mem_ofPred_eq, not_not]
    rw [hcompl]
    exact hB
  filter_upwards [hae] with y hy
  have hyc : y ∉ Bc := fun h => hy (Set.mem_union_left Bi h)
  have hyi : y ∉ Bi := fun h => hy (Set.mem_union_right Bc h)
  have hcross_nn : ∀ (i : Fin k) (l : Fin 2),
      0 ≤ trkH3_g φ (trkH3_a N) ((z i).1 - (y l).1) := by
    intro i l
    have hne : (y l).1 ≠ (z i).1 := by
      intro heq
      exact hyc (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨l, heq⟩⟩)
    refine hg _ ?_
    exact sub_ne_zero.mpr (Ne.symm hne)
  have hint_nn : 0 ≤ trkH3_g φ (trkH3_a N) ((y 0).1 - (y 1).1) := by
    refine hg _ ?_
    intro hzero
    have heq : (y 0).1 = (y 1).1 := sub_eq_zero.mp hzero
    exact hyi heq
  have hdecomp := trkH3_p1_Hk_append_decomp φ N k 2 z y
  rw [trkH3_p1_Hk_two] at hdecomp
  rw [hdecomp]
  have hsum_nn : 0 ≤ ∑ i : Fin k, ∑ l : Fin 2,
      trkH3_g φ (trkH3_a N) ((z i).1 - (y l).1) :=
    Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun l _ => hcross_nn i l
  have hcoef : 0 ≤ 2 / (N : ℝ) := by positivity
  have hprod1 : 0 ≤ (2 / (N : ℝ)) *
      trkH3_g φ (trkH3_a N) ((y 0).1 - (y 1).1) :=
    mul_nonneg hcoef hint_nn
  have hprod2 : 0 ≤ (2 / (N : ℝ)) * ∑ i : Fin k, ∑ l : Fin 2,
      trkH3_g φ (trkH3_a N) ((z i).1 - (y l).1) :=
    mul_nonneg hcoef hsum_nn
  linarith

/-- Combined almost-everywhere lower bound for `j = 1` or `j = 2`. -/
lemma trkH3_p1_Hk_append_lower_ae {φ : Pos → ℝ}
    (hφ : trkH3_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) {k j : ℕ} (hj : j = 1 ∨ j = 2)
    (z : Fin k → Phase) :
    ∀ᵐ y ∂(volume : Measure (Fin j → Phase)),
      trkH3_Hk φ N k z + (∑ l : Fin j, ‖(y l).2‖ ^ 2) ≤
        trkH3_Hk φ N (k + j) (Fin.append z y) := by
  rcases hj with rfl | rfl
  · exact trkH3_p1_Hk_append_lower_ae_one hφ hN k z
  · exact trkH3_p1_Hk_append_lower_ae_two hφ hN k z

/-- Exponential comparison obtained from the `Hk` lower bound and `lam T <= lam s`. -/
lemma trkH3_p1_exp_compare_ae {φ : Pos → ℝ}
    (hφ : trkH3_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) {k j : ℕ} (hj : j = 1 ∨ j = 2)
    {lam : ℝ → ℝ} {T s : ℝ} (hlam : trkH4_lamODE lam T)
    (hs : s ∈ Icc (0 : ℝ) T) (z : Fin k → Phase) :
    ∀ᵐ y ∂(volume : Measure (Fin j → Phase)),
      Real.exp (lam s * trkH3_Hk φ N k z) ≤
        Real.exp (lam s * trkH3_Hk φ N (k + j) (Fin.append z y)) *
          Real.exp (-(lam T * ∑ l : Fin j, ‖(y l).2‖ ^ 2)) := by
  have hlow := trkH3_p1_Hk_append_lower_ae hφ hN hj z
  have hlam_pos : 0 < lam s := hlam.1 s hs
  have hTle : lam T ≤ lam s := trkH3_p1_lam_T_le hlam hs
  filter_upwards [hlow] with y hy
  let V : ℝ := ∑ l : Fin j, ‖(y l).2‖ ^ 2
  have hVnn : 0 ≤ V := Finset.sum_nonneg fun l _ => sq_nonneg _
  have hmul : lam s * (trkH3_Hk φ N k z + V) ≤
      lam s * trkH3_Hk φ N (k + j) (Fin.append z y) :=
    mul_le_mul_of_nonneg_left hy hlam_pos.le
  have hmul' : lam s * trkH3_Hk φ N k z + lam s * V ≤
      lam s * trkH3_Hk φ N (k + j) (Fin.append z y) := by
    linarith
  have hTV : lam T * V ≤ lam s * V :=
    mul_le_mul_of_nonneg_right hTle hVnn
  have hstep : lam s * trkH3_Hk φ N k z ≤
      lam s * trkH3_Hk φ N (k + j) (Fin.append z y) - lam T * V := by
    linarith
  have hexp := Real.exp_le_exp.mpr hstep
  simpa [V, sub_eq_add_neg, Real.exp_add] using hexp

end VPFPChaos.Tracking.H3

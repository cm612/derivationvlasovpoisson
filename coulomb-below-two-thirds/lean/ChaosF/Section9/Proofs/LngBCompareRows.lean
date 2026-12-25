module

public import ChaosF.Section9.Proofs.LngBComparePair
public import ChaosF.Section9.Proofs.OmiMixedPoint
public import ChaosF.Gen.EnvVel

/-! # Rows of the symmetric difference of two score sums -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set Classical

variable {N : ℕ}

lemma lngB_compare_nonneg (E : Env) (Z : Config N) (i j : Fin N) :
    0 ≤ Fω E Z i j := by
  unfold Fω charge
  positivity

lemma lngB_compare_symm (E : Env) (Z : Config N) (i j : Fin N) :
    Fω E Z i j = Fω E Z j i := by
  unfold Fω Env.K
  rw [norm_sub_rev (Z i).1, norm_sub_rev (Z i).2,
    show (Z i).1 - (Z j).1 = -((Z j).1 - (Z i).1) by abel, coreForce_neg, norm_neg]

lemma lngB_compare_rows (A B : Finset (Fin N)) (f : Fin N → Fin N → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (hs : ∀ i j, f i j = f j i) :
    (∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j ∧ ¬ (i ∈ B ∩ A ∧ j ∈ B ∩ A)), f i j) ≤
      ∑ i ∈ B \ A, ∑ j ∈ B, f i j := by
  let g := fun i j => if i ∉ A ∧ i < j then f i j else 0
  let h := fun i j => if i ∉ A ∧ j < i then f i j else 0
  calc
    _ ≤ ∑ i ∈ B, ∑ j ∈ B, (g i j + h j i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun j hj => ?_
      simp only [Finset.mem_inter, hi, hj, true_and, g, h, hs j i]
      have := hf i j
      split_ifs <;> grind
    _ = ∑ i ∈ B, ∑ j ∈ B, (g i j + h i j) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => h j i)]
    _ ≤ _ := by
      have he : B \ A = B.filter (fun i => i ∉ A) := by ext; simp
      rw [he, Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases ha : i ∈ A
      · simp [g, h, ha]
      rw [ite_eq_left ha]
      refine Finset.sum_le_sum fun j _ => ?_
      rcases lt_trichotomy i j with hlt | heq | hgt
      · simp [g, h, ha, hlt, hlt.not_gt]
      · subst j
        simpa [g,h] using hf i i
      · simp [g, h, ha, hgt, hgt.not_gt]

theorem lngB_compare_both (hN : 2 ≤ N) {pad Cf cf : ℝ} (E : Env)
    (hE : E.Good pad Cf cf) {t : ℝ} (ht : t ∈ Icc 0 E.T) (Z : Config N)
    (A B : Finset (Fin N)) :
    |charge N * pairSum A (pairS E.s (E.K N) t) Z -
      charge N * pairSum B (pairS E.s (E.K N) t) Z| ≤
      2 * Cf * ((∑ i ∈ A \ B, ∑ j ∈ A, Fω E Z i j) +
        ∑ i ∈ B \ A, ∑ j ∈ B, Fω E Z i j) := by
  have h (X Y : Finset (Fin N)) :=
    (lngB_compare_subset hN E hE ht Z (X ∩ Y) X Finset.inter_subset_left).trans
      (mul_le_mul_of_nonneg_left
        (lngB_compare_rows Y X _ (lngB_compare_nonneg E Z) (lngB_compare_symm E Z))
        (mul_nonneg (by norm_num) hE.data.C_pos.le))
  have h' := h B A
  rw [Finset.inter_comm B A, abs_sub_comm] at h'
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add (h A B) h')

end ChaosF.Proofs

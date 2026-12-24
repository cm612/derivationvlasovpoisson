module

public import ChaosF.Setting.Basic

/-! # Repulsion across the cut of a top-projection subset -/

@[expose] public section

namespace ChaosF.Proofs

open Finset

/-- Internal forces within the subset cancel, and forces across its boundary have
nonnegative projection on the ordering direction. -/
theorem out_affine_cut {n : ℕ} (q : ℝ) (hq : 0 < q) (K : Pos → Pos)
    (hrad : ∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, K x = g ‖x‖ • x)
    (X : Fin n → Pos) (e : Pos) (A : Finset (Fin n))
    (htop : ∀ i ∈ A, ∀ j ∉ A, inner ℝ (X j) e ≤ inner ℝ (X i) e) :
    0 ≤ ∑ i ∈ A, inner ℝ (q • ∑ j ∈ Finset.univ.erase i, K (X i - X j)) e := by
  classical
  obtain ⟨g, hg, hK⟩ := hrad
  let P := fun i j : Fin n => inner ℝ (q • K (X i - X j)) e
  have hzero (i : Fin n) : P i i = 0 := by
    simp [P, hK]
  have hodd (i j : Fin n) : P j i = -P i j := by
    unfold P
    rw [← neg_sub (X i) (X j), hK (-(X i - X j)), norm_neg, smul_neg,
      smul_neg, inner_neg_left, hK (X i - X j)]
  have hcancel : ∑ i ∈ A, ∑ j ∈ A, P i j = 0 := by
    have hswap : ∑ i ∈ A, ∑ j ∈ A, P i j = -(∑ i ∈ A, ∑ j ∈ A, P i j) := by
      calc
        ∑ i ∈ A, ∑ j ∈ A, P i j = ∑ i ∈ A, ∑ j ∈ A, P j i := Finset.sum_comm
        _ = _ := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => hodd i j
    linarith
  have hrow (i : Fin n) (_ : i ∈ A) :
      inner ℝ (q • ∑ j ∈ Finset.univ.erase i, K (X i - X j)) e =
        (∑ j ∈ (Finset.univ \ A), P i j) + ∑ j ∈ A, P i j := by
    rw [Finset.smul_sum, sum_inner]
    change (∑ j ∈ Finset.univ.erase i, P i j) = _
    have herase := Finset.sum_erase_add Finset.univ (P i) (Finset.mem_univ i)
    rw [hzero, add_zero] at herase
    rw [herase, Finset.sum_sdiff (Finset.subset_univ A)]
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, hcancel, add_zero]
  refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
  have hji := htop i hi j (Finset.mem_sdiff.mp hj).2
  unfold P
  rw [hK, real_inner_smul_left, real_inner_smul_left, inner_sub_left]
  exact mul_nonneg hq.le (mul_nonneg (hg _) (sub_nonneg.mpr hji))

end ChaosF.Proofs

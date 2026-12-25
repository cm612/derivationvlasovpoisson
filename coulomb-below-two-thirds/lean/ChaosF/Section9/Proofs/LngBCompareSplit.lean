module

public import ChaosF.Section9.Proofs.LngBCompareRows
public import ChaosF.Section3.Proofs.VelC3
public import ChaosF.Section2.Proofs.ExtKernel

/-! # Same-group, near, and far parts of a missing row -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set Classical

variable {N : ℕ}

noncomputable def lngB_compare_inside (E : Env) (Z : Config N) (A : Finset (Fin N)) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), Fω E Z i j

lemma lngB_compare_inside_row (E : Env) (Z : Config N) (A : Finset (Fin N))
    (i : Fin N) (hi : i ∈ A) :
    (∑ j ∈ A, Fω E Z i j) ≤ 2 * lngB_compare_inside E Z A := by
  have hd (j : Fin N) : Fω E Z j j = 0 := by simp [Fω]
  calc
    _ ≤ ∑ l ∈ A, ∑ j ∈ A, Fω E Z l j :=
      Finset.single_le_sum (f := fun l => ∑ j ∈ A, Fω E Z l j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => lngB_compare_nonneg ..) hi
    _ = _ := by
      rw [vlc_sum_pairs A _ hd, lngB_compare_inside, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [two_mul, lngB_compare_symm E Z j l]

noncomputable def lngB_compare_near (E : Env) (Z : Config N) (d : ℝ)
    (g : Fin N → Finset (Fin N)) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ∉ g i ∧ ‖(Z i).1 - (Z j).1‖ ≤ d),
    charge N * ‖E.K N ((Z i).1 - (Z j).1)‖

lemma lngB_compare_split_row (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ) (Z : Config N)
    (d : ℝ) (hd : 0 < d) (g : Fin N → Finset (Fin N)) (A : Finset (Fin N))
    (i : Fin N) (hi : i ∈ g i) :
    (∑ j ∈ A, Fω E Z i j) ≤
      2 * lngB_compare_inside E Z (g i) + lngB_compare_near E Z d g i +
        (A.card : ℝ) * (charge N * (d ^ 2)⁻¹) := by
  let f := fun j => charge N * ‖E.K N ((Z i).1 - (Z j).1)‖
  let p := fun j => j ∉ g i ∧ ‖(Z i).1 - (Z j).1‖ ≤ d
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hf (j : Fin N) : 0 ≤ f j := mul_nonneg hq (norm_nonneg _)
  have hle (j : Fin N) : Fω E Z i j ≤ f j :=
    mul_le_of_le_one_right (hf j) (min_le_left ..)
  have he : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hcap : 0 ≤ charge N * (d ^ 2)⁻¹ := by positivity
  calc
    _ ≤ ∑ j ∈ A, (((if j ∈ g i then Fω E Z i j else 0) +
        (if p j then f j else 0)) + charge N * (d ^ 2)⁻¹) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j ∈ g i
      · simp [p, hj, hcap]
      rw [ite_eq_right hj, zero_add]
      by_cases hp : p j
      · rw [ite_eq_left hp]
        exact (hle j).trans (le_add_of_nonneg_right hcap)
      rw [ite_eq_right hp, zero_add]
      have hr : d ≤ ‖(Z i).1 - (Z j).1‖ := (lt_of_not_ge fun h => hp ⟨hj,h⟩).le
      exact (hle j).trans (mul_le_mul_of_nonneg_left
        ((xt_coreForce_norm hζ he _).trans (inv_anti₀ (by positivity : 0 < d ^ 2) (by gcongr))) hq)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.sum_filter, ← Finset.sum_filter]
      refine add_le_add (add_le_add ?_ ?_) le_rfl
      · refine le_trans ?_ (lngB_compare_inside_row E Z (g i) i hi)
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => (Finset.mem_filter.mp hj).2)
          fun _ _ _ => lngB_compare_nonneg ..
      · exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun j _ _ => hf j)

end ChaosF.Proofs

module
public import RepulsiveChaos.Likelihood.Outer.ChainProof

/-! A06: deterministic use of the signed row before taking absolute values,
and the split of the repeated-source term at the averaging radius. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology CoulombCutoff

theorem outer_near_repeated_algebra {N : ℕ} (g D : Fin N → Fin N → Pos) (r : Fin N → Fin N → ℝ)
    (y τ Gabs Gsigned Dnear Dmid Dfar grow : ℝ)
    (hG : 0 ≤ Gabs) (hS : 0 ≤ Gsigned) (hDnear : 0 ≤ Dnear) (hDmid : 0 ≤ Dmid)
    (hDfar : 0 ≤ Dfar) (hgrow : 0 ≤ grow) (hyτ : y ≤ τ)
    (hg : ∀ i j, i ≠ j → ‖g i j‖ ≤ Gabs)
    (hsigned : ∀ i, ‖∑ j ∈ Finset.univ.erase i, g i j‖ ≤ Gsigned)
    (hrow : ∀ i, (∑ j ∈ Finset.univ.erase i, ‖g i j‖) ≤ grow)
    (hnear : (∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => r i j ≤ y), ‖D i j‖) ≤ Dnear)
    (hmid : (∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => r i j ≤ τ), ‖D i j‖) ≤ Dmid)
    (hfar : ∀ i j, i ≠ j → τ < r i j → ‖D i j‖ ≤ Dfar) :
    |∑ i, inner ℝ (∑ j ∈ Finset.univ.erase i, g i j)
      (∑ k ∈ (Finset.univ.erase i).filter (fun k => r i k ≤ y), D i k)| +
      (∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => y < r i j), |inner ℝ (g i j) (D i j)|) ≤
    Gsigned*Dnear + Gabs*Dmid + Dfar*((N:ℝ)*grow) := by
  classical
  have hfirst : |∑ i, inner ℝ (∑ j ∈ Finset.univ.erase i, g i j)
      (∑ k ∈ (Finset.univ.erase i).filter (fun k => r i k ≤ y), D i k)| ≤ Gsigned*Dnear := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∑ i, ‖inner ℝ (∑ j ∈ Finset.univ.erase i, g i j)
          (∑ k ∈ (Finset.univ.erase i).filter (fun k => r i k ≤ y), D i k)‖ := norm_sum_le _ _
      _ ≤ ∑ i, Gsigned*∑ k ∈ (Finset.univ.erase i).filter (fun k => r i k ≤ y), ‖D i k‖ := by
        apply Finset.sum_le_sum
        intro i hi
        refine (norm_inner_le_norm _ _).trans ?_
        exact mul_le_mul (hsigned i) (norm_sum_le _ _) (norm_nonneg _) hS
      _ = Gsigned*(∑ i, ∑ k ∈ (Finset.univ.erase i).filter (fun k => r i k ≤ y), ‖D i k‖) := by
        rw [Finset.mul_sum]
      _ ≤ Gsigned*Dnear := mul_le_mul_of_nonneg_left hnear hS
  have hpt (i j : Fin N) (hij : j ≠ i) :
      (if y < r i j then |inner ℝ (g i j) (D i j)| else 0) ≤
      (if r i j ≤ τ then Gabs*‖D i j‖ else Dfar*‖g i j‖) := by
    by_cases hy : y < r i j
    · rw [if_pos hy]
      rw [← Real.norm_eq_abs]
      refine (norm_inner_le_norm _ _).trans ?_
      by_cases hτ : r i j ≤ τ
      · rw [if_pos hτ]
        exact mul_le_mul_of_nonneg_right (hg i j hij.symm) (norm_nonneg _)
      · rw [if_neg hτ,mul_comm Dfar]
        exact mul_le_mul_of_nonneg_left (hfar i j hij.symm (lt_of_not_ge hτ)) (norm_nonneg _)
    · rw [if_neg hy]
      split <;> positivity
  have hsecond : (∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => y < r i j),
      |inner ℝ (g i j) (D i j)|) ≤ Gabs*Dmid+Dfar*((N:ℝ)*grow) := by
    simp_rw [Finset.sum_filter]
    calc
      _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, (if r i j ≤ τ then Gabs*‖D i j‖ else Dfar*‖g i j‖) := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpt i j (Finset.ne_of_mem_erase hj)
      _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i,
          ((if r i j ≤ τ then Gabs*‖D i j‖ else 0) + Dfar*‖g i j‖) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        by_cases hτ : r i j ≤ τ <;> simp [hτ]
        positivity
      _ = Gabs*(∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => r i j ≤ τ), ‖D i j‖) +
          Dfar*(∑ i, ∑ j ∈ Finset.univ.erase i, ‖g i j‖) := by
        simp_rw [Finset.sum_filter,Finset.sum_add_distrib,Finset.mul_sum,mul_ite,mul_zero]
      _ ≤ _ := by
        apply add_le_add (mul_le_mul_of_nonneg_left hmid hG)
        apply mul_le_mul_of_nonneg_left _ hDfar
        calc
          _ ≤ ∑ _i : Fin N, grow := Finset.sum_le_sum fun i _ => hrow i
          _ = _ := by simp
  linarith

end RepulsiveChaos

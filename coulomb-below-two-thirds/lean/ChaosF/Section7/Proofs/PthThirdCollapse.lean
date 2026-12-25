module

public import ChaosF.Section7.Proofs.PthCompareSum

@[expose] public section

namespace ChaosF.Proofs

open Classical

/-- Move an inner third-label sum to the original label set using its support. -/
private theorem pth_third_expand {ι : Type*} (R S : Finset ι) (hRS : R ⊆ S)
    (w : ℝ) (T D : ι → ℝ) :
    w * (∑ k ∈ R, T k * D k) = ∑ k ∈ S, (if k ∈ R then w * T k else 0) * D k := by
  calc
    _ = ∑ k ∈ R, (if k ∈ R then w * T k else 0) * D k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk, mul_assoc]
    _ = _ := Finset.sum_subset hRS (fun k _ hk => by rw [ite_eq_right hk, zero_mul])

/-- Collect retained triples by third label and original target, preserving
nonnegative coefficients independently of the values assigned to the third labels. -/
theorem pth_third_collapse {N : ℕ} (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    (W T : Fin N → Fin N → ℝ) (H : Fin N → Fin N → Prop) (P : Fin N → Prop)
    (hw : ∀ i j, 0 ≤ W i j) (ht : ∀ i k, 0 ≤ T i k)
    (hp : ∀ i j, Q i j → ∀ k ∈ (S.erase i).erase j, H i k → P k) :
    ∃ V : Fin N → Fin N → ℝ, (∀ k j, 0 ≤ V k j) ∧ ∀ D : Fin N → ℝ,
      pth_total S Q (fun i j => W i j * ∑ k ∈ ((S.erase i).erase j).filter (H i), T i k * D k) =
        pth_total S (fun k _ => P k) (fun k j => V k j * D k) := by
  classical
  let R := fun i j => ((S.erase i).erase j).filter (H i)
  let A := fun k i j => if k ∈ R i j then W i j * T i k else 0
  let V := fun k i => ∑ j ∈ (S.erase i).filter (Q i), A k i j
  have hVzero (k i : Fin N) (hz : i = k ∨ ¬ P k) : V k i = 0 := by
    unfold V
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : k ∉ R i j := by
      intro hk
      obtain ⟨he, hH⟩ := Finset.mem_filter.mp hk
      rcases hz with hi | hP
      · have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
        exact hki hi.symm
      · exact hP (hp i j (Finset.mem_filter.mp hj).2 k he hH)
    simp only [A, ite_eq_right hnot]
  refine ⟨V, fun k i => Finset.sum_nonneg fun j _ => ?_, ?_⟩
  · unfold A
    split
    · exact mul_nonneg (hw i j) (ht i k)
    · exact le_rfl
  intro D
  have hR (i j : Fin N) : R i j ⊆ S :=
    (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have he (i j : Fin N) :
      W i j * (∑ k ∈ R i j, T i k * D k) = ∑ k ∈ S, A k i j * D k := by
    refine (pth_third_expand (R i j) S (hR i j) (W i j) (T i) D).trans ?_
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ∈ R i j <;> simp [A, hk]
  calc
    _ = ∑ i ∈ S, ∑ k ∈ S, V k i * D k := by
      unfold pth_total
      change (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (Q i), W i j * ∑ k ∈ R i j, T i k * D k) = _
      simp_rw [he]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ k ∈ S, ∑ i ∈ S, V k i * D k := Finset.sum_comm
    _ = _ := by
      unfold pth_total
      refine Finset.sum_congr rfl fun k _ => ?_
      symm
      apply Finset.sum_subset ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
      intro i hi hnot
      have hz : i = k ∨ ¬ P k := by
        by_cases hik : i = k
        · exact Or.inl hik
        · exact Or.inr fun hp' => hnot (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hik, hi⟩, hp'⟩)
      change V k i * D k = 0
      rw [hVzero k i hz, zero_mul]

end ChaosF.Proofs

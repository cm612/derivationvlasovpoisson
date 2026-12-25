module

public import ChaosF.Section3.Proofs.RegHyp

/-! # Multiplicity bounds for the group impulse -/

@[expose] public section

namespace ChaosF.Proofs

/-- Each label in the group sum is counted at most once per representative in
its own group. -/
lemma out_group_count {N n : ℕ} (D : S3.Block N) (J U : Finset (Fin N))
    (h : ∀ j ∈ J, D.grp j ⊆ Uᶜ ∧ (D.grp j).card ≤ n)
    (F : Fin N → ℝ) (hF : ∀ i, 0 ≤ F i) :
    (∑ j ∈ J, ∑ i ∈ D.grp j, F i) ≤ (n : ℝ) * ∑ i ∈ Uᶜ, F i := by
  classical
  have hfilter (j : Fin N) (hj : j ∈ J) :
      Uᶜ.filter (fun i => i ∈ D.grp j) = D.grp j := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right, fun hi => ⟨(h j hj).1 hi, hi⟩⟩
  have hcard (i : Fin N) : (J.filter fun j => i ∈ D.grp j).card ≤ n := by
    by_cases hne : (J.filter fun j => i ∈ D.grp j).Nonempty
    · obtain ⟨j, hj⟩ := hne
      obtain ⟨hjJ, hji⟩ := Finset.mem_filter.mp hj
      have hsub : (J.filter fun k => i ∈ D.grp k) ⊆ D.grp j := by
        intro k hk
        rw [← rh_grp_eq D hji]
        exact mem_grp_symm D (Finset.mem_filter.mp hk).2
      exact (Finset.card_le_card hsub).trans (h j hjJ).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le n
  calc
    _ = ∑ j ∈ J, ∑ i ∈ Uᶜ, if i ∈ D.grp j then F i else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter, hfilter j hj]
    _ = ∑ i ∈ Uᶜ, ∑ j ∈ J.filter (fun j => i ∈ D.grp j), F i := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i) (hF i)

/-- A uniform bound per label gives a bound by the representative count
times the maximum group size. -/
lemma out_group_count_card {N n : ℕ} (D : S3.Block N) (J U : Finset (Fin N))
    (h : ∀ j ∈ J, D.grp j ⊆ Uᶜ ∧ (D.grp j).card ≤ n)
    (F : Fin N → ℝ) {B : ℝ} (hB : 0 ≤ B) (hF : ∀ i ∈ Uᶜ, F i ≤ B) :
    (∑ j ∈ J, ∑ i ∈ D.grp j, F i) ≤ (J.card : ℝ) * (n : ℝ) * B := by
  calc
    _ ≤ ∑ _j ∈ J, (n : ℝ) * B := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ _i ∈ D.grp j, B := Finset.sum_le_sum fun i hi => hF i ((h j hj).1 hi)
        _ = ((D.grp j).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (h j hj).2) hB
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end ChaosF.Proofs

module

public import ChaosF.Section4.FrameDefs

/-! # Summing the velocity differences from dyadic counts -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

theorem lngC_conc_dyadic {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ)
    (a D C k : ℝ) (ha : 0 < a) (hD : a ≤ D) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (m : ℕ) (hm : D ≤ 2 ^ m * a) (hx : ∀ i ∈ S, x i ≤ D)
    (hcount : ∀ d ∈ Icc a D,
      ((S.filter fun i => d ≤ x i).card : ℝ) ≤ C * (k * (D / d))) :
    (∑ i ∈ S.filter (fun i => a ≤ x i), x i) ≤ ((m : ℝ) + 1) * (2 * C * k * D) := by
  let r := fun l : ℕ => (2 : ℝ) ^ l * a
  let A := fun l : ℕ => S.filter (fun i => a ≤ x i ∧ x i < r l)
  have hpos (l : ℕ) : 0 < r l := by dsimp [r]; positivity
  have hsucc (l : ℕ) : r (l + 1) = 2 * r l := by dsimp [r]; rw [pow_succ]; ring
  have hlt (l : ℕ) : r l < r (l + 1) := by rw [hsucc]; linarith [hpos l]
  have hmin (l : ℕ) : a ≤ r l := le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))
  have h0D := ha.le.trans hD
  have hcost (l : ℕ) : (∑ i ∈ (A (l + 1)).filter (fun i => ¬ x i < r l), x i) ≤
      2 * C * k * D := by
    let B := (A (l + 1)).filter (fun i => ¬ x i < r l)
    change (∑ i ∈ B, x i) ≤ _
    by_cases h : r l ≤ D
    · have hcard : (B.card : ℝ) ≤ C * (k * (D / r l)) := by
        refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hcount _ ⟨hmin l, h⟩)
        intro i hi
        obtain ⟨hiA, hr⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiA).1, le_of_not_gt hr⟩
      calc
        _ ≤ ∑ _i ∈ B, r (l + 1) :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.2.le
        _ = (B.card : ℝ) * r (l + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ C * (k * (D / r l)) * r (l + 1) := mul_le_mul_of_nonneg_right hcard (hpos _).le
        _ = _ := by rw [hsucc]; field_simp [(hpos l).ne']
    · have hB : B = ∅ := by
        apply Finset.filter_false_of_mem
        intro i hi hri
        exact h ((le_of_not_gt hri).trans (hx _ (Finset.mem_filter.mp hi).1))
      rw [hB, Finset.sum_empty]
      positivity
  have hpartial (l : ℕ) : (∑ i ∈ A l, x i) ≤ (l : ℝ) * (2 * C * k * D) := by
    induction l with
    | zero =>
      have hA : A 0 = ∅ := by
        apply Finset.filter_false_of_mem
        intro i _
        simp only [r, pow_zero, one_mul]
        exact fun hi => (not_lt_of_ge hi.1) hi.2
      simp [hA]
    | succ l ih =>
      have he : (A (l + 1)).filter (fun i => x i < r l) = A l := by
        apply Finset.ext
        intro i
        simp only [A, Finset.mem_filter]
        exact ⟨fun ⟨⟨hi, hia, _⟩, hir⟩ => ⟨hi, hia, hir⟩,
          fun ⟨hi, hia, hir⟩ => ⟨⟨hi, hia, hir.trans (hlt l)⟩, hir⟩⟩
      have hs := Finset.sum_filter_add_sum_filter_not (A (l + 1)) (fun i => x i < r l) x
      rw [he] at hs
      rw [← hs]
      exact (add_le_add ih (hcost l)).trans_eq (by push_cast; ring)
  have he : S.filter (fun i => a ≤ x i) = A (m + 1) := by
    apply Finset.ext
    intro i
    simp only [A, Finset.mem_filter]
    exact ⟨fun ⟨hi, hia⟩ => ⟨hi, hia, ((hx i hi).trans hm).trans_lt (hlt m)⟩,
      fun ⟨hi, hia, _⟩ => ⟨hi, hia⟩⟩
  rw [he]
  simpa only [Nat.cast_add, Nat.cast_one] using hpartial (m + 1)

end ChaosF.Proofs

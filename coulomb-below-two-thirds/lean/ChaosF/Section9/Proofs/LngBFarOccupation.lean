module

public import ChaosF.Section3.Proofs.RegOccupation

/-! # Part F, Section 9: dyadic summation of the far occupation weight (L10100–10117) -/

@[expose] public section

namespace ChaosF.Proofs

private lemma lngB_occ_weight {a ε r : ℝ} (ha : 0 < a) (he : 0 < ε) (hr : a ≤ r) :
    ((1 + r / ε) ^ 2)⁻¹ ≤ ε ^ 2 / a ^ 2 := by
  have h : a / ε ≤ 1 + r / ε := (div_le_div_of_nonneg_right hr he.le).trans (by linarith)
  calc
    _ ≤ ((a / ε) ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos (div_pos ha he) 2) (pow_le_pow_left₀ (div_pos ha he).le h 2)
    _ = _ := by rw [div_pow, inv_div]

theorem lngB_far_occ {N : ℕ} (S : Finset (Fin N)) (ρ : Fin N → ℝ) {R ε M : ℝ}
    (hr : 0 < R) (he : 0 < ε) (hm : 0 ≤ M) (K : ℕ) (hK : 1 ≤ 2 ^ K * R)
    (hK' : 2 ^ K * R ≤ 2)
    (hball : ∀ y, R ≤ y → ((S.filter fun j => ρ j ≤ y).card : ℝ) ≤ M * y ^ 3) :
    ∑ j ∈ S.filter (fun j => R < ρ j), ((1 + ρ j / ε) ^ 2)⁻¹ ≤ (16 * M + N) * ε ^ 2 := by
  let r := fun k : ℕ => (2 : ℝ) ^ k * R
  let w := fun j : Fin N => ((1 + ρ j / ε) ^ 2)⁻¹
  let A := fun k : ℕ => S.filter (fun j => R < ρ j ∧ ρ j ≤ r k)
  have hpos (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hsucc (k : ℕ) : r (k + 1) = 2 * r k := by dsimp [r]; rw [pow_succ]; ring
  have hmono (k : ℕ) : r k ≤ r (k + 1) := by rw [hsucc]; linarith [hpos k]
  have hmin (k : ℕ) : R ≤ r k := by
    change R ≤ (2 : ℝ) ^ k * R
    exact le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
  have hpartial (k : ℕ) : (∑ j ∈ A k, w j) ≤ 8 * M * ε ^ 2 * (r k - R) := by
    induction k with
    | zero =>
      have hA : A 0 = ∅ := by
        apply Finset.filter_false_of_mem
        intro j _
        simp only [r, pow_zero, one_mul]
        exact fun h => (not_lt_of_ge h.2) h.1
      rw [hA]
      simp [r]
    | succ k ih =>
      let B := (A (k + 1)).filter (fun j => ¬ ρ j ≤ r k)
      have hsplit := Finset.sum_filter_add_sum_filter_not (A (k + 1)) (fun j => ρ j ≤ r k) w
      have hA : (A (k + 1)).filter (fun j => ρ j ≤ r k) = A k := by
        ext j
        simp only [A, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hj, hR, _⟩, hk⟩
          exact ⟨hj, hR, hk⟩
        · rintro ⟨hj, hR, hk⟩
          exact ⟨⟨hj, hR, hk.trans (hmono k)⟩, hk⟩
      have hcount : (B.card : ℝ) ≤ M * r (k + 1) ^ 3 := by
        refine (Nat.cast_le.2 (Finset.card_le_card ?_)).trans (hball _ (hmin _))
        intro j hj
        have hjA := (Finset.mem_filter.1 hj).1
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hjA).1, (Finset.mem_filter.1 hjA).2.2⟩
      have hshell : (∑ j ∈ B, w j) ≤ 8 * M * ε ^ 2 * r k := by
        calc
          _ ≤ ∑ _j ∈ B, ε ^ 2 / r k ^ 2 :=
            Finset.sum_le_sum fun j hj => lngB_occ_weight (hpos k) he
              (le_of_lt (lt_of_not_ge (Finset.mem_filter.1 hj).2))
          _ = (B.card : ℝ) * (ε ^ 2 / r k ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M * r (k + 1) ^ 3) * (ε ^ 2 / r k ^ 2) :=
            mul_le_mul_of_nonneg_right hcount (by positivity)
          _ = _ := by rw [hsucc]; field_simp [(hpos k).ne'] <;> ring
      rw [hA] at hsplit
      change (∑ j ∈ A k, w j) + ∑ j ∈ B, w j = ∑ j ∈ A (k + 1), w j at hsplit
      rw [← hsplit]
      refine (add_le_add ih hshell).trans_eq ?_
      rw [hsucc]
      ring
  let F := S.filter (fun j => R < ρ j)
  let B := F.filter (fun j => ¬ ρ j ≤ r K)
  have htail : (∑ j ∈ B, w j) ≤ (N : ℝ) * ε ^ 2 := by
    have hcount : (B.card : ℝ) ≤ N := by
      exact_mod_cast (by simpa using Finset.card_le_univ B : B.card ≤ N)
    calc
      _ ≤ ∑ _j ∈ B, ε ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjr : r K < ρ j := lt_of_not_ge (Finset.mem_filter.1 hj).2
        simpa only [one_pow, div_one] using lngB_occ_weight zero_lt_one he (hK.trans hjr.le)
      _ = (B.card : ℝ) * ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun j => ρ j ≤ r K) w
  have hA : F.filter (fun j => ρ j ≤ r K) = A K := by
    ext j
    simp only [F, A, Finset.mem_filter, and_assoc]
  rw [hA] at hsplit
  change (∑ j ∈ A K, w j) + ∑ j ∈ B, w j = ∑ j ∈ F, w j at hsplit
  change (∑ j ∈ F, w j) ≤ _
  rw [← hsplit]
  calc
    _ ≤ 8 * M * ε ^ 2 * (r K - R) + (N : ℝ) * ε ^ 2 := add_le_add (hpartial K) htail
    _ ≤ 8 * M * ε ^ 2 * 2 + (N : ℝ) * ε ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (by change r K ≤ 2 at hK'; linarith) (by positivity)) le_rfl
    _ = _ := by ring

#print axioms lngB_far_occ

end ChaosF.Proofs

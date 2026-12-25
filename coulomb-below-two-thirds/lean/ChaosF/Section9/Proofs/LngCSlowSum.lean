module

public import ChaosF.Section9.Proofs.LngCSlowMajor

/-! Summation over the sparse active supports of one pair. -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

lemma lngC_slow_active_sum {ι : Type} {S : Finset ι} {A B C R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (act : ι → Prop) (Q : ι → ℝ) (hQ : ∀ e ∈ S, 0 ≤ Q e)
    (hact : ((S.filter act).card : ℝ) ≤ C)
    (P : Prop) [Decidable P] :
    ∑ e ∈ S, (if act e then A + (if P then B * (R + Q e) else 0) else 0) ≤
      C * A + (if P then B * (C*R + ∑ e ∈ S, Q e) else 0) := by
  rw [← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right hact hA) ?_
  by_cases hp : P
  · simp only [ite_eq_left hp, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ hB
    exact add_le_add (mul_le_mul_of_nonneg_right hact hR)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e he _ => hQ e he))
  · simp [hp]

lemma lngC_slow_sum {ι : Type} {S : Finset ι} {A B C R M : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (act act' : ι → Prop) (Q Q' f g : ι → ℝ) (hQ : ∀ e ∈ S, 0 ≤ Q e)
    (hQ' : ∀ e ∈ S, 0 ≤ Q' e) (hact : ((S.filter act).card : ℝ) ≤ C)
    (hact' : ((S.filter act').card : ℝ) ≤ C) (P P' : Prop) [Decidable P] [Decidable P']
    (hf : ∀ e ∈ S, ¬ act e → f e = 0) (hg : ∀ e ∈ S, ¬ act' e → g e = 0)
    (h1 : ∀ e ∈ S, act e → |f e - g e| ≤ M * (A + if P then B*(R+Q e) else 0))
    (h2 : ∀ e ∈ S, act' e → |g e - f e| ≤ M * (A + if P' then B*(R+Q' e) else 0)) :
    |∑ e ∈ S, (f e - g e)| ≤ M * (2*C*A +
      ((if P then B * (C*R + ∑ e ∈ S, Q e) else 0) +
       (if P' then B * (C*R + ∑ e ∈ S, Q' e) else 0))) := by
  have hs := add_le_add (lngC_slow_active_sum hA hB hC hR act Q hQ hact P)
    (lngC_slow_active_sum hA hB hC hR act' Q' hQ' hact' P')
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left hs hM).trans (le_of_eq (by ring))))
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hq := hQ e he
  have hq' := hQ' e he
  by_cases h : act e
  · rw [ite_eq_left h]
    refine (h1 e he h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hM)
    split_ifs <;> positivity
  rw [ite_eq_right h, zero_add]
  by_cases h' : act' e
  · rw [ite_eq_left h', abs_sub_comm]
    exact h2 e he h'
  rw [ite_eq_right h', hf e he h, hg e he h', sub_self, abs_zero, mul_zero]

end ChaosF.Proofs

module
public import RepulsiveChaos.Likelihood.Identity

@[expose] public section
namespace RepulsiveChaos
open Finset

/-- Sums over a finset as sums over all labels with an indicator. -/
theorem sum_finset_eq_indicator {N : ℕ} (A : Finset (Fin N)) (g : Fin N → ℝ) :
    ∑ j ∈ A, g j = ∑ j, if j ∈ A then g j else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

/-- (CP6) Pair-sum algebra (pure): for a symmetric `P` bounded by `M`, a list `S` and a set `R` of
removed labels, `|pairSum S P Z - pairSum (S \ R) P Z| ≤ ∑_{i ∈ R} ∑_{j ∉ R, j ≠ i} |P (Z i) (Z j)|
+ |R|² M`. -/
theorem pairSum_remove_bound {N : ℕ} (P : Phase → Phase → ℝ) (hsym : ∀ z z', P z z' = P z' z)
    (Z : Config N) (S R : Finset (Fin N)) (M : ℝ) (hM : ∀ z z', |P z z'| ≤ M) :
    |pairSum S P Z - pairSum (S \ R) P Z| ≤
      ∑ i ∈ R, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ R), |P (Z i) (Z j)|) +
        (R.card:ℝ)^2*M := by
  classical
  rcases R.eq_empty_or_nonempty with hR | ⟨i0, hi0⟩
  · subst hR
    simp
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM (Z i0) (Z i0))
  have hpair : ∀ A : Finset (Fin N), pairSum A P Z =
      ∑ i, ∑ j, (if i ∈ A ∧ j ∈ A ∧ i < j then P (Z i) (Z j) else 0) := by
    intro A
    unfold pairSum
    rw [sum_finset_eq_indicator A]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A
    · simp only [hi, true_and, ↓reduceIte]
      rw [sum_finset_eq_indicator]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Finset.mem_filter, and_assoc]
    · simp [hi]
  -- pointwise bound
  have hpt : ∀ i j : Fin N,
      |(if i ∈ S ∧ j ∈ S ∧ i < j then P (Z i) (Z j) else 0) -
        (if i ∈ S \ R ∧ j ∈ S \ R ∧ i < j then P (Z i) (Z j) else 0)| ≤
      (if i ∈ R ∧ j ∉ R ∧ i < j then |P (Z i) (Z j)| else 0) +
      (if i ∉ R ∧ j ∈ R ∧ i < j then |P (Z i) (Z j)| else 0) +
      (if i ∈ R ∧ j ∈ R then M else 0) := by
    intro i j
    have hMij := hM (Z i) (Z j)
    by_cases hij : i < j <;> by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;>
      by_cases hi : i ∈ R <;> by_cases hj : j ∈ R <;>
      simp [Finset.mem_sdiff, hij, hiS, hjS, hi, hj] <;> linarith
  have hD : pairSum S P Z - pairSum (S \ R) P Z =
      ∑ i, ∑ j, ((if i ∈ S ∧ j ∈ S ∧ i < j then P (Z i) (Z j) else 0) -
        (if i ∈ S \ R ∧ j ∈ S \ R ∧ i < j then P (Z i) (Z j) else 0)) := by
    rw [hpair S, hpair (S \ R)]
    simp only [Finset.sum_sub_distrib]
  have hBswap : ∑ i, ∑ j, (if i ∉ R ∧ j ∈ R ∧ i < j then |P (Z i) (Z j)| else 0) =
      ∑ a, ∑ b, (if a ∈ R ∧ b ∉ R ∧ b < a then |P (Z a) (Z b)| else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsym (Z b) (Z a)]
    by_cases h1 : a ∈ R <;> by_cases h2 : b ∈ R <;> by_cases h3 : b < a <;> simp [h1, h2, h3]
  have hAB : ∑ i, ∑ j, (if i ∈ R ∧ j ∉ R ∧ i < j then |P (Z i) (Z j)| else 0) +
      ∑ i, ∑ j, (if i ∉ R ∧ j ∈ R ∧ i < j then |P (Z i) (Z j)| else 0) =
      ∑ i, ∑ j, (if i ∈ R ∧ j ∉ R then |P (Z i) (Z j)| else 0) := by
    rw [hBswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h | rfl | h
    · have h' : ¬ b < a := not_lt.mpr h.le
      simp [h, h']
    · simp
    · have h' : ¬ a < b := not_lt.mpr h.le
      simp [h, h']
  have hQ : ∑ i ∈ R, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ R), |P (Z i) (Z j)|) =
      ∑ i, ∑ j, (if i ∈ R ∧ j ∉ R then |P (Z i) (Z j)| else 0) := by
    rw [sum_finset_eq_indicator R]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ R
    · simp only [hi, true_and, ↓reduceIte]
      rw [sum_finset_eq_indicator]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ R
      · simp [hj]
      · have hne : j ≠ i := fun h => hj (h ▸ hi)
        simp [hne, hj]
    · simp [hi]
  have hC : ∑ i, ∑ j, (if i ∈ R ∧ j ∈ R then M else 0) = (R.card:ℝ)^2 * M := by
    have hin : ∀ i, ∑ j, (if i ∈ R ∧ j ∈ R then M else 0) =
        if i ∈ R then (R.card:ℝ)*M else 0 := by
      intro i
      by_cases hi : i ∈ R
      · simp only [hi, true_and, ↓reduceIte]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      · simp [hi]
    simp only [hin]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hD]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [hAB, hC, hQ]

end RepulsiveChaos

module

public import RieszChaos.ProofsB.SoftReverse.RvsFinQ

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

attribute [local instance] Classical.propDecidable

variable {Ω : Type} [MeasurableSpace Ω]

lemma count_pair {N : ℕ} (S : Finset (Fin N)) (i j : Fin N) (hi : i ∈ S) (hj : j ∈ S) :
    ∑ k ∈ S, ∑ l ∈ S, (if k = i ∧ l = j then (1 : ℝ) else 0) = 1 := by
  simp [ite_and, Finset.sum_ite_eq', hi, hj]

lemma count_pair' {N : ℕ} (S : Finset (Fin N)) (i j : Fin N) (hi : i ∈ S) (hj : j ∈ S) :
    ∑ k ∈ S, ∑ l ∈ S, (if k = j ∧ l = i then (1 : ℝ) else 0) = 1 := by
  simp [ite_and, Finset.sum_ite_eq', hi, hj]

lemma count_total {N : ℕ} (S : Finset (Fin N)) (Q : ℝ) :
    ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, ∑ l ∈ S,
      Q * ((if k = i ∧ l = j then (1 : ℝ) else 0) + (if k = j ∧ l = i then (1 : ℝ) else 0)) =
      2 * (S.card : ℝ) ^ 2 * Q := by
  simp only [mul_add, Finset.sum_add_distrib]
  have hA : ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, ∑ l ∈ S, Q * (if k = i ∧ l = j then (1 : ℝ) else 0) =
      (S.card : ℝ) ^ 2 * Q := by
    calc ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, ∑ l ∈ S, Q * (if k = i ∧ l = j then (1 : ℝ) else 0)
        = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, Q * (if k = i ∧ l = j then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i ∈ S, ∑ j ∈ S, Q := Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
          simp only [← Finset.mul_sum]
          rw [count_pair S i j hi hj, mul_one]
      _ = (S.card : ℝ) ^ 2 * Q := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hB : ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, ∑ l ∈ S, Q * (if k = j ∧ l = i then (1 : ℝ) else 0) =
      (S.card : ℝ) ^ 2 * Q := by
    calc ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, ∑ l ∈ S, Q * (if k = j ∧ l = i then (1 : ℝ) else 0)
        = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, Q * (if k = j ∧ l = i then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i ∈ S, ∑ j ∈ S, Q := Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
          simp only [← Finset.mul_sum]
          rw [count_pair' S i j hi hj, mul_one]
      _ = (S.card : ℝ) ^ 2 * Q := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hA, hB]
  ring

/-- **Pair second moment.** For a bounded, measurable, symmetric, separately centred kernel `K`
and a nonempty `S ⊆ Fin N`, the off-diagonal average over `S` has second moment at most `½ ∫∫K²`
under `μ^{⊗N}`. -/
theorem rvs_pair_l2 {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    (K : Ω → Ω → ℝ) (hKm : Measurable (fun p : Ω × Ω => K p.1 p.2))
    (hKb : ∃ C : ℝ, ∀ z z' : Ω, |K z z'| ≤ C) (hKs : ∀ z w, K z w = K w z)
    (hKc : ∀ z, ∫ w, K z w ∂μ = 0) (S : Finset (Fin N)) (hS : S.Nonempty) :
    ∫ Z : Fin N → Ω, ((1 / 2 : ℝ) * ((S.card : ℝ)⁻¹) *
        ∑ i ∈ S, ∑ j ∈ S, (if i = j then 0 else K (Z i) (Z j))) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ) ≤ (1 / 2 : ℝ) * ∫ x, ∫ y, K x y ^ 2 ∂μ ∂μ := by
  obtain ⟨i0, hi0⟩ := hS
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := Fin.pos i0; omega⟩
  have hQ0 : 0 ≤ ∫ x : Ω, ∫ y : Ω, K x y ^ 2 ∂μ ∂μ :=
    integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  have hcen : ∀ c : Ω, ∫ x : Ω, K x c ∂μ = 0 := by
    intro c
    have : (fun x => K x c) = fun x => K c x := funext fun x => hKs x c
    rw [this]; exact hKc c
  have hint : ∀ i j k l : Fin (m + 1), Integrable (fun Z : Fin (m + 1) → Ω =>
      (if i = j then (0 : ℝ) else K (Z i) (Z j)) * (if k = l then 0 else K (Z k) (Z l)))
      (Measure.pi fun _ : Fin (m + 1) => μ) := by
    intro i j k l
    by_cases h1 : i = j
    · simp only [h1, if_true, zero_mul]; exact integrable_zero _ _ _
    by_cases h2 : k = l
    · simp only [h2, if_true, mul_zero]; exact integrable_zero _ _ _
    simp only [h1, h2, if_false]
    exact pi_int_mul hKm hKb i j k l
  have hval : ∀ i j k l : Fin (m + 1), ∫ Z : Fin (m + 1) → Ω,
      (if i = j then (0 : ℝ) else K (Z i) (Z j)) * (if k = l then 0 else K (Z k) (Z l))
        ∂(Measure.pi fun _ : Fin (m + 1) => μ) ≤
      (∫ x : Ω, ∫ y : Ω, K x y ^ 2 ∂μ ∂μ) *
        ((if k = i ∧ l = j then (1 : ℝ) else 0) + (if k = j ∧ l = i then (1 : ℝ) else 0)) := by
    intro i j k l
    by_cases h1 : i = j
    · simp only [h1, if_true, zero_mul, integral_zero]
      apply mul_nonneg hQ0
      split_ifs <;> norm_num
    by_cases h2 : k = l
    · simp only [h2, if_true, mul_zero, integral_zero]
      apply mul_nonneg hQ0
      split_ifs <;> norm_num
    have hfun : (fun Z : Fin (m + 1) → Ω =>
        (if i = j then (0 : ℝ) else K (Z i) (Z j)) * (if k = l then 0 else K (Z k) (Z l))) =
        fun Z => K (Z i) (Z j) * K (Z k) (Z l) := by
      funext Z
      simp only [h1, h2, if_false]
    rw [hfun, pi_pair_E hKm hKb hKs hcen h1 h2]
    by_cases hA : k = i ∧ l = j
    · have hB : ¬ (k = j ∧ l = i) := fun hB => h1 (hA.1.symm.trans hB.1)
      rw [if_pos (Or.inl hA), if_pos hA, if_neg hB]
      norm_num
    · by_cases hB : k = j ∧ l = i
      · rw [if_pos (Or.inr hB), if_neg hA, if_pos hB]
        norm_num
      · rw [if_neg (fun h => h.elim hA hB), if_neg hA, if_neg hB]
        norm_num
  have hexp : ∀ Z : Fin (m + 1) → Ω,
      (∑ i ∈ S, ∑ j ∈ S, (if i = j then (0 : ℝ) else K (Z i) (Z j))) ^ 2 =
      ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, ∑ l ∈ S,
        (if i = j then (0 : ℝ) else K (Z i) (Z j)) * (if k = l then 0 else K (Z k) (Z l)) := by
    intro Z
    rw [sq]
    simp only [Finset.sum_mul_sum]
  have hI1 : ∀ i : Fin (m + 1), Integrable (fun Z : Fin (m + 1) → Ω =>
      ∑ k ∈ S, ∑ j ∈ S, ∑ l ∈ S, (if i = j then (0 : ℝ) else K (Z i) (Z j)) *
        (if k = l then 0 else K (Z k) (Z l))) (Measure.pi fun _ : Fin (m + 1) => μ) :=
    fun i => integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => hint i j k l
  have hI2 : ∀ i k : Fin (m + 1), Integrable (fun Z : Fin (m + 1) → Ω =>
      ∑ j ∈ S, ∑ l ∈ S, (if i = j then (0 : ℝ) else K (Z i) (Z j)) *
        (if k = l then 0 else K (Z k) (Z l))) (Measure.pi fun _ : Fin (m + 1) => μ) :=
    fun i k => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint i j k l
  have hI3 : ∀ i k j : Fin (m + 1), Integrable (fun Z : Fin (m + 1) → Ω =>
      ∑ l ∈ S, (if i = j then (0 : ℝ) else K (Z i) (Z j)) *
        (if k = l then 0 else K (Z k) (Z l))) (Measure.pi fun _ : Fin (m + 1) => μ) :=
    fun i k j => integrable_finsetSum _ fun l _ => hint i j k l
  have hT : ∫ Z : Fin (m + 1) → Ω, (∑ i ∈ S, ∑ j ∈ S, (if i = j then (0 : ℝ) else K (Z i) (Z j))) ^ 2
      ∂(Measure.pi fun _ : Fin (m + 1) => μ) ≤
      2 * (S.card : ℝ) ^ 2 * ∫ x : Ω, ∫ y : Ω, K x y ^ 2 ∂μ ∂μ := by
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ => hI1 i]
    calc ∑ i ∈ S, ∫ Z : Fin (m + 1) → Ω, ∑ k ∈ S, ∑ j ∈ S, ∑ l ∈ S,
            (if i = j then (0 : ℝ) else K (Z i) (Z j)) * (if k = l then 0 else K (Z k) (Z l))
          ∂(Measure.pi fun _ : Fin (m + 1) => μ)
        = ∑ i ∈ S, ∑ k ∈ S, ∫ Z : Fin (m + 1) → Ω, ∑ j ∈ S, ∑ l ∈ S,
            (if i = j then (0 : ℝ) else K (Z i) (Z j)) * (if k = l then 0 else K (Z k) (Z l))
          ∂(Measure.pi fun _ : Fin (m + 1) => μ) :=
          Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => hI2 i k
      _ = ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, ∫ Z : Fin (m + 1) → Ω, ∑ l ∈ S,
            (if i = j then (0 : ℝ) else K (Z i) (Z j)) * (if k = l then 0 else K (Z k) (Z l))
          ∂(Measure.pi fun _ : Fin (m + 1) => μ) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
            integral_finsetSum _ fun j _ => hI3 i k j
      _ = ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, ∑ l ∈ S,
            ∫ Z : Fin (m + 1) → Ω, (if i = j then (0 : ℝ) else K (Z i) (Z j)) *
              (if k = l then 0 else K (Z k) (Z l)) ∂(Measure.pi fun _ : Fin (m + 1) => μ) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun l _ => hint i j k l
      _ ≤ ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, ∑ l ∈ S,
            (∫ x : Ω, ∫ y : Ω, K x y ^ 2 ∂μ ∂μ) *
              ((if k = i ∧ l = j then (1 : ℝ) else 0) + (if k = j ∧ l = i then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun l _ => hval i j k l
      _ = 2 * (S.card : ℝ) ^ 2 * ∫ x : Ω, ∫ y : Ω, K x y ^ 2 ∂μ ∂μ := count_total S _
  have hn : (S.card : ℝ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.2 ⟨i0, hi0⟩
    exact_mod_cast this.ne'
  have hsq : ∀ Z : Fin (m + 1) → Ω,
      ((1 / 2 : ℝ) * ((S.card : ℝ)⁻¹) * ∑ i ∈ S, ∑ j ∈ S, (if i = j then (0 : ℝ) else K (Z i) (Z j))) ^ 2 =
      (1 / 2 * (S.card : ℝ)⁻¹) ^ 2 * (∑ i ∈ S, ∑ j ∈ S, (if i = j then (0 : ℝ) else K (Z i) (Z j))) ^ 2 :=
    fun Z => by ring
  simp_rw [hsq]
  rw [integral_const_mul]
  calc (1 / 2 * (S.card : ℝ)⁻¹) ^ 2 * ∫ Z : Fin (m + 1) → Ω,
        (∑ i ∈ S, ∑ j ∈ S, (if i = j then (0 : ℝ) else K (Z i) (Z j))) ^ 2
        ∂(Measure.pi fun _ : Fin (m + 1) => μ)
      ≤ (1 / 2 * (S.card : ℝ)⁻¹) ^ 2 * (2 * (S.card : ℝ) ^ 2 * ∫ x : Ω, ∫ y : Ω, K x y ^ 2 ∂μ ∂μ) :=
        mul_le_mul_of_nonneg_left hT (sq_nonneg _)
    _ = (1 / 2 : ℝ) * ∫ x : Ω, ∫ y : Ω, K x y ^ 2 ∂μ ∂μ := by
        field_simp

end RieszChaos.ProofsB

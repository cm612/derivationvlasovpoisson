module

public import RieszChaos.ProofsB.Cut.CutDefs

/-! # Finite products with a remainder supported on two distinct visits -/

@[expose] public section
namespace RieszChaos.ProofsB

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- Each unordered pair of distinct factors occurs twice. -/
noncomputable def cut_twoVisitPairs (A : Finset ι) (S : ι → ℝ) : ℝ :=
  ∑ e ∈ A, ∑ e' ∈ A.erase e, S e * S e'

theorem cut_twoVisit_prod_bounds (A : Finset ι) {c : ι → ℝ}
    (h0 : ∀ e ∈ A, 0 ≤ c e) (h1 : ∀ e ∈ A, c e ≤ 1) :
    0 ≤ 1 - ∏ e ∈ A, (1 - c e) ∧
      1 - ∏ e ∈ A, (1 - c e) ≤ ∑ e ∈ A, c e := by
  have hp : (∏ e ∈ A, (1 - c e)) ≤ 1 := Finset.prod_le_one₀
    (fun e he => sub_nonneg.mpr (h1 e he)) (fun e he => sub_le_self _ (h0 e he))
  refine ⟨sub_nonneg.mpr hp, ?_⟩
  induction A using Finset.induction_on with
  | empty => simp
  | insert e A he ih =>
    have h0' x hx := h0 x (Finset.mem_insert_of_mem hx)
    have h1' x hx := h1 x (Finset.mem_insert_of_mem hx)
    have hc := h0 e (Finset.mem_insert_self e A)
    have hp' : (∏ x ∈ A, (1 - c x)) ≤ 1 := Finset.prod_le_one₀
      (fun x hx => sub_nonneg.mpr (h1' x hx)) (fun x hx => sub_le_self _ (h0' x hx))
    rw [Finset.prod_insert he, Finset.sum_insert he]
    nlinarith [ih h0' h1' hp', mul_le_of_le_one_right hc hp']

private theorem cut_twoVisit_pairs_insert {A : Finset ι} {e : ι} (he : e ∉ A)
    (S : ι → ℝ) :
    cut_twoVisitPairs (insert e A) S = cut_twoVisitPairs A S + 2 * S e * ∑ x ∈ A, S x := by
  unfold cut_twoVisitPairs
  rw [Finset.sum_insert he, Finset.erase_insert he, ← Finset.mul_sum]
  have hsum :
      (∑ x ∈ A, ∑ y ∈ (insert e A).erase x, S x * S y) =
        ∑ x ∈ A, (S x * S e + ∑ y ∈ A.erase x, S x * S y) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : e ≠ x := fun h => he (h.symm ▸ hx)
    rw [Finset.erase_insert_of_ne hne, Finset.sum_insert
      (fun hm => he (Finset.mem_of_mem_erase hm))]
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- The linearization error is bounded by the sum over unordered pairs. -/
theorem cut_twoVisit_product (A : Finset ι) {c : ι → ℝ}
    (h0 : ∀ e ∈ A, 0 ≤ c e) (h1 : ∀ e ∈ A, c e ≤ 1) :
    |(1 - ∏ e ∈ A, (1 - c e)) - ∑ e ∈ A, c e| ≤ cut_twoVisitPairs A c / 2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (cut_twoVisit_prod_bounds A h0 h1).2)]
  induction A using Finset.induction_on with
  | empty => simp [cut_twoVisitPairs]
  | insert e A he ih =>
    have h0' x hx := h0 x (Finset.mem_insert_of_mem hx)
    have h1' x hx := h1 x (Finset.mem_insert_of_mem hx)
    have hc := h0 e (Finset.mem_insert_self e A)
    have hbound := (cut_twoVisit_prod_bounds A h0' h1').2
    rw [Finset.prod_insert he, Finset.sum_insert he, cut_twoVisit_pairs_insert he]
    linarith [ih h0' h1', mul_le_mul_of_nonneg_left hbound hc]

end RieszChaos.ProofsB

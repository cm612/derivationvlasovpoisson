module

public import RieszChaos.ProofsB.Cut.Packing
public import RieszChaos.ProofsB.Cut.BlockMass

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

variable {ι : Type*} {N : ℕ} (p : ι → ℝ) (B : ι → Finset (Fin N))

theorem cut_neighbour_mass [DecidableEq ι] (A U : Finset ι) (a : ι)
    (hU : cut_free B A a ⊆ U) :
    ∑ e ∈ A \ U, |p e| ≤ cut_neighbours p B A a := by
  unfold cut_neighbours
  have h (e : ι) (he : e ∈ A \ U) : ¬ Disjoint (B a) (B e) :=
    fun hd => (mem_sdiff.mp he).2 (hU (mem_filter.mpr ⟨(mem_sdiff.mp he).1,hd⟩))
  refine (sum_le_sum (g := fun e => if Disjoint (B a) (B e) then 0 else |p e|)
    fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset ?_)
  · rw [ite_eq_right (h e he)]
  · intro e _ _
    split <;> positivity

theorem cut_delete_sum (A U : Finset ι) (a : ι)
    (hU : cut_free B A a ⊆ U) (hA : U ⊆ A) :
    |∑ e ∈ U, p e| ≤ |∑ e ∈ A, p e| + cut_neighbours p B A a := by
  classical
  have he : ∑ e ∈ U, p e = (∑ e ∈ A, p e) - ∑ e ∈ A \ U, p e :=
    eq_sub_iff_add_eq.mpr (by rw [add_comm, sum_sdiff hA])
  rw [he]
  exact (abs_sub _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans
    (cut_neighbour_mass p B A U a hU)))

/-- Deleting the neighbours of one block only costs their absolute mass.
The signed packing of the other factors is left intact. -/
theorem cut_pack_delete (hB : ∀ e, (B e).Nonempty) (n : ℕ) (A : Finset ι) (a : ι)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ U, cut_free B A a ⊆ U → U ⊆ A → ∀ e, |cut_pack p B n (cut_free B U e)| ≤ C) :
    |cut_pack p B (n+1) A - cut_pack p B (n+1) (cut_free B A a)| ≤
      ((n:ℝ)+1) * C * cut_neighbours p B A a := by
  classical
  let V := cut_free B A a
  have hV : V ⊆ A := filter_subset _ _
  let P := cut_pack p B (n+1)
  have aux (D : Finset ι) (hD : D ⊆ A \ V) :
      |P (D ∪ V) - P V| ≤ ((n:ℝ)+1) * C * ∑ e ∈ D, |p e| := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert e D he ih =>
      have he' := mem_sdiff.mp (hD (mem_insert_self e D))
      have hD' : D ⊆ A \ V := (subset_insert e D).trans hD
      have hp : e ∉ D ∪ V := by simp [he,he'.2]
      have hu : D ∪ V ⊆ A := union_subset (hD'.trans sdiff_subset) hV
      have hb := h (D ∪ V) subset_union_right hu e
      rw [insert_union, sum_insert he]
      have heq : P (insert e (D ∪ V)) - P V =
          ((n:ℝ)+1) * p e * cut_pack p B n (cut_free B (D ∪ V) e) +
          (P (D ∪ V) - P V) := by
        unfold P
        rw [cut_pack_insert p B hB n _ _ hp]
        ring
      rw [heq, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih hD'))
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
      exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
  have hh := aux (A \ V) (Subset.refl _)
  rw [sdiff_union_of_subset hV] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (cut_neighbour_mass p B A V a (Subset.refl _)) (by positivity))

end RieszChaos.ProofsB

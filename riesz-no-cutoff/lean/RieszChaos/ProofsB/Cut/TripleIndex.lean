module

public import RieszChaos.ProofsB.Cut.TrpSixTime
public import RieszChaos.ProofsB.Cut.LabelCount

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

/-- The three nested summations in the transport error. -/
def cut_index_equiv (N : ℕ) : CutTripleIndex N ≃
    Σ i : Fin N, Σ j : ↥(univ.erase i), ↥(predictionIndexSet i j) where
  toFun a := ⟨a.i, ⟨a.j, mem_erase.mpr ⟨a.hij.symm, mem_univ _⟩⟩, ⟨a.k, a.hk⟩⟩
  invFun x := ⟨x.1, x.2.1, x.2.2, (mem_erase.mp x.2.1.property).1.symm, x.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance cut_index_fintype (N : ℕ) : Fintype (CutTripleIndex N) :=
  Fintype.ofEquiv _ (cut_index_equiv N).symm

theorem cut_triple_index_sum (D : CutTrial) (n N : ℕ) (s : ℝ)
    (β : ℝ → ℝ) (Θ : Phase → Phase → ℝ) (Z : Config N) :
    cut_triple D n N s β Θ Z =
      ((N : ℝ) * signm D.row N)⁻¹ *
        ∑ a : CutTripleIndex N, cut_triple_piece D n N s β Θ a Z := by
  unfold cut_triple
  congr 1
  rw [← Equiv.sum_comp (cut_index_equiv N).symm]
  simp only [Fintype.sum_sigma, cut_triple_piece, cut_triple_value, cut_index_equiv,
    Equiv.coe_fn_symm_mk, mul_assoc]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_coe_sort (univ.erase i)]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_coe_sort (predictionIndexSet i j)]

end RieszChaos.ProofsB

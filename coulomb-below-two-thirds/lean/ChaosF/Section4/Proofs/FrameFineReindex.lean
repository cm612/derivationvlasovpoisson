module
public import ChaosF.Section4.Proofs.FrameFineGroupBudget

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- Reindex a clipped consecutive group by its local index. If the
global stopping time precedes the group then the local range is empty. -/
theorem frame_fine_reindex (n k g : ℕ) (hk : 0<k) (f : ℕ→ℝ) :
    ∑ j∈(range n).filter (fun j=>j/k=g),f j =
      ∑ i∈range (min k (n-g*k)),f (g*k+i) := by
  symm
  apply Finset.sum_bij (fun i _=>g*k+i)
  · intro i hi
    have hi' := mem_range.mp hi
    have hik : i<k := hi'.trans_le (min_le_left _ _)
    have hin : i<n-g*k := hi'.trans_le (min_le_right _ _)
    have hgk : g*k+i<n := by omega
    refine mem_filter.mpr ⟨mem_range.mpr hgk,?_⟩
    rw [Nat.mul_comm g k,Nat.mul_add_div hk]
    have hzero : i/k=0 := Nat.div_eq_of_lt hik
    simp [hzero]
  · intro i hi j hj hij
    omega
  · intro j hj
    obtain ⟨hjn,hjg⟩ := mem_filter.mp hj
    have h₁ : g*k≤j := (Nat.le_div_iff_mul_le hk).mp (by rw [hjg])
    have h₂ : j<(g+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (by rw [hjg]; omega)
    refine ⟨j-g*k,mem_range.mpr (lt_min ?_ ?_),by omega⟩
    · rw [Nat.add_mul,one_mul] at h₂; omega
    · have := mem_range.mp hjn; omega
  · intro i hi
    rfl

end ChaosF.Proofs

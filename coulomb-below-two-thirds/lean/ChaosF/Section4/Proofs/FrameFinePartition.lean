module
public import ChaosF.Section4.Proofs.FrameFineGroupBudget

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- A fine interval belongs to its correct coarse interval, including
the clipped final one. -/
theorem frame_fine_slot (l L te : ℝ) (k : ℕ) (hl : 0<l) (hL : L=(k:ℝ)*l) (hk : 0<k)
    (j : ℕ) (hj : j<⌈te/l⌉₊) : j/k<⌈te/L⌉₊ := by
  have hL' : 0<L := by rw [hL]; positivity
  have hj' : (j:ℝ)<te/l := Nat.lt_ceil.mp hj
  have hmul : ((j/k:ℕ):ℝ)*(k:ℝ)≤j := by exact_mod_cast Nat.div_mul_le_self j k
  have ht : ((j/k:ℕ):ℝ)*L<te := by rw [hL,←mul_assoc]; exact (mul_le_mul_of_nonneg_right hmul hl.le).trans_lt ((lt_div_iff₀ hl).mp hj')
  exact Nat.lt_ceil.mpr ((lt_div_iff₀ hL').mpr ht)

/-- Summing the inner allowances by outer fibres, then by averaging
group, is the same as summing by the direct inner group index. -/
theorem frame_fine_fiber_sum (n m a b g : ℕ) (hmap : ∀ j<n,j/b<m) (f : ℕ→ℝ) :
    ∑ l∈(range m).filter (fun l=>l/a=g),∑ j∈(range n).filter (fun j=>j/b=l),f j =
      ∑ j∈(range n).filter (fun j=>j/(a*b)=g),f j := by
  let S := (range n).filter (fun j=>j/(a*b)=g)
  let T := (range m).filter (fun l=>l/a=g)
  have hmaps (j : ℕ) (hj : j∈S) : j/b∈T := by
    obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr (hmap j (mem_range.mp hj₁)),?_⟩
    rwa [Nat.div_div_eq_div_mul,mul_comm b a]
  rw [←Finset.sum_fiberwise_of_maps_to (s:=S) (t:=T) (g:=fun j=>j/b) hmaps f]
  apply sum_congr rfl
  intro l hl
  have hl' := (mem_filter.mp hl).2
  have he : S.filter (fun j=>j/b=l)=(range n).filter (fun j=>j/b=l) := by
    ext j
    simp only [S,mem_filter]
    constructor
    · rintro ⟨⟨hj,_⟩,hjl⟩; exact ⟨hj,hjl⟩
    · rintro ⟨hj,hjl⟩
      refine ⟨⟨hj,?_⟩,hjl⟩
      rw [mul_comm a b,←Nat.div_div_eq_div_mul,hjl,hl']
  rw [he]

end ChaosF.Proofs

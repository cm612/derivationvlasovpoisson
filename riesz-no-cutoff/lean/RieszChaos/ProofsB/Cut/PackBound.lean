module

public import RieszChaos.ProofsB.Cut.PackRecurrence

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

variable {ι : Type*} {N : ℕ}

/-- Uniform signed packing estimate, with no dependence on the number of
labels or the number of blocks. -/
theorem cut_pack_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type*) (N : ℕ) (p : ι → ℝ) (B : ι → Finset (Fin N)),
      (∀ e, (B e).Nonempty) → (∀ e, (B e).card ≤ 3) → ∀ A,
        |cut_pack p B n A| ≤ C * cut_size p B A ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨1,one_pos.le,?_⟩
    intros
    simp [cut_pack]
  | one =>
    refine ⟨1,one_pos.le,?_⟩
    intros
    simp [cut_pack,cut_size,Real.sqrt_nonneg]
  | more n ih ih' =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,hD,h'⟩ := ih'
    refine ⟨((n:ℝ)+1)*C*16^n + D, by positivity, ?_⟩
    intro ι N p B hB hc A
    have hx := cut_size_nonneg p B A
    have hs : |∑ e ∈ A, p e| ≤ cut_size p B A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hr := cut_pack_recur p B hB hc n hC (h ι N p B hB hc) A
    let t := (∑ e ∈ A, p e) * cut_pack p B (n+1) A
    have ht : |t| ≤ cut_size p B A * (D * cut_size p B A ^ (n+1)) := by
      unfold t
      rw [abs_mul]
      exact mul_le_mul hs (h' ι N p B hB hc A) (abs_nonneg _) hx
    have hJ := cut_J_le_sq p B A
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hJ (show 0 ≤ ((n:ℝ)+1)*C*16^n by positivity))
      (pow_nonneg hx n)
    have hh := (abs_add_le (cut_pack p B (n+2) A - t) t).trans
      (add_le_add (hr.trans h₁) ht)
    rw [sub_add_cancel] at hh
    exact hh.trans_eq (by ring)

end RieszChaos.ProofsB

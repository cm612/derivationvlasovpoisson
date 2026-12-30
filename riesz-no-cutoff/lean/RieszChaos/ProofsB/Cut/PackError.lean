module

public import RieszChaos.ProofsB.Cut.PackBound

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

/-- Intersection error for every order at least two. The constant depends
only on the order and the maximal block size three. -/
theorem cut_pack_error (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type*) (N : ℕ) (p : ι → ℝ) (B : ι → Finset (Fin N)),
      (∀ e, (B e).Nonempty) → (∀ e, (B e).card ≤ 3) → ∀ A,
        |cut_pack p B (n+2) A - (∑ e ∈ A, p e)^(n+2)| ≤
          C * cut_J p B A * cut_size p B A ^ n := by
  induction n with
  | zero =>
    refine ⟨1,zero_le_one,?_⟩
    intro ι N p B hB hc A
    have h := cut_pack_recur p B hB hc 0 (C := 1) zero_le_one
      (fun U => by simp [cut_pack]) A
    have he : cut_pack p B 1 A = ∑ e ∈ A, p e := by simp [cut_pack]
    simpa only [he, Nat.cast_zero, zero_add, one_mul, mul_one, pow_zero, sq] using h
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,hD,h'⟩ := cut_pack_bound (n+1)
    refine ⟨(((n+1:ℕ):ℝ)+1) * D * 16^(n+1) + C, by positivity, ?_⟩
    intro ι N p B hB hc A
    let S := ∑ e ∈ A, p e
    have hs : |S| ≤ cut_size p B A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hr := cut_pack_recur p B hB hc (n+1) hD (h' ι N p B hB hc) A
    have hi := h ι N p B hB hc A
    have hd : |S * cut_pack p B (n+2) A - S^(n+2+1)| ≤
        cut_size p B A * (C * cut_J p B A * cut_size p B A ^ n) := by
      rw [pow_succ' S, ← mul_sub, abs_mul]
      exact mul_le_mul hs hi (abs_nonneg _) (cut_size_nonneg p B A)
    exact ((abs_sub_le _ (S * cut_pack p B (n+2) A) _).trans
      (add_le_add hr hd)).trans_eq (by ring)

end RieszChaos.ProofsB

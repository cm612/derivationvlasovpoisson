module

public import RieszChaos.ProofsB.Cut.PackTuple
public import RieszChaos.ProofsB.Cut.PackError
public import RieszChaos.ProofsB.Cut.MomentYoung

@[expose] public section
namespace RieszChaos.ProofsB
open Finset
open scoped Classical

/-- E7a, after Young's inequality. The signed term is the ordered sum on
pairwise disjoint blocks, with exactly the normalization of the input. -/
theorem cut_pow64_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type*) [Fintype ι] (N : ℕ)
      (p : ι → ℝ) (B : ι → Finset (Fin N)),
      (∀ a, (B a).card = 2 ∨ (B a).card = 3) →
      |∑ e, p e|^64 ≤
        2 * (∑ f : Fin 64 → ι with Pairwise (fun i j => Disjoint (B (f i)) (B (f j))),
          ∏ i, p (f i)) + K * cut_J p B univ ^ 32 := by
  obtain ⟨C,hC,he⟩ := cut_pack_error 62
  obtain ⟨K,hK,hk⟩ := cut_young64 hC
  refine ⟨K,hK,?_⟩
  intro ι _ N p B hc
  have hb (a : ι) : (B a).Nonempty := card_pos.mp (by rcases hc a with h|h <;> omega)
  have h3 (a : ι) : (B a).card ≤ 3 := by rcases hc a with h|h <;> omega
  let S := ∑ e, p e
  let J := cut_J p B univ
  have hj : 0 ≤ J := sum_nonneg fun _ _ => sq_nonneg _
  have h := he ι N p B hb h3 univ
  change |cut_pack p B 64 univ - S^64| ≤ C * J * (|S| + Real.sqrt J)^62 at h
  have hs : |S|^64 = S^64 := Even.pow_abs (by decide : Even 64) S
  have h₁ := (neg_le_abs _).trans h
  have h₂ := hk |S| (Real.sqrt J) (abs_nonneg _) (Real.sqrt_nonneg _)
  have hpow : (Real.sqrt J)^64 = J^32 := by
    rw [show 64 = 2*32 by decide, pow_mul, Real.sq_sqrt hj]
  rw [Real.sq_sqrt hj, hpow, hs] at h₂
  have h₃ : |S|^64 ≤ 2 * cut_pack p B 64 univ + K * J^32 := by
    rw [hs]
    linarith only [h₁,h₂]
  rw [cut_pack_tuple] at h₃
  rw [sum_filter]
  simpa only [cut_allowed, mem_univ, forall_const, true_and, S, J] using h₃

end RieszChaos.ProofsB

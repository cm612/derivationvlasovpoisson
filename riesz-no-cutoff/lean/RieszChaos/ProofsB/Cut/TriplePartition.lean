module

public import RieszChaos.ProofsB.Cut.TripleRange

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

/-- Group pairs of triples by their label multiplicity, retaining signs. -/
theorem cut_triple_partition {N : ℕ} (X : CutTripleIndex N × CutTripleIndex N → ℝ)
    (B : ℕ → ℝ) (hb : ∀ k ∈ Icc 3 6, 0 ≤ B k)
    (h : ∀ p, X p ≤ B (cut_six_count p)) :
    ∑ p, X p ≤ (6:ℝ)^6 * ∑ k ∈ Icc 3 6, (N:ℝ)^k * B k := by
  classical
  rw [← sum_fiberwise_of_maps_to (fun p _ => cut_triple_label_range p) X, mul_sum]
  refine sum_le_sum fun k hk => ?_
  let S := univ.filter (fun p : CutTripleIndex N × CutTripleIndex N => cut_six_count p = k)
  have he : ∀ p ∈ S, cut_six_count p = k := fun _ hp => (mem_filter.mp hp).2
  have hcount : (S.card : ℝ) ≤ (N:ℝ)^k * (6:ℝ)^6 := by
    have ht : S.card ≤ N^k * 6^6 :=
      (cut_triple_count S he).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_Icc.mp hk).2 _))
    exact_mod_cast ht
  calc
    ∑ p ∈ S, X p ≤ ∑ _ ∈ S, B k := sum_le_sum fun p hp => (h p).trans_eq (congrArg B (he p hp))
    _ = S.card * B k := by simp
    _ ≤ (N:ℝ)^k * (6:ℝ)^6 * B k := mul_le_mul_of_nonneg_right hcount (hb k hk)
    _ = _ := by ring

end RieszChaos.ProofsB

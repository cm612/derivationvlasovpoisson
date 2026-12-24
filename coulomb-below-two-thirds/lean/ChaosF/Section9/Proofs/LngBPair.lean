module

public import ChaosF.Section9.Proofs.LngBExterior

/-! # An individual impulse is bounded by the unordered-pair total -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma lngB_pair_impulse (hN : 2 ≤ N) (D : Block N) (hD : Physical D T pad f)
    (A : Finset (Fin N)) {t : ℝ} (ht : t ∈ Icc 0 D.tf)
    {i j : Fin N} (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    (∫ u in (0:ℝ)..t, D.F u i j) ≤
      ∫ u in (0:ℝ)..t, ∑ l ∈ A, ∑ k ∈ A.filter (fun k => l < k), D.F u l k := by
  have hc (l k : Fin N) : ContinuousOn (fun u => D.F u l k) (Icc 0 t) :=
    (lngA_phys_F D hD hN l k).mono (Icc_subset_Icc_right ht.2)
  have hc' : ContinuousOn (fun u => ∑ l ∈ A, ∑ k ∈ A.filter (fun k => l < k),
      D.F u l k) (Icc 0 t) :=
    continuousOn_finsetSum _ fun l _ => continuousOn_finsetSum _ fun k _ => hc l k
  refine intervalIntegral.integral_mono_on ht.1 ((hc i j).intervalIntegrable_of_Icc ht.1)
    (hc'.intervalIntegrable_of_Icc ht.1) ?_
  intro u _
  have hp (l k : Fin N) : 0 ≤ D.F u l k := by unfold Block.F Sparse.pairF charge; positivity
  have hle (l k : Fin N) (hl : l ∈ A) (hk : k ∈ A) (hlt : l < k) :
      D.F u l k ≤ ∑ a ∈ A, ∑ b ∈ A.filter (fun b => a < b), D.F u a b :=
    (Finset.single_le_sum (f := fun b => D.F u l b) (fun b _ => hp l b)
      (Finset.mem_filter.mpr ⟨hk, hlt⟩ : k ∈ A.filter (fun b => l < b))).trans
      (Finset.single_le_sum (f := fun a => ∑ b ∈ A.filter (fun b => a < b), D.F u a b)
        (fun a _ => Finset.sum_nonneg fun b _ => hp a b) hl)
  rcases lt_or_gt_of_ne hne with h|h
  · exact hle i j hi hj h
  · have heq : D.F u i j = D.F u j i := by
      unfold Block.F Sparse.pairF
      rw [← neg_sub (D.γ u j).1 (D.γ u i).1, xt_coreForce_neg, norm_neg]
    exact heq.le.trans (hle j i hj hi h)

end ChaosF.Proofs

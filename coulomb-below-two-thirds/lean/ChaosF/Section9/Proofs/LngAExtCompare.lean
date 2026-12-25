module

public import ChaosF.Section9.Proofs.LngAExtTail
public import ChaosF.Section9.Proofs.LngBExtEnvelope

/-! # Comparing the long exterior sum with the active old block -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eb)
open S9 Set MeasureTheory Classical

lemma lngA_ext_compare {N : ℕ} (hN : 2 ≤ N) (D : Block N) (H : Entries N)
    (hH : IsHistory D H) (ho : Closed D D.O) {n : ℕ} {t u : ℝ}
    (ht : Current D H n t) (hu₀ : 0 ≤ u) (hu : u < t) (U : Finset (Fin N))
    (E : Env) (Z : ℝ → Config N) (te : ℝ) (g : ℕ)
    (he : D = longBlock E Z te g D.k D.O) :
    (∑ i ∈ cur D H u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ cur D H u), D.F u i j) ≤
      (∑ i ∈ U \ cur D H u, ∑ j ∈ Finset.univ.filter
        (fun j => j ∉ grp D i ∧ D.r u i j ≤ sc xb N), D.F u i j) +
      lngB_ext_env E Z (before D H n) U (D.t₀ + u) +
      ∑ i ∈ before D H n, lngA_ext_tail D i u := by
  have hnear := lngA_ext_point hN D H hH ho ht hu₀ hu U
  rw [add_assoc] at hnear
  have hF (i j) : 0 ≤ D.F u i j := by unfold Block.F Sparse.pairF charge; positivity
  have htail (i) : 0 ≤ lngA_ext_tail D i u := by
    exact add_nonneg (Finset.sum_nonneg fun j _ => hF i j) (Finset.sum_nonneg fun j _ => hF j i)
  have hrow (i) :
      (∑ j ∈ Finset.univ.filter (fun j => j ∉ cur D H u), D.F u i j) ≤
      (∑ j ∈ Finset.univ.filter (fun j => j ∉ cur D H u ∧ D.r u i j ≤ sc xb N), D.F u i j) +
        lngA_ext_tail D i u := by
    refine le_trans ?_ (add_le_add le_rfl (lngA_ext_tail_point D i u))
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hF i j
    split_ifs <;> try linarith
    rename_i h₁ h₂ h₃
    exact (h₂ ⟨h₁, le_of_not_gt h₃⟩).elim
  have hx := Finset.sum_le_sum (s := cur D H u) (fun i _ => hrow i)
  rw [Finset.sum_add_distrib] at hx
  refine hx.trans (add_le_add ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (lngB_cur_subset D H hH ht hu) (fun i _ _ => htail i)))
  rw [he] at hnear ⊢
  exact hnear

end ChaosF.Proofs

module

public import ChaosF.Section9.Proofs.LngAExtSplit
public import ChaosF.Section9.Proofs.LngALocal
public import ChaosF.Section9.Proofs.LngBMembers
public import ChaosF.Setting.Sanity

/-! # The exterior sum at a time before a long-history prefix -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eb)
open S9 Set Classical

private lemma lngA_ext_cur_closed {N : ℕ} (D : Block N) (H : Entries N)
    (ho : Closed D D.O) (u : ℝ) : Closed D (cur D H u) := by
  intro i hi j hj
  simp only [cur, Finset.mem_union, Finset.mem_biUnion] at hi ⊢
  rcases hi with hi | ⟨q, hq, hi⟩
  · exact Or.inl (ho i hi hj)
  · exact Or.inr ⟨q, hq, lngA_mem_grp_trans D hi hj⟩

theorem lngA_ext_point {N : ℕ} (hN : 2 ≤ N) (D : Block N) (H : Entries N)
    (hH : IsHistory D H) (ho : Closed D D.O) {n : ℕ} {t u : ℝ}
    (ht : Current D H n t) (hu₀ : 0 ≤ u) (hu : u < t) (U : Finset (Fin N)) :
    (∑ i ∈ cur D H u, ∑ j ∈ Finset.univ.filter
        (fun j => j ∉ cur D H u ∧ D.r u i j ≤ sc xb N), D.F u i j) ≤
      (∑ i ∈ U \ cur D H u, ∑ j ∈ Finset.univ.filter
        (fun j => j ∉ grp D i ∧ D.r u i j ≤ sc xb N), D.F u i j) +
      (∑ i ∈ U, ∑ j ∈ Finset.univ.filter (fun j => j ∉ U), D.F u i j) +
      (∑ i ∈ before D H n \ U, ∑ j ∈ Finset.univ.filter
        (fun j => j ∉ U ∧ D.r u i j ≤ sc eb N ∧ sc xr N ≤ D.w u i j), D.F u i j) := by
  have hun : u ∈ Icc 0 D.tf := ⟨hu₀, hu.le.trans ht.2.2.1⟩
  have hbase : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have he : sc xb N ≤ sc eb N :=
    Real.rpow_le_rpow_of_exponent_le hbase (by norm_num [xb, eb, eta])
  have hxr : sc xb N ≤ sc (xT + xr) N :=
    Real.rpow_le_rpow_of_exponent_le hbase (by norm_num [xb, xT, xr, eta])
  have hclosed := lngA_ext_cur_closed D H ho u
  have hsymm (i j : Fin N) : D.F u i j = D.F u j i := by
    unfold Block.F Sparse.pairF
    rw [← neg_sub (D.γ u j).1 (D.γ u i).1, coreForce_neg, norm_neg]
  refine lngA_ext_split (cur D H u) (before D H n) U (lngB_cur_subset D H hH ht hu)
    (D.F u) (rg_F_nonneg D u) hsymm (fun i j => D.r u i j ≤ sc xb N)
    (fun i j => j ∉ grp D i ∧ D.r u i j ≤ sc xb N)
    (fun i j => D.r u i j ≤ sc eb N ∧ sc xr N ≤ D.w u i j) ?_ ?_
  · intro i hi j hj hr
    refine ⟨fun hg => hj (hclosed i hi (lngA_mem_grp_symm D hg)), ?_⟩
    simpa only [Block.r, norm_sub_rev (D.γ u j).1 (D.γ u i).1] using hr
  · intro i hi j hj hr
    refine ⟨hr.trans he, le_of_not_ge ?_⟩
    intro hw
    exact (hH.complete u hun j hj).2.1 ⟨i, hi, hr.trans hxr, hw⟩

end ChaosF.Proofs

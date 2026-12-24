module

public import ChaosF.Section3.Proofs.RegBasicSum
public import ChaosF.Setting.Sanity

/-! # Part F, Section 9: pointwise splitting of mixed pairs (L11220–11234) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 Set Classical

private noncomputable def omi_mixed_value (p : Prop) (v : ℝ) : ℝ :=
  @ite ℝ p (Classical.propDecidable p) v 0

private lemma omi_mixed_expand {N : ℕ} (S : Finset (Fin N))
    (P : Fin N → Fin N → Prop) [∀ i j, Decidable (P i j)] (F : Fin N → Fin N → ℝ) :
    (∑ i ∈ S, ∑ j ∈ Finset.univ.filter (P i), F i j) =
      ∑ i : Fin N, ∑ j : Fin N, omi_mixed_value (i ∈ S ∧ P i j) (F i j) := by
  conv_lhs => rw [← Finset.filter_univ_mem S]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P i j <;> simp [omi_mixed_value, hi, hj]
  · simp [omi_mixed_value, hi]

private lemma omi_mixed_bj {N : ℕ} (hN : 2 ≤ N) (D : Block N) (j : Fin N) :
    sc eb N ≤ D.bj j := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  unfold Block.bj sc
  apply Real.rpow_le_rpow_of_exponent_le hn
  cases D.kind j <;> norm_num [ebCls, eB, aStar, eb, ebs, eP, eta]

private lemma omi_mixed_F_symm {N : ℕ} (D : Block N) (u : ℝ) (i j : Fin N) :
    D.F u i j = D.F u j i := by
  unfold Block.F Sparse.pairF
  rw [show (D.γ u i).1 - (D.γ u j).1 = -((D.γ u j).1 - (D.γ u i).1) by abel,
    coreForce_neg, norm_neg]

/-- A mixed pair is charged to the current entered set, a displaced regular source,
or the pre-entry regular partners of its selected endpoint. -/
theorem omi_mixed_point {N : ℕ} (hN : 2 ≤ N) (D : Block N) (H : Entries N)
    (_hh : H.IsHistory D) (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) (u : ℝ) (hu : u ∈ Icc 0 D.tf) :
    let U := H.before D H.len
    (∑ i ∈ U, ∑ j ∈ Finset.univ.filter (fun j => j ∉ U ∧ D.r u i j ≤ min (scd N) (sc eb N)), D.F u i j) ≤
      (∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j), D.F u i j) +
      (∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j) +
      ∑ i ∈ U, (if u ≤ H.entry D i then ∑ j ∈ H.partners D u i, D.F u i j else 0) := by
  classical
  let U := H.before D H.len
  let B := H.cur D u
  let d := min (scd N) (sc eb N)
  let F := D.F u
  let P := fun i j => i ∈ U ∧ j ∉ U ∧ D.r u i j ≤ d
  let P₁ := fun i j => i ∈ B ∧ j ∉ B ∧ D.r u i j ≤ D.bj j
  let P₂ := fun i j => H.Displaced D u j ∧ i ∉ B ∧ i ∉ D.grp j ∧ D.r u j i ≤ sc eb N
  let P₃ := fun i j => i ∈ U ∧ u ≤ H.entry D i ∧ j ∈ H.partners D u i
  let W := fun (p : Fin N → Fin N → Prop) => ∑ i : Fin N, ∑ j : Fin N, omi_mixed_value (p i j) (F i j)
  have hB : B ⊆ U := by
    intro i hi
    simp only [B, U, Entries.cur, Entries.before, min_self, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_range] at hi ⊢
    rcases hi with hi | ⟨k, hk, hi⟩
    · exact Or.inl hi
    · exact Or.inr ⟨k, hk.1, hi⟩
  have hP {i j : Fin N} (hp : P i j) : P₁ i j ∨ P₂ i j ∨ P₃ i j := by
    obtain ⟨hiU, hjU, hr⟩ := hp
    have hjB : j ∉ B := fun hj => hjU (hB hj)
    have hrb := hr.trans (min_le_right (scd N) (sc eb N))
    by_cases hiB : i ∈ B
    · exact Or.inl ⟨hiB, hjB, hrb.trans (omi_mixed_bj hN D j)⟩
    · have hij : i ∉ D.grp j := fun hij => grp_before_disj D H hO hjU hij hiU
      by_cases hjd : H.Displaced D u j
      · have hrs : D.r u j i = D.r u i j := by unfold Block.r; exact norm_sub_rev _ _
        exact Or.inr (Or.inl ⟨hjd, hiB, hij, hrs.trans_le hrb⟩)
      · have hjg : j ∉ D.grp i := fun hjg => hij (mem_grp_symm D hjg)
        have hie : u ≤ H.entry D i := ((rg_notmem_cur_iff D H i hu.2).1 hiB).2.le
        exact Or.inr (Or.inr ⟨hiU, hie, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjB, hjg, hjd, hrb⟩⟩)
  have hcharge : W P ≤ W P₁ + W P₂ + W P₃ := by
    unfold W
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hnon (p : Prop) : 0 ≤ omi_mixed_value p (F i j) := by
      by_cases hp : p
      · simpa [omi_mixed_value, hp] using rg_F_nonneg D u i j
      · simp [omi_mixed_value, hp]
    by_cases hp : P i j
    · simp only [omi_mixed_value, ite_eq_left hp]
      have hn₁ := hnon (P₁ i j)
      have hn₂ := hnon (P₂ i j)
      have hn₃ := hnon (P₃ i j)
      unfold omi_mixed_value at hn₁ hn₂ hn₃
      rcases hP hp with h₁ | h₂ | h₃
      · rw [ite_eq_left h₁]
        linarith
      · rw [ite_eq_left h₂]
        linarith
      · rw [ite_eq_left h₃]
        linarith
    · rw [omi_mixed_value, ite_eq_right hp]
      exact add_nonneg (add_nonneg (hnon _) (hnon _)) (hnon _)
  have eq₀ : (∑ i ∈ U, ∑ j ∈ Finset.univ.filter (fun j => j ∉ U ∧ D.r u i j ≤ d), F i j) = W P :=
    omi_mixed_expand U (fun i j => j ∉ U ∧ D.r u i j ≤ d) F
  have eq₁ : (∑ i ∈ B, ∑ j ∈ Finset.univ.filter (fun j => j ∉ B ∧ D.r u i j ≤ D.bj j), F i j) = W P₁ :=
    omi_mixed_expand B (fun i j => j ∉ B ∧ D.r u i j ≤ D.bj j) F
  have eq₂ : (∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i),
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ B ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), F i j) = W P₂ := by
    rw [omi_mixed_expand]
    unfold W P₂
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [F, omi_mixed_F_symm D u j i]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have eq₃ : (∑ i ∈ U, (if u ≤ H.entry D i then ∑ j ∈ H.partners D u i, F i j else 0)) = W P₃ := by
    calc
      _ = ∑ i ∈ U, ∑ j ∈ Finset.univ.filter (fun j => u ≤ H.entry D i ∧ j ∈ H.partners D u i), F i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : u ≤ H.entry D i <;> simp [hi, Finset.filter_univ_mem]
      _ = W P₃ := omi_mixed_expand U (fun i j => u ≤ H.entry D i ∧ j ∈ H.partners D u i) F
  exact eq₀.le.trans (hcharge.trans (by rw [← eq₁, ← eq₂, ← eq₃]))

#print axioms omi_mixed_point

end ChaosF.Proofs

module

public import ChaosF.Section3.Proofs.RegHyp

/-! # Finite-sum decomposition over the groups of exceptional labels -/

@[expose] public section

namespace ChaosF.Proofs

open S3 Set Classical

private lemma omi_regular_groups_flat {N : ℕ} (D : Block N) (X : Finset (Fin N))
    (f : Finset (Fin N) → Fin N → ℝ) :
    ∑ B ∈ X.image D.grp, ∑ i ∈ B, f B i = ∑ i ∈ X.biUnion D.grp, f (D.grp i) i := by
  let F := X.image D.grp
  have hdis : (↑F : Set (Finset (Fin N))).PairwiseDisjoint id := by
    intro B hB C hC hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.disjoint_left.mpr fun i hi1 hi2 => hne ((rh_grp_eq D hi1).symm.trans (rh_grp_eq D hi2))
  have hY : F.biUnion id = X.biUnion D.grp := by
    ext i
    constructor
    · intro hi
      obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
      exact Finset.mem_biUnion.mpr ⟨j, hj, hiB⟩
    · intro hi
      obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
      exact Finset.mem_biUnion.mpr ⟨D.grp j, Finset.mem_image_of_mem _ hj, hij⟩
  change (∑ B ∈ F, ∑ i ∈ B, f B i) = _
  calc
    _ = ∑ B ∈ F, ∑ i ∈ B, f (D.grp i) i := by
      refine Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
      rw [rh_grp_eq D hi]
    _ = ∑ i ∈ F.biUnion id, f (D.grp i) i := (Finset.sum_biUnion hdis).symm
    _ = _ := by rw [hY]

theorem omi_regular_groups {N : ℕ} (D : S3.Block N) (J X : Finset (Fin N))
    (hJ : ∀ i, i ∉ J → D.grp i ⊆ Jᶜ) (hX : X ⊆ Jᶜ) (m : ℕ)
    (hm : ∀ i ∈ X, (D.grp i).card ≤ m) (f w : Fin N → Fin N → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (hs : ∀ i j, f i j = f j i) (hw : ∀ i j, 0 ≤ w i j)
    (p : Fin N → Fin N → Prop) [DecidableRel p] (ps : ∀ i j, p i j → p j i) :
    let F := X.image D.grp
    let Y := X.biUnion D.grp
    Y ⊆ Jᶜ ∧ (∑ B ∈ F, B.card) ≤ X.card*m ∧ Y.card ≤ X.card*m ∧
      (∑ B ∈ F, ∑ i ∈ B, ∑ j ∈ Finset.univ.filter (fun j => j ∉ B), f i j) ≤
        (∑ i ∈ Y, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ ¬p i j), f i j) +
        (∑ i ∈ J, ∑ j ∈ Finset.univ.filter (fun j => j ∉ J ∧ p i j), f i j) +
        (∑ i ∈ Y, ∑ j ∈ Finset.univ.filter (fun j => j ∉ J ∧ j ∉ D.grp i ∧ p i j), f i j) ∧
      (∑ i ∈ X, ∑ j ∈ X.filter (fun j => i < j ∧ p i j), w i j) ≤
        (∑ B ∈ F, ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), w i j) +
        (∑ i ∈ Y, ∑ j ∈ Finset.univ.filter (fun j => j ∉ J ∧ j ∉ D.grp i ∧ p i j), w i j) := by
  dsimp only
  let F := X.image D.grp
  let Y := X.biUnion D.grp
  have hXY : X ⊆ Y := fun i hi => Finset.mem_biUnion.mpr ⟨i, hi, grp_self D i⟩
  have hY : Y ⊆ Jᶜ := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
    exact hJ j (Finset.mem_compl.mp (hX hj)) hij
  have hsum : (∑ B ∈ F, B.card) ≤ X.card*m := by
    calc
      _ ≤ ∑ i ∈ X, (D.grp i).card := Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
      _ ≤ ∑ _i ∈ X, m := Finset.sum_le_sum hm
      _ = _ := by simp
  have hYcard : Y.card ≤ X.card*m := by
    calc
      _ ≤ ∑ i ∈ X, (D.grp i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ X, m := Finset.sum_le_sum hm
      _ = _ := by simp
  refine ⟨hY, hsum, hYcard, ?_, ?_⟩
  · rw [omi_regular_groups_flat]
    have hrow (i : Fin N) :
        (∑ j ∈ Finset.univ.filter (fun j => j ∉ D.grp i), f i j) ≤
        (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ ¬p i j), f i j) +
        (∑ j ∈ J.filter (p i), f i j) +
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ J ∧ j ∉ D.grp i ∧ p i j), f i j := by
      let B := Finset.univ.filter (fun j => j ∉ D.grp i)
      change (∑ j ∈ B, f i j) ≤ _
      rw [← Finset.sum_filter_add_sum_filter_not B (p i),
        ← Finset.sum_filter_add_sum_filter_not (B.filter (p i)) (· ∈ J)]
      rw [add_comm _ (∑ j ∈ B.filter (fun j => ¬p i j), f i j), ← add_assoc]
      apply add_le_add _ _
      · apply add_le_add
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hf i j)
          intro j hj
          obtain ⟨hjB, hjp⟩ := Finset.mem_filter.mp hj
          have hjne : j ≠ i := fun h => (Finset.mem_filter.mp hjB).2 (h ▸ grp_self D i)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne, hjp⟩
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hf i j)
          intro j hj
          obtain ⟨hjB, hjJ⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨hjJ, (Finset.mem_filter.mp hjB).2⟩
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hf i j)
        intro j hj
        obtain ⟨hjB, hjJ⟩ := Finset.mem_filter.mp hj
        obtain ⟨hjG, hjp⟩ := Finset.mem_filter.mp hjB
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjJ, (Finset.mem_filter.mp hjG).2, hjp⟩
    have hswap : (∑ i ∈ Y, ∑ j ∈ J.filter (p i), f i j) ≤
        ∑ j ∈ J, ∑ i ∈ Finset.univ.filter (fun i => i ∉ J ∧ p j i), f j i := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      simp_rw [hs _ j]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_compl.mp (hY (Finset.mem_filter.mp hi).1), ps i j (Finset.mem_filter.mp hi).2⟩)
        (fun i _ _ => hf j i)
    refine (Finset.sum_le_sum fun i (_ : i ∈ Y) => hrow i).trans ?_
    simp only [Finset.sum_add_distrib]
    exact add_le_add (add_le_add le_rfl hswap) le_rfl
  · rw [omi_regular_groups_flat]
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hXY (fun i _ _ =>
      Finset.sum_nonneg fun j _ => hw i j)).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not
      (X.filter (fun j => i < j ∧ p i j)) (fun j => j ∈ D.grp i)]
    apply add_le_add
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hw i j)
      intro j hj
      obtain ⟨hjX, hjG⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjG, (Finset.mem_filter.mp hjX).2.1⟩
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hw i j)
      intro j hj
      obtain ⟨hjX, hjG⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjX', _, hjp⟩ := Finset.mem_filter.mp hjX
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp (hX hjX'), hjG, hjp⟩

end ChaosF.Proofs

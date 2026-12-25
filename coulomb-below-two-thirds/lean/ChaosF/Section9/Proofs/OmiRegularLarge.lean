module

public import ChaosF.Section9.Proofs.OmiRegularSplit

/-! # Isolating the contribution of large regular components -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set Classical

lemma omi_regular_large_subset {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (S : Finset (Fin N)) {Λ : ℝ} {m₁ : ℕ} (hS : I.IsList Z Λ m₁ S)
    (m : ℕ) (Ex : Finset (Fin N))
    (he : ∀ i, i ∉ I.J → i ∉ Ex → (I.regComp Z i).card ≤ m)
    {B : Finset (Fin N)} (hB : B ∈ (Sᶜ \ I.J).image (I.regComp Z))
    (hm : m < B.card) : B ⊆ Ex \ I.J := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hB
  intro i hi
  have hiJ := (Finset.mem_sdiff.mp (omi_regular_comp_subset I Z S hS hk hi)).2
  have hr : (I.regGraph Z).Reachable k i := by simpa [Step.regComp] using hi
  have heq : I.regComp Z i = I.regComp Z k := by
    ext l
    simp only [Step.regComp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hr.trans, hr.symm.trans⟩
  refine Finset.mem_sdiff.mpr ⟨?_, hiJ⟩
  by_contra hiEx
  exact hm.not_ge (heq ▸ he i hiJ hiEx)

theorem omi_regular_large {N : ℕ} (I : Step N) (Z : ℝ → Config N) (S : Finset (Fin N))
    {Λ : ℝ} {m₁ : ℕ} (hS : I.IsList Z Λ m₁ S) (m : ℕ) (Ex : Finset (Fin N))
    (he : ∀ i, i ∉ I.J → i ∉ Ex → (I.regComp Z i).card ≤ m) (u : ℝ)
    (hu : u ∈ Icc I.a I.b) (hd : dm N ≤ I.d) (f : Fin N → Fin N → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i ∈ Sᶜ \ I.J, ∑ j ∈ (Sᶜ \ I.J).filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ < dm N),
      f i j) ≤
      (∑ B ∈ ((Sᶜ \ I.J).image (I.regComp Z)).filter (fun B => B.card ≤ m),
        ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), f i j) +
      ∑ i ∈ Ex \ I.J, ∑ j ∈ (Ex \ I.J).filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ < dm N),
        f i j := by
  let F := (Sᶜ \ I.J).image (I.regComp Z)
  let Bₛ := F.filter (fun B => B.card ≤ m)
  let Bₗ := F.filter (fun B => ¬ B.card ≤ m)
  let E := Ex \ I.J
  let Near (i j : Fin N) := ‖(Z u i).1 - (Z u j).1‖ < dm N
  let g (i j : Fin N) := if Near i j then f i j else 0
  let row (B : Finset (Fin N)) (i : Fin N) := ∑ j ∈ B.filter (i < ·), g i j
  have hg (i j : Fin N) : 0 ≤ g i j := by unfold g; split <;> simp [hf]
  have hnear (B : Finset (Fin N)) (i : Fin N) :
      row B i = ∑ j ∈ B.filter (fun j => i < j ∧ Near i j), f i j := by
    unfold row g
    rw [← Finset.sum_filter, Finset.filter_filter]
  have hsplit := omi_regular_split I Z S hS u hu hd g hg
  have hleft :
      (∑ i ∈ Sᶜ \ I.J, ∑ j ∈ (Sᶜ \ I.J).filter (fun j => i < j ∧ Near i j), g i j) =
        ∑ i ∈ Sᶜ \ I.J, ∑ j ∈ (Sᶜ \ I.J).filter (fun j => i < j ∧ Near i j), f i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    simp only [g, if_pos (Finset.mem_filter.mp hj).2.2]
  change (∑ i ∈ Sᶜ \ I.J, ∑ j ∈ (Sᶜ \ I.J).filter (fun j => i < j ∧ Near i j), g i j) ≤
    ∑ B ∈ F, ∑ i ∈ B, row B i at hsplit
  rw [hleft, ← Finset.sum_filter_add_sum_filter_not F (fun B => B.card ≤ m)] at hsplit
  refine hsplit.trans (add_le_add ?_ ?_)
  · refine Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    unfold g
    split <;> simp [hf]
  · have hBE (B : Finset (Fin N)) (hB : B ∈ Bₗ) : B ⊆ E := by
      obtain ⟨hF, hm⟩ := Finset.mem_filter.mp hB
      exact omi_regular_large_subset I Z S hS m Ex he hF (lt_of_not_ge hm)
    have hdis : (↑Bₗ : Set (Finset (Fin N))).PairwiseDisjoint id := by
      intro B hB C hC hne
      have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
      have hCF : C ∈ F := (Finset.mem_filter.mp hC).1
      exact omi_regular_comp_disjoint I Z (Sᶜ \ I.J) hBF hCF hne
    calc
      _ ≤ ∑ B ∈ Bₗ, ∑ i ∈ B, row E i := by
        refine Finset.sum_le_sum fun B hB => Finset.sum_le_sum fun i _ => ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hg i j)
        exact Finset.filter_subset_filter _ (hBE B hB)
      _ = ∑ i ∈ Bₗ.biUnion id, row E i := (Finset.sum_biUnion hdis).symm
      _ ≤ ∑ i ∈ E, row E i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => Finset.sum_nonneg fun j _ => hg i j)
        intro i hi
        obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hi
        exact hBE B hB hiB
      _ = _ := Finset.sum_congr rfl fun i _ => hnear E i

end ChaosF.Proofs

module

public import ChaosF.Section9.Proofs.OmiRegularSplit

/-! # Exterior force on the small omitted regular components -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set Classical

lemma omi_regular_exterior {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    {i j : Fin N} (hi : i ∉ I.J) (hj : j ∉ I.regComp Z i) {u : ℝ}
    (hu : u ∈ Icc I.a I.b) (hd : dm N ≤ I.d)
    (hr : ‖(Z u i).1 - (Z u j).1‖ ≤ dm N) : j ∈ I.J := by
  by_contra hjJ
  have hne : i ≠ j := by
    rintro rfl
    exact hj (by simp [Step.regComp])
  have ha : (I.graph Z).Adj i j := ⟨hne, Or.inl ⟨u, hu, hr.trans hd⟩⟩
  have ha' : (I.regGraph Z).Adj i j := ⟨hne, Or.inl ⟨hi, hjJ, ha⟩⟩
  exact hj (by simpa [Step.regComp] using ha'.reachable)

theorem omi_regular_force {N : ℕ} (I : Step N) (Z : ℝ → Config N) (S : Finset (Fin N))
    {Λ : ℝ} {m₁ : ℕ} (hS : I.IsList Z Λ m₁ S) (m : ℕ) (u : ℝ)
    (hu : u ∈ Icc I.a I.b) (hd : dm N ≤ I.d) (f : Fin N → Fin N → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (hsymm : ∀ i j, f i j = f j i) :
    (∑ B ∈ ((Sᶜ \ I.J).image (I.regComp Z)).filter (fun B => B.card ≤ m),
      ∑ i ∈ B, ∑ j ∈ Finset.univ.filter (fun j => j ∉ B), f i j) ≤
      (∑ i ∈ Sᶜ \ I.J, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ dm N ≤ ‖(Z u i).1-(Z u j).1‖), f i j) +
      ∑ i ∈ I.J, ∑ j ∈ Finset.univ.filter (fun j => j ∉ I.J ∧ ‖(Z u i).1-(Z u j).1‖ ≤ dm N), f i j := by
  let A := Sᶜ \ I.J
  let F := A.image (I.regComp Z)
  let C := F.filter (fun B => B.card ≤ m)
  let r (i j : Fin N) := ‖(Z u i).1 - (Z u j).1‖
  let row (i : Fin N) := ∑ j ∈ Finset.univ.filter (fun j => j ∉ I.regComp Z i), f i j
  have hBA (B : Finset (Fin N)) (hB : B ∈ C) : B ⊆ A := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
    exact omi_regular_comp_subset I Z S hS hk
  have hrow (B : Finset (Fin N)) (hB : B ∈ C) (i : Fin N) (hi : i ∈ B) :
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ B), f i j = row i := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
    have hr : (I.regGraph Z).Reachable k i := by simpa [Step.regComp] using hi
    have heq : I.regComp Z i = I.regComp Z k := by
      ext l
      simp only [Step.regComp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hr.trans, hr.symm.trans⟩
    dsimp only [row]
    rw [heq]
  have hdis : (↑C : Set (Finset (Fin N))).PairwiseDisjoint id := by
    intro B hB B' hB' hne
    have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
    have hBF' : B' ∈ F := (Finset.mem_filter.mp hB').1
    exact omi_regular_comp_disjoint I Z A hBF hBF' hne
  have hflat : (∑ B ∈ C, ∑ i ∈ B, ∑ j ∈ Finset.univ.filter (fun j => j ∉ B), f i j) ≤
      ∑ i ∈ A, row i := by
    calc
      _ = ∑ B ∈ C, ∑ i ∈ B, row i :=
        Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun i hi => hrow B hB i hi
      _ = ∑ i ∈ C.biUnion id, row i := (Finset.sum_biUnion hdis).symm
      _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => Finset.sum_nonneg fun j _ => hf i j)
        intro i hi
        obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hi
        exact hBA B hB hiB
  have hsplit (i : Fin N) (hi : i ∈ A) : row i ≤
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ dm N ≤ r i j), f i j) +
      ∑ j ∈ I.J, if r i j ≤ dm N then f i j else 0 := by
    let B := Finset.univ.filter (fun j => j ∉ I.regComp Z i)
    change (∑ j ∈ B, f i j) ≤ _
    rw [← Finset.sum_filter_add_sum_filter_not B (fun j => dm N ≤ r i j), ← Finset.sum_filter]
    apply add_le_add
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hf i j)
      intro j hj
      obtain ⟨hjB, hjr⟩ := Finset.mem_filter.mp hj
      have hjout := (Finset.mem_filter.mp hjB).2
      have hjne : j ≠ i := by rintro rfl; exact hjout (by simp [Step.regComp])
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne, hjr⟩
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hf i j)
      intro j hj
      obtain ⟨hjB, hjr⟩ := Finset.mem_filter.mp hj
      have hn := (not_le.mp hjr).le
      exact Finset.mem_filter.mpr ⟨omi_regular_exterior I Z (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mp hjB).2 hu hd hn, hn⟩
  have hswap : (∑ i ∈ A, ∑ j ∈ I.J, if r i j ≤ dm N then f i j else 0) ≤
      ∑ j ∈ I.J, ∑ i ∈ Finset.univ.filter (fun i => i ∉ I.J ∧ r j i ≤ dm N), f j i := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsym (i : Fin N) : r i j = r j i := norm_sub_rev _ _
    simp_rw [hsym, hsymm _ j]
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2, (Finset.mem_filter.mp hi).2⟩)
      (fun i _ _ => hf j i)
  refine hflat.trans ((Finset.sum_le_sum hsplit).trans ?_)
  rw [Finset.sum_add_distrib]
  exact add_le_add le_rfl hswap

end ChaosF.Proofs

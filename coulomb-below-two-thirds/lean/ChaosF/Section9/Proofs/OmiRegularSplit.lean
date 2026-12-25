module

public import ChaosF.Section9.LongDefs

/-! # Partitioning close omitted regular pairs by contact component -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set Classical

lemma omi_regular_comp_subset {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (S : Finset (Fin N)) {Λ : ℝ} {m₁ : ℕ} (hS : I.IsList Z Λ m₁ S)
    {i : Fin N} (hi : i ∈ Sᶜ \ I.J) : I.regComp Z i ⊆ Sᶜ \ I.J := by
  have hgraph : I.regGraph Z ≤ I.graph Z := by
    intro x y h
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | h
    · exact h.2.2
    · exact h.2.2.symm
  have hi' := Finset.mem_sdiff.mp hi
  intro j hj
  have hr : (I.regGraph Z).Reachable i j := by simpa [Step.regComp] using hj
  have hJ : j ∉ I.J := by
    intro hjJ
    have hne : i ≠ j := fun h => hi'.2 (h.symm ▸ hjJ)
    have hempty : (I.regGraph Z).neighborSet j = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro k hk
      change (I.regGraph Z).Adj j k at hk
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp hk).2 with h | h
      · exact h.1 hjJ
      · exact h.2.1 hjJ
    exact SimpleGraph.not_reachable_of_neighborSet_right_eq_empty hne hempty hr
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr ?_, hJ⟩
  intro hjS
  have hc : i ∈ I.comp Z j := by simpa [Step.comp] using (hr.mono hgraph).symm
  exact (Finset.mem_compl.mp hi'.1) (hS.closed j hjS hc)

lemma omi_regular_comp_disjoint {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (A : Finset (Fin N)) :
    (↑(A.image (I.regComp Z)) : Set (Finset (Fin N))).PairwiseDisjoint id := by
  intro B hB C hC hne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
  refine Finset.disjoint_left.mpr (fun l hl1 hl2 => hne ?_)
  have hi : (I.regGraph Z).Reachable i l := by simpa [Step.regComp] using hl1
  have hj : (I.regGraph Z).Reachable j l := by simpa [Step.regComp] using hl2
  have hij := hi.trans hj.symm
  ext l
  simp only [Step.regComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hij.symm.trans, hij.trans⟩

private lemma omi_regular_comp_union {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (S : Finset (Fin N)) {Λ : ℝ} {m₁ : ℕ} (hS : I.IsList Z Λ m₁ S) :
    ((Sᶜ \ I.J).image (I.regComp Z)).biUnion id = Sᶜ \ I.J := by
  ext i
  constructor
  · intro hi
    obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    exact omi_regular_comp_subset I Z S hS hj hiB
  · intro hi
    exact Finset.mem_biUnion.mpr
      ⟨I.regComp Z i, Finset.mem_image_of_mem _ hi, by simp [Step.regComp]⟩

lemma omi_regular_comp_card {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (S : Finset (Fin N)) {Λ : ℝ} {m₁ : ℕ} (hS : I.IsList Z Λ m₁ S) :
    (∑ B ∈ (Sᶜ \ I.J).image (I.regComp Z), (B.card : ℝ)) ≤ Λ * I.P := by
  have hc := Finset.card_biUnion (t := id) (omi_regular_comp_disjoint I Z (Sᶜ \ I.J))
  rw [omi_regular_comp_union I Z S hS] at hc
  have hle : (∑ B ∈ (Sᶜ \ I.J).image (I.regComp Z), B.card) ≤ Sᶜ.card :=
    hc.symm.trans_le (Finset.card_le_card Finset.sdiff_subset)
  exact (by exact_mod_cast hle : _ ≤ (Sᶜ.card : ℝ)).trans hS.missing

theorem omi_regular_split {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (S : Finset (Fin N)) {Λ : ℝ} {m₁ : ℕ} (hS : I.IsList Z Λ m₁ S)
    (u : ℝ) (hu : u ∈ Icc I.a I.b) (hd : dm N ≤ I.d)
    (f : Fin N → Fin N → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i ∈ Sᶜ \ I.J, ∑ j ∈ (Sᶜ \ I.J).filter
        (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ < dm N), f i j) ≤
      ∑ B ∈ (Sᶜ \ I.J).image (I.regComp Z), ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), f i j := by
  let A := Sᶜ \ I.J
  let F := A.image (I.regComp Z)
  let row (i : Fin N) := ∑ j ∈ A.filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ < dm N), f i j
  change (∑ i ∈ A, row i) ≤ _
  calc
    _ = ∑ i ∈ F.biUnion id, row i := Finset.sum_congr (omi_regular_comp_union I Z S hS).symm (by simp)
    _ = ∑ B ∈ F, ∑ i ∈ B, row i := Finset.sum_biUnion (omi_regular_comp_disjoint I Z A)
    _ ≤ _ := by
      refine Finset.sum_le_sum fun B hB => Finset.sum_le_sum fun i hi => ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hB
      have hiA := omi_regular_comp_subset I Z S hS hk hi
      have hki : (I.regGraph Z).Reachable k i := by simpa [Step.regComp] using hi
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hf i j)
      intro j hj
      obtain ⟨hjA, hij, hjd⟩ := Finset.mem_filter.mp hj
      have hadj : (I.graph Z).Adj i j :=
        ⟨hij.ne, Or.inl ⟨u, hu, hjd.le.trans hd⟩⟩
      have hreg : (I.regGraph Z).Adj i j :=
        ⟨hij.ne, Or.inl ⟨(Finset.mem_sdiff.mp hiA).2, (Finset.mem_sdiff.mp hjA).2, hadj⟩⟩
      exact Finset.mem_filter.mpr ⟨by simpa [Step.regComp] using hki.trans hreg.reachable, hij⟩

end ChaosF.Proofs

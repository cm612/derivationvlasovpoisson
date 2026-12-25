module

public import ChaosF.Section9.Proofs.WeightedSampling

/-! # Greedy selection on a single slab -/

@[expose] public section

namespace ChaosF.Proofs

private lemma part_incidence {ι α : Type} [DecidableEq α] (I : Finset ι) (X : Finset α)
    (F : ι → Finset α) (hF : ∀ i ∈ I, F i ⊆ X) :
    (∑ i ∈ I, (F i).card) = ∑ x ∈ X, (I.filter (fun i => x ∈ F i)).card := by
  have hcard (J : Finset ι) (x : α) :
      (J.filter (fun i => x ∈ F i)).card = ∑ i ∈ J, if x ∈ F i then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  simp only [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hfilter : X.filter (fun x => x ∈ F i) = F i := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hF i hi h, h⟩⟩
  rw [Finset.sum_boole, hfilter, Nat.cast_id]

theorem lngC_part_pick {ι α : Type} [DecidableEq α] (I : Finset ι) (X : Finset α)
    (F : ι → Finset α) (hF : ∀ i ∈ I, F i ⊆ X) (k : ℕ) :
    ∃ S ⊆ X, S.card ≤ k ∧ ∃ R ⊆ I, (∀ i ∈ I, i ∉ R → ∃ j ∈ S, j ∈ F i) ∧
      k * (∑ i ∈ R, (F i).card) ≤ X.card * (I.card - R.card) := by
  induction k generalizing I with
  | zero =>
      refine ⟨∅, Finset.empty_subset _, by simp, I, Finset.Subset.rfl, ?_, by simp⟩
      exact fun i hi hn => (hn hi).elim
  | succ k ih =>
      by_cases hX : X.Nonempty
      · let hits (x : α) := (I.filter (fun i => x ∈ F i)).card
        obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image X hits hX
        let J := I.filter (fun i => x ∉ F i)
        have hJI : J ⊆ I := Finset.filter_subset _ _
        obtain ⟨S, hSX, hSk, R, hRJ, hhit, hbudget⟩ := ih J (fun i hi => hF i (hJI hi))
        have hRI := hRJ.trans hJI
        refine ⟨insert x S, Finset.insert_subset hx hSX, (Finset.card_insert_le _ _).trans (by omega),
          R, hRI, ?_, ?_⟩
        · intro i hi hn
          by_cases hxi : x ∈ F i
          · exact ⟨x, Finset.mem_insert_self _ _, hxi⟩
          · obtain ⟨y, hy, hyi⟩ := hhit i (Finset.mem_filter.mpr ⟨hi, hxi⟩) hn
            exact ⟨y, Finset.mem_insert_of_mem hy, hyi⟩
        · have hstep : (∑ i ∈ R, (F i).card) ≤ X.card * hits x := by
            rw [part_incidence R X F (fun i hi => hF i (hRI hi))]
            calc
              _ ≤ ∑ y ∈ X, hits x :=
                Finset.sum_le_sum fun y hy => (Finset.card_le_card (Finset.filter_subset_filter _ hRI)).trans (hmax y hy)
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
          have hsplit : hits x + J.card = I.card :=
            Finset.card_filter_add_card_filter_not (s := I) (fun i => x ∈ F i)
          have hRcard := Finset.card_le_card hRJ
          have hdiff : I.card - R.card = (J.card - R.card) + hits x := by omega
          rw [Nat.succ_mul, hdiff, Nat.mul_add]
          exact add_le_add hbudget hstep
      · have hXe : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX
        have hzero : ∑ i ∈ I, (F i).card = 0 := by rw [part_incidence I X F hF, hXe]; simp
        refine ⟨∅, Finset.empty_subset _, by simp, I, Finset.Subset.rfl, ?_, by simp [hzero]⟩
        exact fun i hi hn => (hn hi).elim

end ChaosF.Proofs

module
public import RepulsiveChaos.Blocks.Launch.Cap

/-! Selection of the omitted heavy batches (blueprint BLOCKS-PROOFS, LG7). Deterministic: a maximal
disjoint family of heavy batches. Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- (LG7) Selection of the omitted set (deterministic, greedy): a maximal family of pairwise disjoint
batches of `K` labels, each inside one grid ball, has union `omitted` of size `≤ mK` when fewer than `m`
disjoint batches exist, and every grid ball contains fewer than `K` labels outside `omitted`.
Needs `1 ≤ K` (for `K = 0` the conclusion `< 0` is false; see the report). -/
theorem heavy_batches_omit {N : ℕ} (hN : 2 ≤ N) (Z : Config N) (G : Finset (ℝ × Pos)) (K m : ℕ)
    (hK : 1 ≤ K)
    (hfew : ¬ ∃ batches : Finset (Finset (Fin N)), batches.card = m ∧
      (∀ S ∈ batches, S.card = K ∧ ∃ g ∈ G, ∀ i ∈ S, ‖freePosition Z g.1 i-g.2‖ ≤ 11*groupRadius N) ∧
      (batches : Set (Finset (Fin N))).PairwiseDisjoint id) :
    ∃ omitted : Finset (Fin N), omitted.card ≤ m*K ∧ ∀ g ∈ G,
      ((Finset.univ.filter (fun i => i ∉ omitted ∧ ‖freePosition Z g.1 i-g.2‖ ≤ 11*groupRadius N)).card:ℕ) < K := by
  set Q : Finset (Finset (Fin N)) → Prop := fun F =>
    (∀ S ∈ F, S.card = K ∧ ∃ g ∈ G, ∀ i ∈ S, ‖freePosition Z g.1 i-g.2‖ ≤ 11*groupRadius N) ∧
      (F : Set (Finset (Fin N))).PairwiseDisjoint id with hQ
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_max_image (Finset.univ.filter Q) Finset.card
    ⟨∅, by simp [hQ]⟩
  obtain ⟨hFprop, hFdisj⟩ := (Finset.mem_filter.1 hFmem).2
  have hcardF : F.card < m := by
    by_contra h
    push Not at h
    obtain ⟨F', hsub, hcard⟩ := Finset.exists_subset_card_eq h
    exact hfew ⟨F', hcard, fun S hS => hFprop S (hsub hS),
      hFdisj.subset (Finset.coe_subset.2 hsub)⟩
  refine ⟨F.biUnion id, ?_, ?_⟩
  · calc (F.biUnion id).card ≤ ∑ S ∈ F, S.card := Finset.card_biUnion_le
      _ = ∑ S ∈ F, K := Finset.sum_congr rfl fun S hS => (hFprop S hS).1
      _ = F.card * K := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m * K := Nat.mul_le_mul_right _ hcardF.le
  · intro g hg
    by_contra hcon
    push Not at hcon
    obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hcon
    have hSprop : ∀ i ∈ S, i ∉ F.biUnion id ∧
        ‖freePosition Z g.1 i-g.2‖ ≤ 11*groupRadius N := fun i hi =>
      (Finset.mem_filter.1 (hST hi)).2
    have hSnot : S ∉ F := by
      intro hSF
      have hne : S.Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨i, hi⟩ := hne
      exact (hSprop i hi).1 (Finset.mem_biUnion.2 ⟨S, hSF, hi⟩)
    have hdisjS : ∀ S' ∈ F, Disjoint S S' := fun S' hS' => by
      rw [Finset.disjoint_left]
      intro i hi hi'
      exact (hSprop i hi).1 (Finset.mem_biUnion.2 ⟨S', hS', hi'⟩)
    have hFins : insert S F ∈ Finset.univ.filter Q := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro S' hS'
        rcases Finset.mem_insert.1 hS' with rfl | h
        · exact ⟨hScard, g, hg, fun i hi => (hSprop i hi).2⟩
        · exact hFprop S' h
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact hdisjS y hy
        · exact (hdisjS x hx).symm
        · exact hFdisj hx hy hxy
    have hle := hFmax (insert S F) hFins
    rw [Finset.card_insert_of_notMem hSnot] at hle
    omega

end RepulsiveChaos

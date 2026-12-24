module

public import ChaosF.Section3.GroupsDefs

/-! # Enumeration of connected label sets (`linkGraph` trees)

A finite set `T` of labels which induces a connected subgraph of a graph `G` can be enumerated
as `t : Fin (n+1) → Fin N` (injective, with range `T`) so that every label after the first is
adjacent to an earlier one.  The adjacency relation `Linked` is symmetric, so an edge of
`linkGraph` gives `Linked` in the orientation that the tree sums use. -/

@[expose] public section

open MeasureTheory Set Classical

namespace ChaosF.Proofs

open ChaosF S3

/-- A connected set has a boundary edge from any proper nonempty part. -/
lemma te_boundary {N : ℕ} (G : SimpleGraph (Fin N)) (T : Finset (Fin N))
    (hc : (G.induce (T : Set (Fin N))).Connected) (S : Finset (Fin N)) (hS : S ⊆ T) (hsn : S.Nonempty)
    (v : Fin N) (hvT : v ∈ T) (hvS : v ∉ S) :
    ∃ w ∈ S, ∃ u ∈ T, u ∉ S ∧ G.Adj w u := by
  obtain ⟨s, hsS⟩ := hsn
  have hsT : s ∈ (T : Set (Fin N)) := Finset.mem_coe.2 (hS hsS)
  have hvT' : v ∈ (T : Set (Fin N)) := Finset.mem_coe.2 hvT
  obtain ⟨p⟩ := hc.preconnected ⟨s, hsT⟩ ⟨v, hvT'⟩
  let q := p.map (SimpleGraph.Embedding.induce (T : Set (Fin N))).toHom
  have hq : ∀ x ∈ q.support, x ∈ T := by
    intro x hx
    rw [SimpleGraph.Walk.support_map] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact Finset.mem_coe.1 y.2
  obtain ⟨d, hd, hd1, hd2⟩ := q.exists_boundary_dart (S : Set (Fin N)) (Finset.mem_coe.2 hsS) (fun h => hvS (Finset.mem_coe.1 h))
  exact ⟨d.fst, Finset.mem_coe.1 hd1, d.snd, hq _ (q.dart_snd_mem_support_of_mem_darts hd), fun h => hd2 (Finset.mem_coe.2 h), d.adj⟩

/-- A connected set can be enumerated by a sequence in which each term after the first is adjacent to an earlier one. -/
lemma te_order {N : ℕ} (G : SimpleGraph (Fin N)) (T : Finset (Fin N))
    (hc : (G.induce (T : Set (Fin N))).Connected) (x0 : Fin N) (hx0 : x0 ∈ T) :
    ∀ m : ℕ, 1 ≤ m → m ≤ T.card → ∃ f : ℕ → Fin N, (∀ j < m, f j ∈ T) ∧
      (∀ j < m, ∀ j' < m, f j = f j' → j = j') ∧ (∀ j < m, 0 < j → ∃ i < j, G.Adj (f i) (f j)) := by
  intro m hm1
  induction m, hm1 using Nat.le_induction with
  | base =>
    intro _
    refine ⟨fun _ => x0, fun j hj => ?_, fun j hj j' hj' _ => ?_, fun j hj hj0 => ?_⟩
    · have : j = 0 := by omega
      subst this
      exact hx0
    · omega
    · omega
  | succ m hm ih =>
    intro hcard
    obtain ⟨f, hfT, hfinj, hfadj⟩ := ih (by omega)
    -- the image of the first `m` terms
    let S : Finset (Fin N) := (Finset.range m).image f
    have hScard : S.card = m := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        exact hfinj a ha b hb hab
    have hSsub : S ⊆ T := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact hfT j (Finset.mem_range.1 hj)
    have hSn : S.Nonempty := ⟨f 0, Finset.mem_image.2 ⟨0, by simp; omega, rfl⟩⟩
    -- a vertex of `T` outside `S`
    obtain ⟨v, hvT, hvS⟩ : ∃ v ∈ T, v ∉ S := by
      by_contra hcon
      push_neg at hcon
      have : T ⊆ S := hcon
      have := Finset.card_le_card this
      omega
    obtain ⟨w, hwS, u, huT, huS, hadj⟩ := te_boundary G T hc S hSsub hSn v hvT hvS
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hwS
    have hi' : i < m := Finset.mem_range.1 hi
    refine ⟨fun j => if j = m then u else f j, fun j hj => ?_, fun j hj j' hj' heq => ?_, fun j hj hj0 => ?_⟩
    · dsimp only
      by_cases hjm : j = m
      · rw [if_pos hjm]; exact huT
      · rw [if_neg hjm]; exact hfT j (by omega)
    · dsimp only at heq
      by_cases hjm : j = m <;> by_cases hj'm : j' = m
      · omega
      · rw [if_pos hjm, if_neg hj'm] at heq
        exact absurd (by rw [heq]; exact Finset.mem_image.2 ⟨j', Finset.mem_range.2 (by omega), rfl⟩) huS
      · rw [if_neg hjm, if_pos hj'm] at heq
        exact absurd (by rw [← heq]; exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩) huS
      · rw [if_neg hjm, if_neg hj'm] at heq
        exact hfinj j (by omega) j' (by omega) heq
    · by_cases hjm : j = m
      · refine ⟨i, by omega, ?_⟩
        dsimp only
        rw [if_neg (show i ≠ m by omega), if_pos hjm]
        exact hadj
      · obtain ⟨i', hi'', hadj'⟩ := hfadj j (by omega) hj0
        refine ⟨i', by omega, ?_⟩
        dsimp only
        rw [if_neg (show i' ≠ m by omega), if_neg hjm]
        exact hadj'

/-- **Enumeration of a connected label set.**  An injective `t : Fin (n+1) → Fin N` with range `T`, and a parent
map `Fin n → Fin (n+1)` (parents come earlier) such that each `t (parent u)` is adjacent to `t u.succ`. -/
theorem te_enum {N : ℕ} (G : SimpleGraph (Fin N)) (T : Finset (Fin N)) (n : ℕ) (hT : T.card = n + 1)
    (hc : (G.induce (T : Set (Fin N))).Connected) :
    ∃ t : Fin (n + 1) → Fin N, Function.Injective t ∧ Set.range t = (T : Set (Fin N)) ∧
      ∃ parent : Fin n → Fin (n + 1), (∀ u, (parent u).val < u.val + 1) ∧
        ∀ u : Fin n, G.Adj (t (parent u)) (t u.succ) := by
  have hne : T.Nonempty := by
    rw [← Finset.card_pos, hT]; omega
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨f, hfT, hfinj, hfadj⟩ := te_order G T hc x0 hx0 (n + 1) (by omega) (by omega)
  have hSeq : (Finset.range (n + 1)).image f = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact hfT j (Finset.mem_range.1 hj)
    · rw [Finset.card_image_of_injOn, Finset.card_range, hT]
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      exact hfinj a ha b hb hab
  have hadjU : ∀ u : Fin n, ∃ i < u.val + 1, G.Adj (f i) (f (u.val + 1)) := fun u =>
    hfadj (u.val + 1) (by omega) (by omega)
  choose g hg using hadjU
  refine ⟨fun j => f j.val, ?_, ?_, fun u => ⟨g u, by have := (hg u).1; omega⟩, ?_, ?_⟩
  · intro a b hab
    exact Fin.ext (hfinj a.val a.isLt b.val b.isLt hab)
  · ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact hfT j.val j.isLt
    · intro hx
      rw [← hSeq] at hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨⟨j, Finset.mem_range.1 hj⟩, rfl⟩
  · intro u
    exact (hg u).1
  · intro u
    exact (hg u).2

/-- `Linked` is symmetric. -/
lemma te_meet_symm {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {t₀ r V : ℝ} {z z' : Phase}
    (h : Meet φ N t₀ r V z z') : Meet φ N t₀ r V z' z := by
  obtain ⟨u, hu, h1, h2⟩ := h
  exact ⟨u, hu, by rw [norm_sub_rev]; exact h1, by rw [norm_sub_rev]; exact h2⟩

lemma te_linked_symm {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {t₀ : ℝ} {z z' : Phase}
    (h : Linked φ N t₀ z z') : Linked φ N t₀ z' z := by
  rcases h with ⟨h1, h2⟩ | h | h
  · exact Or.inl ⟨by rw [norm_sub_rev]; exact h1, by rw [norm_sub_rev]; exact h2⟩
  · exact Or.inr (Or.inl (te_meet_symm h))
  · exact Or.inr (Or.inr (te_meet_symm h))

/-- An edge of `linkGraph` gives `Linked` in the orientation `z → z'`. -/
lemma te_linked_of_adj {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {t₀ : ℝ} (Z : Config N) {i j : Fin N}
    (h : (linkGraph φ t₀ Z).Adj i j) : Linked φ N t₀ (Z i) (Z j) := by
  rw [linkGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h2 | h2
  · exact h2
  · exact te_linked_symm h2

end ChaosF.Proofs

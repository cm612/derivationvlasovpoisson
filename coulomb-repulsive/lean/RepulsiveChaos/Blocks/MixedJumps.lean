module
public import RepulsiveChaos.Blocks.MixedEndpoint

/-! Entry jumps of the mixed test (MI3, second conjunct, restricted to entries with time ≤ t). -/

@[expose] public section
namespace RepulsiveChaos
open Set Classical

variable {N : ℕ}

lemma foldl_union_mono (L : List (GroupEntry N)) :
    ∀ acc acc' : Finset (Fin N), acc ⊆ acc' →
      (L.map GroupEntry.labels).foldl (· ∪ ·) acc ⊆ (L.map GroupEntry.labels).foldl (· ∪ ·) acc' := by
  induction L with
  | nil => intro acc acc' h; simpa using h
  | cons x L ih =>
    intro acc acc' h
    simp only [List.map_cons, List.foldl_cons]
    exact ih _ _ (Finset.union_subset_union h subset_rfl)

lemma acc_subset_foldl (L : List (GroupEntry N)) :
    ∀ acc : Finset (Fin N), acc ⊆ (L.map GroupEntry.labels).foldl (· ∪ ·) acc := by
  induction L with
  | nil => intro acc; simp
  | cons x L ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons]
    exact le_trans Finset.subset_union_left (ih _)

lemma labels_subset_foldl (L : List (GroupEntry N)) (e : GroupEntry N) (he : e ∈ L) :
    ∀ acc : Finset (Fin N), e.labels ⊆ (L.map GroupEntry.labels).foldl (· ∪ ·) acc := by
  induction L with
  | nil => simp at he
  | cons x L ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons]
    rcases List.mem_cons.1 he with h | h
    · subst h
      exact le_trans Finset.subset_union_right (acc_subset_foldl L _)
    · exact ih h _

lemma foldl_filter_subset (L : List (GroupEntry N)) (p : GroupEntry N → Bool) :
    ∀ acc : Finset (Fin N),
      ((L.filter p).map GroupEntry.labels).foldl (· ∪ ·) acc ⊆
        (L.map GroupEntry.labels).foldl (· ∪ ·) acc := by
  induction L with
  | nil => intro acc; simp
  | cons x L ih =>
    intro acc
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false, List.map_cons, List.foldl_cons]
      exact le_trans (ih acc) (foldl_union_mono L _ _ Finset.subset_union_left)
    · simp only [List.filter_cons, hp, if_true, List.map_cons, List.foldl_cons]
      exact ih _

lemma activePrefix_filter_subset (b : PhysicalBlock N) (L : List (GroupEntry N)) (p : GroupEntry N → Bool) :
    activePrefix b (L.filter p) ⊆ activePrefix b L :=
  foldl_filter_subset L p _

end RepulsiveChaos

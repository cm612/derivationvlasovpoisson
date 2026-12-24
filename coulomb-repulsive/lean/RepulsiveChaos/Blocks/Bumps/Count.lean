module
public import RepulsiveChaos.Blocks.Bumps.FamilyCount

/-! # Part BE, counting: the card decomposition (BE1) of the active set. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

variable {N : ℕ}

/-- Number of encounter entries up to time `t` (copy of `BlocksProofs.encounterCount`). -/
noncomputable def encounterCount (es : List (GroupEntry N)) (t : ℝ) : ℕ :=
  (es.filter (fun e => decide (e.time ≤ t ∧ ∃ i j, e.cause = EntryCause.encounter i j))).length

/-- Number of velocity entries up to time `t` (copy of `BlocksProofs.velocityCount`). -/
noncomputable def velocityCount (es : List (GroupEntry N)) (t : ℝ) : ℕ :=
  (es.filter (fun e => decide (e.time ≤ t ∧ ∃ j, e.cause = EntryCause.velocity j))).length

/-- Union of label sets along a list is bounded by the sum of the sizes. -/
theorem card_foldl_labels_le (L : List (GroupEntry N)) (init : Finset (Fin N)) :
    ((L.map GroupEntry.labels).foldl (· ∪ ·) init).card ≤
      init.card + (L.map (fun e => e.labels.card)).sum := by
  induction L generalizing init with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    have h1 := ih (init ∪ e.labels)
    have h2 := Finset.card_union_le init e.labels
    omega

/-- Entries with time `≤ t` split into encounter and velocity entries. -/
theorem filter_length_split (es : List (GroupEntry N)) (t : ℝ)
    (hcause : ∀ e ∈ es, (∃ i j, e.cause = EntryCause.encounter i j) ∨ (∃ j, e.cause = EntryCause.velocity j)) :
    (es.filter (fun e => decide (e.time ≤ t))).length =
      (es.filter (fun e => decide (e.time ≤ t ∧ ∃ i j, e.cause = EntryCause.encounter i j))).length +
      (es.filter (fun e => decide (e.time ≤ t ∧ ∃ j, e.cause = EntryCause.velocity j))).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := hcause e (List.mem_cons_self)
    have ih' := ih (fun e' h => hcause e' (List.mem_cons_of_mem _ h))
    simp only [List.filter_cons]
    by_cases ht : e.time ≤ t
    · rcases he with ⟨i, j, hc⟩ | ⟨j, hc⟩
      · have hE : ∃ i j, e.cause = EntryCause.encounter i j := ⟨i, j, hc⟩
        have hV : ¬ ∃ j, e.cause = EntryCause.velocity j := by
          rintro ⟨j', h'⟩
          rw [hc] at h'
          cases h'
        simp [ht, hE, hV, ih']
        omega
      · have hV : ∃ j, e.cause = EntryCause.velocity j := ⟨j, hc⟩
        have hE : ¬ ∃ i j, e.cause = EntryCause.encounter i j := by
          rintro ⟨i', j', h'⟩
          rw [hc] at h'
          cases h'
        simp [ht, hV, hE, ih']
        omega
    · simp [ht, ih']

/-- (BE1) Card decomposition (deterministic): `card (blockActive b es t) ≤ card (initialBlockSet b) + m₀ (encounterCount es t + velocityCount es t)`; entries are disjoint launch groups of labels outside `initialBlockSet`, of size `≤ m₀`. -/
theorem active_card_decomposition {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (hgrp : ∀ i ∉ initialBlockSet b, (launchGroup b.δ (blockInitial b) i).card ≤ b.m₀) (t : ℝ) :
    ((blockActive b es t).card:ℝ) ≤ (initialBlockSet b).card + (b.m₀:ℝ)*((encounterCount es t:ℝ)+(velocityCount es t:ℝ)) := by
  have hact : blockActive b es t =
      ((es.filter (fun e => decide (e.time ≤ t))).map GroupEntry.labels).foldl (· ∪ ·) (initialBlockSet b) := rfl
  have hcard := card_foldl_labels_le (es.filter (fun e => decide (e.time ≤ t))) (initialBlockSet b)
  have hbound : ∀ e ∈ es.filter (fun e => decide (e.time ≤ t)), e.labels.card ≤ b.m₀ := by
    intro e he
    obtain ⟨he', -⟩ := List.mem_filter.1 he
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 he'
    have hdisj := (hes.1 l hl).2.1
    have hlab := (hes.1 l hl).2.2.1
    have hc : causeLabel es[l].cause ∉ initialBlockSet b := by
      intro hin
      have hmem : causeLabel es[l].cause ∈ es[l].labels := by
        rw [hlab]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hin' : causeLabel es[l].cause ∈ activePrefix b (es.take l) :=
        (mem_activePrefix_iff b (es.take l) _).2 (Or.inl hin)
      exact Finset.disjoint_left.1 hdisj hin' hmem
    rw [hlab]
    exact hgrp _ hc
  have hsum : ((es.filter (fun e => decide (e.time ≤ t))).map (fun e => e.labels.card)).sum ≤
      (es.filter (fun e => decide (e.time ≤ t))).length * b.m₀ := by
    have := List.sum_le_length_nsmul ((es.filter (fun e => decide (e.time ≤ t))).map (fun e => e.labels.card))
      b.m₀ (by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        exact hbound e he)
    simpa [List.length_map, smul_eq_mul] using this
  have hlen := filter_length_split es t (fun e _ => by
    cases h : e.cause with
    | velocity j => exact Or.inr ⟨j, rfl⟩
    | encounter i j => exact Or.inl ⟨i, j, rfl⟩)
  have hN : (blockActive b es t).card ≤
      (initialBlockSet b).card + (es.filter (fun e => decide (e.time ≤ t))).length * b.m₀ := by
    rw [hact]
    exact le_trans hcard (Nat.add_le_add_left hsum _)
  rw [hlen] at hN
  have hR : ((blockActive b es t).card : ℝ) ≤
      (((initialBlockSet b).card + (encounterCount es t + velocityCount es t) * b.m₀ : ℕ) : ℝ) := by
    exact_mod_cast hN
  unfold encounterCount velocityCount at hR ⊢
  push_cast at hR ⊢
  linarith

end RepulsiveChaos.BlockTestSplit

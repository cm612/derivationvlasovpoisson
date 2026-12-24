module

public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.S7

/-- Converting simultaneous bounds for small unions to an individual-test
bound on retained placement weight. Labels in the union are ignored only
in the outer weighted sum; no restriction is imposed on source labels. -/
theorem signed_placement_trim {α β : Type*} [DecidableEq α] [DecidableEq β]
    (tests : Finset α) (hit : α → Finset β) (w : β → ℝ)
    (p : ℕ) (hp : 0 < p) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B)
    (h : ∀ E ⊆ tests, E.card ≤ p →
      ∑ i ∈ E.biUnion hit, w i ≤ (E.card : ℝ) * A + (p : ℝ) * B) :
    ∃ E ⊆ tests, E.card < p ∧
      (∑ i ∈ E.biUnion hit, w i) ≤ 2 * (p : ℝ) * B ∧
      ∀ t ∈ tests, ∑ i ∈ hit t \ E.biUnion hit, w i ≤ 2 * (A+B) := by
  classical
  let U : Finset α → Finset β := fun E => E.biUnion hit
  let W : Finset β → ℝ := fun V => ∑ i ∈ V, w i
  let C := 2 * (A+B)
  let admissible := tests.powerset.filter fun E => E.card ≤ p
  let score := fun E : Finset α => W (U E) - (E.card : ℝ) * C
  have h_empty : (∅ : Finset α) ∈ admissible := by simp [admissible]
  obtain ⟨E,hE,hmax⟩ := Finset.exists_max_image admissible score ⟨∅,h_empty⟩
  have hEs : E ⊆ tests := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
  have hpE : E.card ≤ p := (Finset.mem_filter.mp hE).2
  have h0 : 0 ≤ score E := by simpa [score,W,U] using hmax ∅ h_empty
  have hb : W (U E) ≤ (E.card : ℝ) * A + (p : ℝ) * B := h E hEs hpE
  have hlo : (E.card : ℝ) * (2*(A+B)) ≤ W (U E) := by linarith [h0]
  have hEAB : (E.card : ℝ) * A + 2 * (E.card : ℝ) * B ≤ (p : ℝ) * B := by
    nlinarith only [hb,hlo]
  have hpE' : E.card < p := by
    by_contra hn
    have he : E.card = p := by omega
    rw [he] at hEAB
    have hpa : 0 ≤ (p : ℝ)*A := mul_nonneg (by positivity) hA
    have hpb : 0 < (p : ℝ)*B := mul_pos (by exact_mod_cast hp) hB
    linarith
  refine ⟨E,hEs,hpE',by nlinarith [mul_nonneg (Nat.cast_nonneg E.card) hB.le],?_⟩
  intro t ht
  by_cases hmem : t ∈ E
  · have hsub : hit t ⊆ U E := fun i hi => Finset.mem_biUnion.mpr ⟨t,hmem,hi⟩
    have he : hit t \ U E = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
    change W (hit t \ U E) ≤ C
    rw [he]
    simpa [W,C] using (show 0 ≤ 2*(A+B) by positivity)
  · have hs : insert t E ⊆ tests := Finset.insert_subset ht hEs
    have hc : (insert t E).card = E.card + 1 := Finset.card_insert_of_notMem hmem
    have hmem' : insert t E ∈ admissible :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, by rw [hc]; omega⟩
    have hscore := hmax _ hmem'
    have hu : U (insert t E) = hit t ∪ U E := by
      ext i
      simp only [U,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_union]
      constructor
      · rintro ⟨s,hs,hi⟩
        rcases hs with rfl | hs
        · exact Or.inl hi
        · exact Or.inr ⟨s,hs,hi⟩
      · rintro (hi | ⟨s,hs,hi⟩)
        · exact ⟨t,Or.inl rfl,hi⟩
        · exact ⟨s,Or.inr hs,hi⟩
    have hW : W (U (insert t E)) = W (hit t \ U E) + W (U E) := by
      rw [hu,←Finset.sdiff_union_self_eq_union]
      exact Finset.sum_union (Finset.disjoint_left.mpr fun _ hdiff hmemU =>
        (Finset.mem_sdiff.mp hdiff).2 hmemU)
    change W (hit t \ U E) ≤ C
    change W (U (insert t E)) - ((insert t E).card : ℝ)*C ≤ W (U E) - (E.card : ℝ)*C at hscore
    rw [hW,hc,Nat.cast_add,Nat.cast_one] at hscore
    linarith

end ChaosF.S7

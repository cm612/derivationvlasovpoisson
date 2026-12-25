module

public import ChaosF.Section7.Proofs.SignedInducedCover
public import ChaosF.Section7.Proofs.SignedSuffixEncounter

@[expose] public section
namespace ChaosF.S7
open Set S6

/-- The actual suffix-visit test on the retained list. This is smaller
than the two-mark envelope used for means; for incidence one must use
this actual graph rather than its probabilistic envelope. -/
noncomputable def signedVisitRow {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Zh : Config N) (S : Finset (Fin N)) (i j : Fin N) : ℝ := by
  classical
  exact if i∈S ∧ j∈S ∧ SufVisit F L A Zh i j then 1 else 0

theorem signed_suf_visit_symm {F : Pred} {N : ℕ} (L : Restart N)
    (A : ℝ) (Zh : Config N) (i j : Fin N) :
    SufVisit F L A Zh i j ↔ SufVisit F L A Zh j i := by
  unfold SufVisit Pred.Cand Pred.rel
  simp only [Prod.fst_sub,Prod.snd_sub,
    norm_sub_rev (F.path L.I.a Zh i _).1 (F.path L.I.a Zh j _).1,
    norm_sub_rev (F.path L.I.a Zh i _).2 (F.path L.I.a Zh j _).2]
  exact and_congr_left (fun _ => ne_comm)

theorem signed_actual_visit_rows {F : Pred} {N : ℕ} (L : Restart N) (A Λ : ℝ)
    (Zh : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh A Λ S)
    (hwin : Icc L.I.b L.T' ⊆ Icc F.α F.θ) (hΛ : 0 ≤ Λ) :
    (∀ i j, 0 ≤ signedVisitRow (F:=F) L A Zh S i j) ∧
      (∀ i, ∑ j, signedVisitRow (F:=F) L A Zh S i j ≤ Λ) ∧
      (∀ j, ∑ i, signedVisitRow (F:=F) L A Zh S i j ≤ Λ) := by
  classical
  let E := signedVisitRow (F:=F) L A Zh S
  have hE (i j) : 0 ≤ E i j := by unfold E signedVisitRow; split_ifs <;> norm_num
  have hr (i) : ∑ j, E i j ≤ Λ := by
    by_cases hi : i∈S
    · let J := S.filter (fun j => SufVisit F L A Zh i j)
      have hsub : J ⊆ F.ccomp L.I.a Zh A i := by
        intro j hj
        obtain ⟨_,hvisit⟩ := Finset.mem_filter.mp hj
        obtain ⟨t,ht,hx⟩ := hvisit.2.2
        have hadj : (F.cgraph L.I.a Zh A).Adj i j :=
          ⟨hvisit.1,Or.inl ⟨t,hwin ht,hx⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj.reachable⟩
      have he : ∑ j, E i j = (J.card:ℝ) := by
        unfold E signedVisitRow
        simp only [hi,true_and]
        rw [←Finset.sum_filter]
        have heq : (Finset.univ.filter (fun j => j∈S ∧ SufVisit F L A Zh i j)) = J := by
          ext j
          simp [J]
        rw [heq]
        simp
      have hcard : (J.card : ℝ) ≤ (F.ccomp L.I.a Zh A i).card := by exact_mod_cast Finset.card_le_card hsub
      exact he.le.trans (hcard.trans (hS.comp i hi))
    · simpa [E,signedVisitRow,hi] using hΛ
  refine ⟨hE,hr,?_⟩
  intro j
  have hsym (i : Fin N) : E i j=E j i := by
    unfold E signedVisitRow
    have he : (i∈S ∧ j∈S ∧ SufVisit F L A Zh i j) ↔
        j∈S ∧ i∈S ∧ SufVisit F L A Zh j i := by rw [signed_suf_visit_symm L A Zh i j,and_left_comm]
    by_cases h : i∈S ∧ j∈S ∧ SufVisit F L A Zh i j
    · simp only [if_pos h,if_pos (he.mp h)]
    · simp only [if_neg h,if_neg (fun H => h (he.mpr H))]
  change (∑ i, E i j) ≤ Λ
  simp_rw [hsym]
  exact hr j

end ChaosF.S7

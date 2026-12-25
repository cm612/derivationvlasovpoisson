module
public import ChaosF.Section4.Proofs.ContactComponents
public import ChaosF.Section4.Proofs.RegularTests
public import ChaosF.Section4.Proofs.ContactStepArithmetic

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

/-- Select one contact time and fixed-set partner per distinct regular
label, after deleting the fast launch marks and tube exceptions. -/
theorem contact_select_marks {N : ℕ} (hN : 1≤N) (I : Step N) (Z : ℝ → Config N)
    (Del : Finset (Fin N)) (hab : I.a≤I.b) (hd : I.d=scd N)
    (hpos : ∀ i,i∉I.J→∀ u∈Icc I.a I.b,
      ‖(Z u i).1-((Z I.a i).1+(u-I.a)•(Z I.a i).2)‖ ≤ scd N/8) :
    ∃ S : Finset (Fin N),∃ τ : Fin N→ℝ,∃ partner : Fin N→Fin N,
      (contactSeeds I Z).card≤S.card+Del.card+(regularFast (Z I.a)).card ∧
      ∀ j∈S,j∉Del ∧ ‖(Z I.a j).2‖≤logScale N^2 ∧ τ j∈Icc 0 (I.b-I.a) ∧ partner j∈I.J ∧
        ‖(Z (I.a+τ j) (partner j)).1-((Z I.a j).1+τ j•(Z I.a j).2)‖≤3*contactRPlus N := by
  classical
  let Q := contactSeeds I Z
  let S := Q.filter (fun j=>j∉Del ∧ ‖(Z I.a j).2‖≤logScale N^2)
  have hsub : Q⊆S∪Del∪regularFast (Z I.a) := by
    intro j hj
    by_cases hDel : j∈Del
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hDel)
    · by_cases hfast : logScale N^2 < ‖(Z I.a j).2‖
      · exact Finset.mem_union_right _ (by simp [regularFast,hfast])
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,hDel,le_of_not_gt hfast⟩))
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hchoose (j : Fin N) (hj : j∈S) :
      ∃ u∈Icc I.a I.b,∃ i∈I.J,‖(Z u j).1-(Z u i).1‖≤I.d := by
    obtain ⟨hjout,i,hi,hAdj⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hh := (SimpleGraph.fromRel_adj _ _ _).mp hAdj
    rcases hh.2 with h|h
    · obtain ⟨u,hu,hdist⟩ := h
      exact ⟨u,hu,i,hi,hdist⟩
    · obtain ⟨u,hu,hdist⟩ := h
      exact ⟨u,hu,i,hi,by rw [norm_sub_rev]; exact hdist⟩
  choose u hu i hi hdist using hchoose
  let τ := fun j=>if hj:j∈S then u j hj-I.a else 0
  let partner := fun j=>if hj:j∈S then i j hj else j
  have hR : scd N≤contactRPlus N := le_max_left _ _
  have hd0 : 0 ≤ scd N := by unfold scd powScale; positivity
  refine ⟨S,τ,partner,hcard,fun j hj=>?_⟩
  have hQ := (Finset.mem_filter.mp hj)
  have hjout := (Finset.mem_filter.mp hQ.1).2.1
  have htime := hu j hj
  have hι := hi j hj
  have hdist' := hdist j hj
  have hfree := hpos j hjout (u j hj) htime
  rw [hd] at hdist'
  have he : I.a+(u j hj-I.a)=u j hj := by ring
  unfold τ partner
  rw [dif_pos hj,dif_pos hj,he]
  refine ⟨hQ.2.1,hQ.2.2,⟨by linarith [htime.1],by linarith [htime.2]⟩,hι,?_⟩
  calc
    _ ≤ ‖(Z (u j hj) (i j hj)).1-(Z (u j hj) j).1‖+
      ‖(Z (u j hj) j).1-((Z I.a j).1+(u j hj-I.a)•(Z I.a j).2)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ scd N+scd N/8 := by rw [norm_sub_rev]; exact add_le_add hdist' hfree
    _ ≤ _ := by linarith

end ChaosF.Proofs

module
public import ChaosF.Section4.Proofs.RegularSeeds
public import ChaosF.Section4.Proofs.RegularGraphExceptions

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem regular_adj_data {N : ℕ} (I : Step N) (Z : ℝ → Config N) {i j : Fin N}
    (h : (I.regGraph Z).Adj i j) :
    i∉I.J ∧ j∉I.J ∧ ∃ u∈Icc I.a I.b,‖(Z u i).1-(Z u j).1‖≤I.d := by
  unfold Step.regGraph at h
  obtain ⟨hij,h⟩ := h
  have h' : i∉I.J ∧ j∉I.J ∧ (I.graph Z).Adj i j := by
    rcases h with h|h
    · exact h
    · exact ⟨h.2.1,h.1,h.2.2.symm⟩
  obtain ⟨_,hg⟩ := h'.2.2
  rcases hg with ⟨u,hu,hh⟩|⟨u,hu,hh⟩
  · exact ⟨h'.1,h'.2.1,⟨u,hu,hh⟩⟩
  · exact ⟨h'.1,h'.2.1,⟨u,hu,by simpa only [norm_sub_rev] using hh⟩⟩

/-- Contacts between regular labels are contacts between their
free flights at the left endpoint with only a fixed radius enlargement. -/
theorem regular_free_contact {N : ℕ} (I : Step N) (Z : ℝ → Config N) {T : ℝ}
    (ht : I.InTime T) (hd : 0<I.d) (hpos : ∀ i∉I.J,∀ u∈Icc I.a I.b,
      ‖(Z u i).1-((Z I.a i).1+(u-I.a) • (Z I.a i).2)‖≤I.d)
    (i j : Fin N) (hij : (I.regGraph Z).Adj i j) :
    ∃ s∈Icc 0 I.h,
      ‖((Z I.a i).1+s • (Z I.a i).2)-((Z I.a j).1+s • (Z I.a j).2)‖≤3*I.d := by
  obtain ⟨hi,hj,u,hu,hh⟩ := regular_adj_data I Z hij
  let X := (Z I.a i).1+(u-I.a) • (Z I.a i).2
  let Y := (Z I.a j).1+(u-I.a) • (Z I.a j).2
  refine ⟨u-I.a,⟨by linarith [hu.1],by linarith [hu.2,ht.length]⟩,?_⟩
  change ‖X-Y‖≤_
  rw [show X-Y=(X-(Z u i).1)+((Z u i).1-(Z u j).1)+((Z u j).1-Y) by abel]
  have hX := hpos i hi u hu
  have hY := hpos j hj u hu
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_sub_rev X (Z u i).1]
  change ‖(Z u i).1-X‖+_+‖(Z u j).1-Y‖≤_
  linarith

/-- The regular graph is controlled by the narrow free groups, except
for their intersections with the fast visitor seeds. -/
theorem regular_contact_exceptions {N : ℕ} (I : Step N) (Z : ℝ → Config N) {T : ℝ}
    (ht : I.InTime T) (hd : 0<I.d)
    (D : Finset (Fin N)) (m : ℕ)
    (hpos : ∀ i∉I.J,∀ u∈Icc I.a I.b,
      ‖(Z u i).1-((Z I.a i).1+(u-I.a) • (Z I.a i).2)‖≤I.d) :
    ∃ Ex : Finset (Fin N),
      Ex.card≤(regularFast (Z I.a)).card+
        (univ.filter fun i=>m<(regGraphGroup (ChaosF.S4.flightGraph (50*I.d) (-I.h) I.h (Z I.a)) i).card).card+
        m*(regularSeeds I.h I.d (Z I.a) D).card ∧
      ∀ i∉Ex,(I.regComp Z i).card ≤ m ∧ ∀ j∈I.regComp Z i,‖(Z I.a j).2‖≤logScale N^2 := by
  classical
  let W := ChaosF.S4.flightGraph (50*I.d) (-I.h) I.h (Z I.a)
  let F := regularFast (Z I.a)
  let B := regularSeeds I.h I.d (Z I.a) D
  have hs (i : Fin N) (hi : i∉F) : ‖(Z I.a i).2‖≤logScale N^2 := by
    by_contra! h
    exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hslow (i j : Fin N) (hij : (I.regGraph Z).Adj i j) (hi : i∉F) (hj : j∉F) : W.Adj i j := by
    obtain ⟨u,hu,hc⟩ := regular_free_contact I Z ht hd hpos i j hij
    have hh : 0≤I.h := by linarith [ht.order,ht.length]
    exact ⟨hij.ne,Or.inl ⟨hs i hi,hs j hj,u,⟨by linarith [hu.1],hu.2⟩,hc.trans (by linarith)⟩⟩
  have hSeeds (i j : Fin N) (hij : (I.regGraph Z).Adj i j) (hi : i∉F) (hj : j∈F) : i∈B := by
    obtain ⟨u,hu,hc⟩ := regular_free_contact I Z ht hd hpos j i hij.symm
    by_cases hiD : i∈D
    · exact Finset.mem_union_left _ hiD
    · apply Finset.mem_union_right _
      apply mem_biUnion.mpr
      exact ⟨j,hj,mem_filter.mpr ⟨mem_compl.mpr hiD,hs i hi,⟨u,hu,hc⟩⟩⟩
  obtain ⟨Ex,hEx,hgood⟩ := reg_graph_exceptions (I.regGraph Z) W F B m hslow hSeeds
  exact ⟨Ex,hEx,fun i hi=>⟨(hgood i hi).1,fun j hj=>hs j ((hgood i hi).2 j hj)⟩⟩
end ChaosF.Proofs

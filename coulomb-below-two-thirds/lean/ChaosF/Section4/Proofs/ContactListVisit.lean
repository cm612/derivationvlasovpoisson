module
public import ChaosF.Section4.Proofs.ContactReverseTube
public import ChaosF.Section4.Proofs.ContactRefFree
public import ChaosF.Section4.Proofs.ContactListRemove

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory
set_option backward.isDefEq.respectTransparency false

noncomputable def contactRefVisit {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) (S : Finset (Fin N))
    (back : Bool) (j : Fin N) : Finset (Fin N) := S.filter fun i=>
  ∃ u∈Set.Icc I.a I.b,‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖≤I.d/2

theorem contact_ref_visit_column {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N)
    (hh : 0<I.h) (hh1 : I.h≤1) (hd : 0<I.d) (hsmall : Cf*I.h^2≤I.d)
    (S Del : Finset (Fin N)) (C : ℝ) (m : ℕ) (hC : 0≤C) (back : Bool)
    (hbox : ∀ i,‖Z (I.from' back) i‖≤(N:ℝ)^3)
    (hslow : ∀ i∈S,i∉Del ∧ ‖(Z (I.from' back) i).2‖≤logScale N^2)
    (hTube : ∀ x v : Pos,‖x‖≤2*(N:ℝ)^3→‖v‖≤2*(N:ℝ)^3 →
      ∀ u₀∈Set.Icc (-1:ℝ) 1,∀ l∈Set.Icc (0:ℝ) (10*I.h*logScale N^2/(logScale N^2+‖v‖)),
      ((Delᶜ.filter fun i=>‖(Z (I.from' back) i).2‖≤logScale N^2 ∧
        ∃ u∈Set.Icc u₀ (u₀+l),‖x+(u-u₀)•v-((Z (I.from' back) i).1+u•(Z (I.from' back) i).2)‖≤20*I.d).card:ℝ)≤
        C*logScale N^m*(1+N*I.h*I.d^2)) (j : Fin N) :
    ((contactRefVisit I E Z S back j).card:ℝ)≤
      2*(1+‖(Z (I.from' back) j).2‖)*C*logScale N^m*(1+(N:ℝ)*I.h*I.d^2) := by
  let z := Z (I.from' back)
  have hfree (i : Fin N) (u : ℝ) (hu : u∈Set.Icc I.a I.b) :
      ‖(I.ref E Z back u i).1-((z i).1+(u-I.from' back)•(z i).2)‖≤I.d :=
    (contact_ref_free I E Z hE ht hh back i u hu).trans hsmall
  have henc (i : Fin N) (u : ℝ) (hu : u∈Set.Icc I.a I.b)
      (hv : ‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖≤I.d/2) :
      ‖((z j).1+(u-I.from' back)•(z j).2)-((z i).1+(u-I.from' back)•(z i).2)‖≤3*I.d := by
    have he := norm_sub_le_norm_sub_add_norm_sub ((z j).1+(u-I.from' back)•(z j).2) (I.ref E Z back u j).1 ((z i).1+(u-I.from' back)•(z i).2)
    have he' := norm_sub_le_norm_sub_add_norm_sub (I.ref E Z back u j).1 (I.ref E Z back u i).1 ((z i).1+(u-I.from' back)•(z i).2)
    rw [norm_sub_rev ((z j).1+(u-I.from' back)•(z j).2) (I.ref E Z back u j).1] at he
    rw [norm_sub_rev (I.ref E Z back u j).1 (I.ref E Z back u i).1] at he'
    linarith [hfree i u hu,hfree j u hu]
  cases back with
  | false =>
    let A := Delᶜ.filter (fun i=>‖(z i).2‖≤logScale N^2 ∧ ∃ u∈Set.Icc 0 I.h,‖((z j).1+u•(z j).2)-((z i).1+u•(z i).2)‖≤3*I.d)
    have hsub : contactRefVisit I E Z S false j⊆A := by
      intro i hi
      obtain ⟨hiS,u,hu,hv⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (hslow i hiS).1,(hslow i hiS).2,u-I.a,⟨by linarith [hu.1],by linarith [hu.2,ht.length]⟩,?_⟩
      exact henc i u hu hv
    exact (by exact_mod_cast Finset.card_le_card hsub : (_:ℝ)≤A.card).trans (regular_fast_tube I.h I.d hN hh hh1 hd z Del C m hC hbox hTube j)
  | true =>
    let A := Delᶜ.filter (fun i=>‖(z i).2‖≤logScale N^2 ∧ ∃ u∈Set.Icc (-I.h) 0,‖((z j).1+u•(z j).2)-((z i).1+u•(z i).2)‖≤3*I.d)
    have hsub : contactRefVisit I E Z S true j⊆A := by
      intro i hi
      obtain ⟨hiS,u,hu,hv⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr (hslow i hiS).1,(hslow i hiS).2,u-I.b,⟨by linarith [hu.1,ht.length],by linarith [hu.2]⟩,?_⟩
      exact henc i u hu hv
    exact (by exact_mod_cast Finset.card_le_card hsub : (_:ℝ)≤A.card).trans (regular_backward_tube I.h I.d hN hh hh1 hd z Del C m hC hbox hTube j)

/-- Remove any retained component with a reference visit to an original
omitted source. Subsequent deletions preserve the visit property. -/
theorem contact_list_remove_visits {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (S : Finset (Fin N)) (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hd : 0<I.d) (δ : ℝ) (hδ : δ≤I.d/8)
    (hclosed : ∀ i∈S,I.comp Z i⊆S) (hsize : ∀ i∈S,(I.comp Z i).card ≤ m)
    (hpos : ∀ i∈S,∀ u∈Set.Icc I.a I.b,∀ back,‖(Z u i).1-(I.ref E Z back u i).1‖ ≤ δ)
    (hcolumn : ∀ back,∑ j∈Sᶜ,((contactRefVisit I E Z S back j).card:ℝ)≤B) :
    ∃ S' : Finset (Fin N),S'⊆S ∧ (S'ᶜ.card:ℝ)≤Sᶜ.card+(m:ℝ)*(2*B) ∧
      (∀ i∈S',I.comp Z i⊆S') ∧
      ∀ back,∀ i∈S',∀ j,i≠j→(∃ u∈Set.Icc I.a I.b,‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖≤I.d/2)→j∈I.comp Z i := by
  let D := (Sᶜ.biUnion (contactRefVisit I E Z S false))∪(Sᶜ.biUnion (contactRefVisit I E Z S true))
  have hD : (D.card:ℝ)≤2*B := by
    have h1 : ((Sᶜ.biUnion (contactRefVisit I E Z S false)).card:ℝ)≤B :=
      (by exact_mod_cast Finset.card_biUnion_le : (_:ℝ)≤∑ j∈Sᶜ,((contactRefVisit I E Z S false j).card:ℝ)).trans (hcolumn false)
    have h2 : ((Sᶜ.biUnion (contactRefVisit I E Z S true)).card:ℝ)≤B :=
      (by exact_mod_cast Finset.card_biUnion_le : (_:ℝ)≤∑ j∈Sᶜ,((contactRefVisit I E Z S true j).card:ℝ)).trans (hcolumn true)
    have hD' : (D.card:ℝ)≤((Sᶜ.biUnion (contactRefVisit I E Z S false)).card:ℝ)+((Sᶜ.biUnion (contactRefVisit I E Z S true)).card:ℝ) := by
      exact_mod_cast Finset.card_union_le (Sᶜ.biUnion (contactRefVisit I E Z S false)) (Sᶜ.biUnion (contactRefVisit I E Z S true))
    linarith only [h1,h2,hD']
  obtain ⟨S',hS',hdisj,hcount,hclose⟩ := contact_list_remove I Z S D m hclosed hsize
  refine ⟨S',hS', (by exact_mod_cast hcount : (S'ᶜ.card:ℝ)≤Sᶜ.card+(m:ℝ)*D.card).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hD (by positivity)) _),hclose,?_⟩
  intro back i hi j hij hv
  by_cases hj : j∈S
  · obtain ⟨u,hu,hvisit⟩ := hv
    have h1 := hpos i (hS' hi) u hu back
    have h2 := hpos j hj u hu back
    have he := norm_sub_le_norm_sub_add_norm_sub (Z u i).1 (I.ref E Z back u i).1 (Z u j).1
    have he' := norm_sub_le_norm_sub_add_norm_sub (I.ref E Z back u i).1 (I.ref E Z back u j).1 (Z u j).1
    rw [norm_sub_rev (I.ref E Z back u j).1 (Z u j).1] at he'
    have hadj : (I.graph Z).Adj i j := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hij,Or.inl ⟨u,hu,by linarith⟩⟩
    exact (by simpa [Step.comp] using hadj.reachable)
  · have hiD : i∈D := by
      have hmem : i∈contactRefVisit I E Z S back j := Finset.mem_filter.mpr ⟨hS' hi,hv⟩
      cases back
      · exact Finset.mem_union_left _ (mem_biUnion.mpr ⟨j,mem_compl.mpr hj,hmem⟩)
      · exact Finset.mem_union_right _ (mem_biUnion.mpr ⟨j,mem_compl.mpr hj,hmem⟩)
    exact (Finset.disjoint_left.mp hdisj hi hiD).elim
end ChaosF.Proofs

module
public import ChaosF.Section7.Proofs.SignedColourPack

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs
open scoped BigOperators

/-- Restrict the coarse conflict graph to the retained marks before
coloring. This keeps the degree bound without imposing row bounds
on any discarded vertex. -/
noncomputable def signedRetainedGraph {F : Pred} {N : ℕ} (s A : ℝ)
    (Zh : Config N) (S : Finset (Fin N)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun i j => i∈S ∧ j∈S ∧ (F.cgraph s Zh A).Adj i j

theorem signed_retained_adj {F : Pred} {N : ℕ} (s A : ℝ) (Zh : Config N) (S : Finset (Fin N))
    (i j : Fin N) :
    (signedRetainedGraph (F:=F) s A Zh S).Adj i j ↔
      i∈S ∧ j∈S ∧ (F.cgraph s Zh A).Adj i j := by
  rw [signedRetainedGraph,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,⟨hi,hj,h⟩|⟨hj,hi,h⟩⟩
    · exact ⟨hi,hj,h⟩
    · exact ⟨hi,hj,h.symm⟩
  · rintro ⟨hi,hj,h⟩
    exact ⟨h.ne,Or.inl ⟨hi,hj,h⟩⟩

/-- On every retained vertex, the neighbor set injects into its coarse
component. Off the retained set the conflict degree is zero. -/
theorem signed_retained_degree {F : Pred} {N : ℕ} (s A Λ : ℝ) (Zh : Config N)
    (S : Finset (Fin N)) (hS : F.Coarse s Zh A Λ S) (D : ℕ) (hD : Λ ≤ (D:ℝ)) :
    let G := signedRetainedGraph (F:=F) s A Zh S
    ∀ [DecidableRel G.Adj], ∀ i, (G.neighborFinset i).card ≤ D := by
  intro G _
  classical
  intro i
  by_cases hi : i∈S
  · have hsub : G.neighborFinset i ⊆ F.ccomp s Zh A i := by
      intro j hj
      have h := (signed_retained_adj s A Zh S i j).mp ((G.mem_neighborFinset i j).mp hj)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.2.reachable⟩
    exact (Finset.card_le_card hsub).trans (by exact_mod_cast (hS.comp i hi).trans hD)
  · have hno : G.neighborFinset i=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact hi ((signed_retained_adj s A Zh S i j).mp ((G.mem_neighborFinset i j).mp hj)).1
    simp [hno]

/-- Deterministic decomposition of the suffix visits. The quantitative
impulse estimates are independent of this coloring step. -/
theorem signed_induced_cover {F : Pred} {N : ℕ} (L : Restart N) (A Λ : ℝ) (Zh : Config N)
    (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh A Λ S)
    (hwin : Icc L.I.b L.T'⊆Icc F.α F.θ) (D : ℕ) (hD : Λ ≤ (D:ℝ)) :
    ∃ (n : Fin (2*D*(D+1)+1) → ℕ)
      (M : ∀ r, Fin (n r) → Fin N × Fin N),
      (∀ r, IsMatching (M r) ∧ NonAdj F L.I.a A Zh (M r) ∧
        ∀ e, (M r e).1∈S ∧ (M r e).2∈S ∧ (M r e).1<(M r e).2 ∧ SufVisit F L A Zh (M r e).1 (M r e).2) ∧
      ∀ i∈S, ∀ j∈S, i<j → SufVisit F L A Zh i j →
        ∃! p : (r : Fin (2*D*(D+1)+1)) × Fin (n r), M p.1 p.2=(i,j) ∨ M p.1 p.2=(j,i) := by
  classical
  let G := signedRetainedGraph (F:=F) L.I.a A Zh S
  let E := (S ×ˢ S).filter (fun p => p.1<p.2 ∧ SufVisit F L A Zh p.1 p.2)
  let sym : Fin N × Fin N → Sym2 (Fin N) := fun p => s(p.1,p.2)
  let T := E.image sym
  have hE (p : Fin N × Fin N) (hp : p∈E) :
      p.1∈S ∧ p.2∈S ∧ p.1<p.2 ∧ SufVisit F L A Zh p.1 p.2 := by
    have hh := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_product.mp hh.1).1,(Finset.mem_product.mp hh.1).2,hh.2⟩
  have hT : ∀ p∈T, p∈G.edgeSet := by
    intro p hp
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hi,hj,hlt,hvisit⟩ := hE (i,j) hij
    change s(i,j)∈G.edgeSet
    rw [SimpleGraph.mem_edgeSet,signed_retained_adj]
    refine ⟨hi,hj,?_⟩
    obtain ⟨u,hu,hval⟩ := hvisit.2.2
    exact ⟨ne_of_lt hlt,Or.inl ⟨u,hwin hu,hval⟩⟩
  have heq {p q : Fin N × Fin N} (hp : p∈E) (hq : q∈E) (hh : sym p=sym q) : p=q := by
    change s(p.1,p.2)=s(q.1,q.2) at hh
    rcases Sym2.eq_iff.mp hh with h|h
    · exact Prod.ext h.1 h.2
    · exact (not_lt_of_ge (hE q hq).2.2.1.le (by simpa only [h.1,h.2] using (hE p hp).2.2.1)).elim
  obtain ⟨d,hd⟩ := induced_matching_colouring_proof G T hT D
    (signed_retained_degree L.I.a A Λ Zh S hS D hD)
  obtain ⟨n,M,hM,hu⟩ := signed_pack_colours E _ (d ∘ sym)
  have hData (r) (e : Fin (n r)) := hE (M r e) (hM r e).1
  have hsep (r) (e f : Fin (n r)) (hef : e≠f)
      (x y : Fin N) (hx : x∈sym (M r e)) (hy : y∈sym (M r f)) :
      x≠y ∧ ¬(F.cgraph L.I.a Zh A).Adj x y := by
    have hneq : sym (M r e)≠sym (M r f) := by
      intro hh
      have heq' := heq (hM r e).1 (hM r f).1 hh
      obtain ⟨p,hp,hu'⟩ := hu (M r f) (hM r f).1
      have hp₁ := hu' ⟨r,e⟩ heq'
      have hp₂ := hu' ⟨r,f⟩ rfl
      exact hef (by cases hp₁.trans hp₂.symm; rfl)
    have hc : d (sym (M r e))=d (sym (M r f)) := (hM r e).2.trans (hM r f).2.symm
    have h := hd _ (Finset.mem_image_of_mem sym (hM r e).1)
      _ (Finset.mem_image_of_mem sym (hM r f).1) hneq hc x hx y hy
    have hxs : x∈S := by
      rcases Sym2.mem_iff.mp hx with hx'|hx' <;> subst x
      · exact (hData r e).1
      · exact (hData r e).2.1
    have hys : y∈S := by
      rcases Sym2.mem_iff.mp hy with hy'|hy' <;> subst y
      · exact (hData r f).1
      · exact (hData r f).2.1
    exact ⟨h.1,fun hh => h.2 ((signed_retained_adj L.I.a A Zh S x y).mpr ⟨hxs,hys,hh⟩)⟩
  refine ⟨n,M,?_ ,?_⟩
  · intro r
    refine ⟨?_,?_,hData r⟩
    · intro a b hab
      cases a with
      | inl e =>
        cases b with
        | inl f =>
          by_cases he : e=f
          · exact congrArg Sum.inl he
          · have hh := hsep r e f he (M r e).1 (M r f).1 (by simp [sym]) (by simp [sym])
            exact (hh.1 hab).elim
        | inr f =>
          by_cases he : e=f
          · subst f
            exact ((ne_of_lt (hData r e).2.2.1) hab).elim
          · have hh := hsep r e f he (M r e).1 (M r f).2 (by simp [sym]) (by simp [sym])
            exact (hh.1 hab).elim
      | inr e =>
        cases b with
        | inl f =>
          by_cases he : e=f
          · subst f
            exact ((ne_of_lt (hData r e).2.2.1) hab.symm).elim
          · have hh := hsep r e f he (M r e).2 (M r f).1 (by simp [sym]) (by simp [sym])
            exact (hh.1 hab).elim
        | inr f =>
          by_cases he : e=f
          · exact congrArg Sum.inr he
          · have hh := hsep r e f he (M r e).2 (M r f).2 (by simp [sym]) (by simp [sym])
            exact (hh.1 hab).elim
    · intro e f hef x hx y hy
      have hx' : x∈sym (M r e) := by simpa [sym,Sym2.mem_iff,Finset.mem_insert,Finset.mem_singleton] using hx
      have hy' : y∈sym (M r f) := by simpa [sym,Sym2.mem_iff,Finset.mem_insert,Finset.mem_singleton] using hy
      exact (hsep r e f hef x y hx' hy').2
  · intro i hi j hj hij hvisit
    have hmem : (i,j)∈E := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hij,hvisit⟩
    obtain ⟨p,hp,hu'⟩ := hu (i,j) hmem
    refine ⟨p,Or.inl hp,?_⟩
    intro q hq
    apply hu'
    rcases hq with hq|hq
    · exact hq
    · have hh := (hData q.1 q.2).2.2.1
      rw [hq] at hh
      exact (not_lt_of_ge hij.le hh).elim

end ChaosF.S7

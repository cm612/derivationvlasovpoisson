module
public import ChaosF.Section7.Proofs.SignedColourPack

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

/-- Enumerate a bounded-degree ordered edge set into independent
matchings, with a fixed polynomial colour count. -/
theorem current_matching_cover {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (E : Finset (Fin N×Fin N)) (m : ℕ)
    (hE : ∀ a∈E,a.1<a.2 ∧ G.Adj a.1 a.2)
    (hdeg : ∀ i,(G.neighborFinset i).card≤m) :
    ∃ (n : Fin (2*m*(m+1)+1)→ℕ) (M : ∀ r,Fin (n r)→Fin N×Fin N),
      (∀ r,IsMatching (M r) ∧ ∀ e,M r e∈E) ∧
      ∀ a∈E,∃! p : (r : Fin (2*m*(m+1)+1))×Fin (n r),M p.1 p.2=a := by
  let sym : Fin N×Fin N→Sym2 (Fin N) := fun p=>s(p.1,p.2)
  let T := E.image sym
  have hT : ∀ p∈T,p∈G.edgeSet := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    change s(a.1,a.2)∈G.edgeSet
    rw [SimpleGraph.mem_edgeSet]
    exact (hE a ha).2
  have heq {p q : Fin N×Fin N} (hp : p∈E) (hq : q∈E) (hh : sym p=sym q) : p=q := by
    change s(p.1,p.2)=s(q.1,q.2) at hh
    rcases Sym2.eq_iff.mp hh with h|h
    · exact Prod.ext h.1 h.2
    · exact (not_lt_of_ge (hE q hq).1.le (by simpa only [h.1,h.2] using (hE p hp).1)).elim
  obtain ⟨d,hd⟩ := induced_matching_colouring_proof G T hT m hdeg
  obtain ⟨n,M,hM,hu⟩ := signed_pack_colours E _ (d ∘ sym)
  refine ⟨n,M,?_,hu⟩
  intro r
  have hData (e : Fin (n r)) := hE (M r e) (hM r e).1
  have hsep (e f : Fin (n r)) (hef : e≠f)
      (x y : Fin N) (hx : x∈sym (M r e)) (hy : y∈sym (M r f)) : x≠y := by
    have hneq : sym (M r e)≠sym (M r f) := by
      intro hh
      have heq' := heq (hM r e).1 (hM r f).1 hh
      obtain ⟨p,hp,hu'⟩ := hu (M r f) (hM r f).1
      have hp₁ := hu' ⟨r,e⟩ heq'
      have hp₂ := hu' ⟨r,f⟩ rfl
      exact hef (by cases hp₁.trans hp₂.symm; rfl)
    have hc : d (sym (M r e))=d (sym (M r f)) := (hM r e).2.trans (hM r f).2.symm
    exact (hd _ (Finset.mem_image_of_mem sym (hM r e).1)
      _ (Finset.mem_image_of_mem sym (hM r f).1) hneq hc x hx y hy).1
  refine ⟨?_,fun e=>(hM r e).1⟩
  intro a b hab
  cases a with
  | inl e =>
    cases b with
    | inl f =>
      by_cases he : e=f
      · exact congrArg Sum.inl he
      · exact (hsep e f he (M r e).1 (M r f).1 (by simp [sym]) (by simp [sym]) hab).elim
    | inr f =>
      by_cases he : e=f
      · subst f
        exact ((ne_of_lt (hData e).1) hab).elim
      · exact (hsep e f he (M r e).1 (M r f).2 (by simp [sym]) (by simp [sym]) hab).elim
  | inr e =>
    cases b with
    | inl f =>
      by_cases he : e=f
      · subst f
        exact ((ne_of_lt (hData e).1) hab.symm).elim
      · exact (hsep e f he (M r e).2 (M r f).1 (by simp [sym]) (by simp [sym]) hab).elim
    | inr f =>
      by_cases he : e=f
      · exact congrArg Sum.inr he
      · exact (hsep e f he (M r e).2 (M r f).2 (by simp [sym]) (by simp [sym]) hab).elim

/-- Exact summation over a disjoint matching enumeration; no sign
hypothesis or symmetric-weight convention is needed for ordered edges. -/
theorem current_matching_enum_sum {N K : ℕ} {n : Fin K→ℕ}
    (E : Finset (Fin N×Fin N)) (M : ∀ r,Fin (n r)→Fin N×Fin N)
    (hM : ∀ r e,M r e∈E)
    (hcov : ∀ a∈E,∃! p : (r : Fin K)×Fin (n r),M p.1 p.2=a)
    (f : Fin N×Fin N→ℝ) :
    ∑ a∈E,f a=∑ r,∑ e,f (M r e) := by
  let g : ((r : Fin K)×Fin (n r))→Fin N×Fin N := fun p=>M p.1 p.2
  have hs : ∑ p : ((r : Fin K)×Fin (n r)),f (g p)=∑ a∈E,f a := by
    apply Finset.sum_nbij g
    · intro p _
      exact hM p.1 p.2
    · intro a _ b _ he
      obtain ⟨p,hp,hu⟩ := hcov (g a) (hM a.1 a.2)
      exact (hu a rfl).trans (hu b he.symm).symm
    · intro a ha
      obtain ⟨p,hp,_⟩ := hcov a ha
      exact ⟨p,Finset.mem_univ _,hp⟩
    · simp
  rw [Finset.sum_sigma' Finset.univ (fun _=>Finset.univ) (fun r e=>f (M r e))]
  simp only [Finset.univ_sigma_univ]
  exact hs.symm

end ChaosF.Proofs

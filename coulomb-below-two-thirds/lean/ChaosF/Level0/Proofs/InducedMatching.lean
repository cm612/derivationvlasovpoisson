module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

namespace ChaosF.Proofs
open Finset
universe u

theorem induced_matching_colouring_proof {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, e ∈ G.edgeSet) (D : ℕ)
    (hdeg : ∀ v, (G.neighborFinset v).card ≤ D) :
    ∃ col : Sym2 V → Fin (2 * D * (D + 1) + 1), ∀ e ∈ E, ∀ f ∈ E, e ≠ f → col e = col f →
      ∀ x ∈ e, ∀ y ∈ f, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  let C := Fin (2 * D * (D + 1) + 1)
  let clos := fun x : V => insert x (G.neighborFinset x)
  let verts := fun e : Sym2 V => e.toFinset.biUnion clos
  let bad := fun e : Sym2 V => (verts e).biUnion (fun v => G.incidenceFinset v)
  have hc (x : V) : (clos x).card ≤ D + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hdeg x) _)
  have hv (e : Sym2 V) : (verts e).card ≤ 2*(D+1) := by
    apply (Finset.card_biUnion_le_card_mul _ _ _ (fun x _=>hc x)).trans
    apply Nat.mul_le_mul_right
    rw [Sym2.card_toFinset]
    split <;> omega
  have hb (e : Sym2 V) : (bad e).card ≤ 2*D*(D+1) := by
    have h := Finset.card_biUnion_le_card_mul (verts e) (fun v => G.incidenceFinset v) D (fun v _=>by
      rw [G.card_incidenceFinset_eq_degree]
      exact hdeg v)
    exact h.trans (by nlinarith [Nat.mul_le_mul_right D (hv e)])
  have hbmem (e f : Sym2 V) (hf : f ∈ G.edgeSet) (x : V) (hx : x ∈ e) (y : V) (hy : y ∈ f)
      (hxy : x=y ∨ G.Adj x y) : f∈bad e := by
    apply Finset.mem_biUnion.mpr
    refine ⟨y, Finset.mem_biUnion.mpr ⟨x, Sym2.mem_toFinset.mpr hx, ?_⟩, ?_⟩
    · rcases hxy with rfl | hxy
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset x y).mpr hxy)
    · exact G.mem_incidenceFinset.mpr ⟨hf,hy⟩
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨fun _=>0, by simp⟩
  | insert e S he ih =>
    obtain ⟨col,hcol⟩ := ih (fun f hf=>hE f (Finset.mem_insert_of_mem hf))
    let used := (S ∩ bad e).image col
    have hu : used.card < Fintype.card C := by
      have h := (Finset.card_image_le (s:=S ∩ bad e) (f:=col)).trans
        ((Finset.card_le_card (Finset.inter_subset_right : S ∩ bad e ⊆ bad e)).trans (hb e))
      simpa [C,used] using Nat.lt_succ_of_le h
    obtain ⟨c,hc⟩ : ∃ c : C, c∉used := by
      by_contra! hall
      have heq : used = Finset.univ := Finset.eq_univ_of_forall hall
      rw [heq,Finset.card_univ] at hu
      exact (lt_irrefl _) hu
    let col' := fun f => if f=e then c else col f
    have hnew (f : Sym2 V) (hf : f∈S) (hcf : c=col f) :
        ∀ x∈e,∀ y∈f,x≠y ∧ ¬G.Adj x y := by
      intro x hx y hy
      by_contra! hh
      apply hc
      apply Finset.mem_image.mpr
      refine ⟨f,Finset.mem_inter.mpr ⟨hf,hbmem e f (hE f (Finset.mem_insert_of_mem hf)) x hx y hy (by by_cases hx : x=y; exact Or.inl hx; exact Or.inr (hh hx))⟩,hcf.symm⟩
    refine ⟨col',?_⟩
    intro f hf f' hf' hff hcc x hx y hy
    by_cases hfe : f=e
    · subst f
      have hf'e : f'≠e := Ne.symm hff
      have hf'S : f'∈S := (Finset.mem_insert.mp hf').resolve_left hf'e
      exact hnew f' hf'S (by simpa [col',hf'e] using hcc) x hx y hy
    · have hfS := (Finset.mem_insert.mp hf).resolve_left hfe
      by_cases hf'e : f'=e
      · subst f'
        have hh := hnew f hfS (by simpa [col',hfe] using hcc.symm) y hy x hx
        exact ⟨Ne.symm hh.1,fun h=>hh.2 h.symm⟩
      · have hf'S := (Finset.mem_insert.mp hf').resolve_left hf'e
        exact hcol f hfS f' hf'S hff (by simpa [col',hfe,hf'e] using hcc) x hx y hy

end ChaosF.Proofs

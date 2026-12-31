module

public import RieszChaos.ProofsB.SignCore.SgwDefs
public import RieszChaos.ProofsB.SignCore.Sgw6B
public import RieszChaos.ProofsB.SignCore.Sgt1

/-! # T2. Edges against intermediate labels and joined blocks (prefix `sgt2`). -/

@[expose] public section
open scoped Classical
namespace RieszChaos.ProofsB

theorem sgt2_join_trans {V : Type*} {G : Finset (Sym2 V)} {a b c : V} (h1 : SgwJoin G a b)
    (h2 : SgwJoin G b c) : SgwJoin G a c := by
  unfold SgwJoin at *
  exact h1.trans h2

open scoped Classical in
/-- T2. Edges against intermediate labels and joined blocks. -/
theorem sgt_edges {ι L : Type} [Fintype ι] [DecidableEq ι] [Fintype L]
    (Q : Finpartition (Finset.univ : Finset ι)) (K : ℕ) (T : Finset (Sym2 (ι ⊕ L)))
    (hT : SgwForest Q K T) :
    2 * (Finset.univ.filter fun p : L => Sum.inr p ∈ sgwVerts T).card
        + ∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card ≤ 2 * T.card := by
  unfold SgwForest at hT
  obtain ⟨-, hdiag, hac, hjoin, hverts⟩ := hT
  obtain ⟨R, hR⟩ : ∃ R : ι ⊕ L → Prop, ∀ x, R x ↔
      ∃ E ∈ Q.parts, 2 ≤ E.card ∧ ∃ a ∈ E, x = Sum.inl a := ⟨_, fun x => Iff.rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ι ⊕ L → ι ⊕ L, ∀ v, ρ v = if h : ∃ x, SgwJoin T v x ∧ R x then
      @Classical.epsilon _ ⟨v⟩ (fun x => SgwJoin T v x ∧ R x) else v := ⟨_, fun v => rfl⟩
  have hρJ : ∀ v, SgwJoin T v (ρ v) := by
    intro v
    rw [hρdef v]
    split_ifs with h
    · exact (Classical.epsilon_spec h).1
    · exact SimpleGraph.Reachable.refl v
  have hρ' : ∀ v w, SgwJoin T v w → ρ v = ρ w := by
    intro v w hvw
    by_cases hv : ∃ x, SgwJoin T v x ∧ R x
    · have hw : ∃ x, SgwJoin T w x ∧ R x := by
        obtain ⟨x, hx1, hx2⟩ := hv
        exact ⟨x, sgt2_join_trans (sgw6_join_symm hvw) hx1, hx2⟩
      have hfun : (fun x => SgwJoin T v x ∧ R x) = (fun x => SgwJoin T w x ∧ R x) := by
        funext y
        apply propext
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨sgt2_join_trans (sgw6_join_symm hvw) h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨sgt2_join_trans hvw h1, h2⟩
      rw [hρdef v, hρdef w, dif_pos hv, dif_pos hw, hfun]
    · have hw : ¬ ∃ x, SgwJoin T w x ∧ R x := by
        rintro ⟨x, hx1, hx2⟩
        exact hv ⟨x, sgt2_join_trans hvw hx1, hx2⟩
      rw [hρdef v, hρdef w, dif_neg hv, dif_neg hw]
      by_contra hne
      obtain ⟨E, hE, hc, a, ha, hj⟩ := hverts v (sgw6_vert_of_join hne hvw)
      exact hv ⟨Sum.inl a, hj, (hR _).2 ⟨E, hE, hc, a, ha, rfl⟩⟩
  have hvroot : ∀ v ∈ sgwVerts T, ∃ a, ρ v = Sum.inl a := by
    intro v hv
    obtain ⟨E, hE, hc, a, ha, hj⟩ := hverts v hv
    have hex : ∃ x, SgwJoin T v x ∧ R x := ⟨Sum.inl a, hj, (hR _).2 ⟨E, hE, hc, a, ha, rfl⟩⟩
    rw [hρdef v, dif_pos hex]
    obtain ⟨-, -, -, a', -, h'⟩ := (hR _).1 (Classical.epsilon_spec hex).2
    exact ⟨a', h'⟩
  obtain ⟨parent, depth, hd1, hd2, hd3, hd4, hd5⟩ := sgt_root T hdiag hac ρ hρJ hρ'
  -- the blocks of big parts which are not roots
  set N : Finset ι := (Q.parts.filter (fun E => 2 ≤ E.card)).biUnion
    (fun E => E.filter (fun a => depth (Sum.inl a) ≠ 0)) with hNdef
  set Lset : Finset L := Finset.univ.filter fun p : L => Sum.inr p ∈ sgwVerts T with hLdef
  set D : Finset (ι ⊕ L) := Finset.univ.filter fun v => 0 < depth v with hDdef
  have hpart : ∀ E ∈ Q.parts.filter (fun E => 2 ≤ E.card),
      E.card ≤ 2 * (E.filter (fun a => depth (Sum.inl a) ≠ 0)).card := by
    intro E hE
    obtain ⟨hEp, hEc⟩ := Finset.mem_filter.1 hE
    have hsplit : (E.filter (fun a => depth (Sum.inl a) ≠ 0)).card +
        (E.filter (fun a => ¬ depth (Sum.inl a) ≠ 0)).card = E.card :=
      Finset.card_filter_add_card_filter_not _
    have hroot : (E.filter (fun a => ¬ depth (Sum.inl a) ≠ 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have ha' := Finset.mem_filter.1 ha
      have hb' := Finset.mem_filter.1 hb
      have hja : SgwJoin T (Sum.inl a) (Sum.inl b) := hjoin E hEp hEc a ha'.1 b hb'.1
      have ea : Sum.inl a = ρ (Sum.inl a) := (hd1 _).1 (not_not.1 ha'.2)
      have eb : Sum.inl b = ρ (Sum.inl b) := (hd1 _).1 (not_not.1 hb'.2)
      have hab : Sum.inl a = Sum.inl b := ea.trans ((hρ' _ _ hja).trans eb.symm)
      exact Sum.inl_injective hab
    omega
  have hsum : ∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card), E.card ≤ 2 * N.card := by
    have hN' : N.card = ∑ E ∈ Q.parts.filter (fun E => 2 ≤ E.card),
        (E.filter (fun a => depth (Sum.inl a) ≠ 0)).card := by
      apply Finset.card_biUnion
      intro x hx y hy hxy
      have hx' := Finset.mem_filter.1 hx
      have hy' := Finset.mem_filter.1 hy
      exact Finset.disjoint_filter_filter (Q.disjoint (Finset.mem_coe.2 hx'.1)
        (Finset.mem_coe.2 hy'.1) hxy)
    rw [hN', Finset.mul_sum]
    exact Finset.sum_le_sum hpart
  have hsub : (N.map Function.Embedding.inl) ∪ (Lset.map Function.Embedding.inr) ⊆ D := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 h
      obtain ⟨E, hE, haE⟩ := Finset.mem_biUnion.1 ha
      have hne := (Finset.mem_filter.1 haE).2
      rw [hDdef, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 h
      have hpv : Sum.inr p ∈ sgwVerts T := (Finset.mem_filter.1 hp).2
      obtain ⟨a, ha⟩ := hvroot _ hpv
      rw [hDdef, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Nat.pos_of_ne_zero fun h0 => ?_⟩
      have heq : Sum.inr p = ρ (Sum.inr p) := (hd1 (Sum.inr p)).1 h0
      rw [ha] at heq
      exact Sum.inr_ne_inl heq
  have hdisj : Disjoint (N.map Function.Embedding.inl) (Lset.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨p, -, hp⟩ := Finset.mem_map.1 hy
    exact Sum.inl_ne_inr hp.symm
  have hD : N.card + Lset.card ≤ D.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at h1
    exact h1
  have hDT : D.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun v => s(v, parent v)) ?_ ?_
    · intro v hv
      have hv' := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
      exact (hd2 v (Nat.pos_of_ne_zero (Nat.pos_iff_ne_zero.1 hv'.2))).1
    · intro v hv w hw hvw
      have hv' := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
      have hw' := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
      exact hd4 v w hv'.2 hw'.2 hvw
  omega

end RieszChaos.ProofsB

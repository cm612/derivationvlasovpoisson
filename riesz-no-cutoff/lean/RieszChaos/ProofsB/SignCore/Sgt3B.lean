module

public import RieszChaos.ProofsB.SignCore.Sgt3A

/-! # T3, acyclicity of the lifted forests (prefix `sgt3`). -/

@[expose] public section
open Finset
open scoped Classical

namespace RieszChaos.ProofsB

theorem sgt3_walk_proj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hadj : ∀ u v, G.Adj u v → H.Reachable (f u) (f v)) {u v : V} (h : G.Reachable u v) :
    H.Reachable (f u) (f v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h' _ ih => exact (hadj _ _ h').trans ih

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {lam : ι → Finset (Fin N)}

theorem sgt3_pr_diag (e : Sym2 (Fin N)) (he : e.IsDiag) : (sgtPr lam e).IsDiag := by
  induction e using Sym2.ind with
  | mk a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    exact Sym2.mk_isDiag_iff.2 rfl

/-- The main acyclicity statement: the lifts of a forest together with the seed. -/
theorem sgt3_acyc (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e')) (seed : Finset (Sym2 (Fin N)))
    (hseed : ∀ x ∈ seed, ¬ x.IsDiag ∧ ∃ e, ∀ p ∈ x, p ∈ lam e)
    (hsa : (SimpleGraph.fromEdgeSet (seed : Set (Sym2 (Fin N)))).IsAcyclic)
    {T : Finset (Sym2 (ι ⊕ SgtOut lam))} (hT : ∀ e ∈ T, ¬ e.IsDiag)
    (hTa : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (ι ⊕ SgtOut lam)))).IsAcyclic)
    (σ : T → Sym2 (Fin N)) (hgood : ∀ i, sgtPr lam (σ i) = i.1) :
    (SimpleGraph.fromEdgeSet ((Finset.univ.image σ ∪ seed : Finset (Sym2 (Fin N))) :
      Set (Sym2 (Fin N)))).IsAcyclic ∧
      Disjoint (Finset.univ.image σ) seed ∧ ∀ e ∈ Finset.univ.image σ, ¬ e.IsDiag := by
  have hTsd : ∀ e ∈ Finset.univ.image σ, ¬ e.IsDiag := by
    intro e he hde
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    have h1 := sgt3_pr_diag (lam := lam) _ hde
    rw [hgood i] at h1
    exact hT i.1 i.2 h1
  have hseedpr : ∀ x ∈ seed, (sgtPr lam x).IsDiag := by
    intro x hx
    induction x using Sym2.ind with
    | mk a b =>
      obtain ⟨-, e, he⟩ := hseed _ hx
      have ha := sgtProj_inl hd (he a (Sym2.mem_mk_left a b))
      have hb := sgtProj_inl hd (he b (Sym2.mem_mk_right a b))
      show (s(sgtProj lam a, sgtProj lam b)).IsDiag
      rw [ha, hb]
      exact Sym2.mk_isDiag_iff.2 rfl
  have hdisj : Disjoint (Finset.univ.image σ) seed := by
    rw [Finset.disjoint_left]
    intro e he hes
    have h1 := hseedpr e hes
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hgood i] at h1
    exact hT i.1 i.2 h1
  refine ⟨?_, hdisj, hTsd⟩
  -- the graph of the lifts whose projections lie in `Y ⊆ T`
  have hpair : ∀ Y : Finset (Sym2 (ι ⊕ SgtOut lam)), Y ⊆ T →
      (SimpleGraph.fromEdgeSet ((((Finset.univ.image σ).filter fun e => sgtPr lam e ∈ Y) ∪ seed :
        Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))).IsAcyclic := by
    intro Y
    induction Y using Finset.induction_on with
    | empty =>
      intro _
      simpa using hsa
    | @insert y Y hy ih =>
      intro hsub
      have hyT : y ∈ T := hsub (Finset.mem_insert_self y Y)
      have hYT : Y ⊆ T := fun z hz => hsub (Finset.mem_insert_of_mem hz)
      have hac := ih hYT
      obtain ⟨p, q, hpq⟩ : ∃ p q, σ ⟨y, hyT⟩ = s(p, q) := by
        generalize σ ⟨y, hyT⟩ = e
        induction e using Sym2.ind with
        | mk p q => exact ⟨p, q, rfl⟩
      have hpr : sgtPr lam s(p, q) = y := by
        rw [← hpq, hgood ⟨y, hyT⟩]
      have hyeq : y = s(sgtProj lam p, sgtProj lam q) := hpr.symm
      have hset : ((Finset.univ.image σ).filter fun e => sgtPr lam e ∈ insert y Y) =
          insert s(p, q) ((Finset.univ.image σ).filter fun e => sgtPr lam e ∈ Y) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨he, hy' | hY⟩
          · left
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
            have hjy : j = ⟨y, hyT⟩ := Subtype.ext ((hgood j).symm.trans hy')
            rw [hjy, hpq]
          · right
            exact ⟨he, hY⟩
        · rintro (rfl | ⟨he, hY⟩)
          · exact ⟨Finset.mem_image.2 ⟨⟨y, hyT⟩, Finset.mem_univ _, hpq⟩, Or.inl hpr⟩
          · exact ⟨he, Or.inr hY⟩
      have hG : SimpleGraph.fromEdgeSet ((((Finset.univ.image σ).filter fun e =>
          sgtPr lam e ∈ insert y Y) ∪ seed : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N))) =
          SimpleGraph.edge p q ⊔ SimpleGraph.fromEdgeSet ((((Finset.univ.image σ).filter fun e =>
          sgtPr lam e ∈ Y) ∪ seed : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N))) := by
        rw [hset, Finset.insert_union, Finset.coe_insert, Set.insert_eq,
          SimpleGraph.fromEdgeSet_union]
        rfl
      rw [hG]
      have hnr : ¬ (SimpleGraph.fromEdgeSet ((((Finset.univ.image σ).filter fun e =>
          sgtPr lam e ∈ Y) ∪ seed : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))).Reachable p q := by
        intro hr
        have hadj : ∀ u v, (SimpleGraph.fromEdgeSet ((((Finset.univ.image σ).filter fun e =>
            sgtPr lam e ∈ Y) ∪ seed : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))).Adj u v →
            (SimpleGraph.fromEdgeSet (Y : Set (Sym2 (ι ⊕ SgtOut lam)))).Reachable
              (sgtProj lam u) (sgtProj lam v) := by
          intro u v huv
          have h1 := ((SimpleGraph.fromEdgeSet_adj _).1 huv).1
          rw [Finset.mem_coe, Finset.mem_union] at h1
          rcases h1 with h1 | h1
          · rw [Finset.mem_filter] at h1
            obtain ⟨-, hY⟩ := h1
            have hne : sgtProj lam u ≠ sgtProj lam v := by
              intro heq
              apply hT _ (hYT hY)
              show (s(sgtProj lam u, sgtProj lam v)).IsDiag
              rw [heq]
              exact Sym2.mk_isDiag_iff.2 rfl
            exact ((SimpleGraph.fromEdgeSet_adj _).2 ⟨Finset.mem_coe.2 hY, hne⟩).reachable
          · obtain ⟨-, e, he⟩ := hseed _ h1
            rw [sgtProj_inl hd (he u (Sym2.mem_mk_left u v)),
              sgtProj_inl hd (he v (Sym2.mem_mk_right u v))]
        have hr' := sgt3_walk_proj (sgtProj lam) hadj hr
        have hacI : (SimpleGraph.fromEdgeSet ((insert y Y : Finset (Sym2 (ι ⊕ SgtOut lam))) :
            Set (Sym2 (ι ⊕ SgtOut lam)))).IsAcyclic :=
          SimpleGraph.IsAcyclic.anti (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.2 hsub)) hTa
        have hdec : SimpleGraph.fromEdgeSet ((insert y Y : Finset (Sym2 (ι ⊕ SgtOut lam))) :
            Set (Sym2 (ι ⊕ SgtOut lam))) =
            SimpleGraph.fromEdgeSet (Y : Set (Sym2 (ι ⊕ SgtOut lam))) ⊔
              SimpleGraph.edge (sgtProj lam p) (sgtProj lam q) := by
          rw [Finset.coe_insert, Set.insert_eq, SimpleGraph.fromEdgeSet_union, hyeq, sup_comm]
          rfl
        rw [hdec] at hacI
        rcases (SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.1 hacI).2 hr' with h | h
        · apply hT y hyT
          rw [hyeq, h]
          exact Sym2.mk_isDiag_iff.2 rfl
        · have h2 := ((SimpleGraph.fromEdgeSet_adj _).1 h).1
          rw [← hyeq] at h2
          exact hy (Finset.mem_coe.1 h2)
      rw [sup_comm]
      exact SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hnr hac
  have hfilt : (Finset.univ.image σ).filter (fun e => sgtPr lam e ∈ T) = Finset.univ.image σ :=
    Finset.filter_true_of_mem (fun e he => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      rw [hgood i]
      exact i.2)
  have hfin := hpair T subset_rfl
  rw [hfilt] at hfin
  exact hfin

end RieszChaos.ProofsB

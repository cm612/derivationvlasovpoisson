module

public import RieszChaos.ProofsB.SignCore.SgmC3Defs

/-! # The seed of the blocks is acyclic

The internal edges of disjoint blocks form a forest: the edges of a block are added one at a
time, each time joining labels which are isolated in the graph of the earlier blocks. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

variable {N : ℕ}

/-- A label which lies on no edge of `E` is reachable from no other label. -/
theorem sgmc3_iso (E : Finset (Sym2 (Fin N))) (k : Fin N) (hk : ∀ e ∈ E, k ∉ e) (v : Fin N)
    (hv : v ≠ k) : ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))).Reachable k v := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hv rfl
  | cons hadj q =>
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    exact hk _ (Finset.mem_coe.1 hadj.1) (Sym2.mem_mk_left _ _)

/-- The non-loop edges of a block, and their labels. -/
theorem sgmc3_blockEdges_mem (B : SignBlock N) (x : Sym2 (Fin N)) (hx : x ∈ sgmc3_blockEdges B)
    (p : Fin N) (hp : p ∈ x) : p ∈ B.indices := by
  classical
  cases B with
  | pair i j _ =>
    simp only [sgmc3_blockEdges, Finset.mem_singleton] at hx
    subst hx
    simp only [SignBlock.indices, Finset.mem_insert, Finset.mem_singleton]
    simpa [Sym2.mem_iff] using hp
  | triple i j k _ _ _ _ =>
    simp only [sgmc3_blockEdges, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;>
      (simp only [SignBlock.indices, Finset.mem_insert, Finset.mem_singleton]
       rw [Sym2.mem_iff] at hp
       tauto)

theorem sgmc3_blockEdges_nondiag (B : SignBlock N) (x : Sym2 (Fin N))
    (hx : x ∈ sgmc3_blockEdges B) : ¬ x.IsDiag := by
  classical
  cases B with
  | pair i j hij =>
    simp only [sgmc3_blockEdges, Finset.mem_singleton] at hx
    subst hx
    simpa [Sym2.mk_isDiag_iff] using hij
  | triple i j k hij hik _ _ =>
    simp only [sgmc3_blockEdges, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa [Sym2.mk_isDiag_iff] using hij
    · simpa [Sym2.mk_isDiag_iff] using hik

/-- The seed of a set of blocks. -/
noncomputable def sgmc3_seedOf {r : ℕ} (blocks : Fin r → SignBlock N) (S : Finset (Fin r)) :
    Finset (Sym2 (Fin N)) :=
  S.biUnion fun e => sgmc3_blockEdges (blocks e)

theorem sgmc3_seed_eq {r : ℕ} (blocks : Fin r → SignBlock N) :
    sgmc3_seed blocks = sgmc3_seedOf blocks Finset.univ := rfl

/-- Adding the edges of a block to a graph whose edges avoid its labels. -/
theorem sgmc3_block_acyclic (B : SignBlock N) (X : Finset (Sym2 (Fin N)))
    (hX : (SimpleGraph.fromEdgeSet (X : Set (Sym2 (Fin N)))).IsAcyclic)
    (hdisj : ∀ e ∈ X, ∀ p ∈ e, p ∉ B.indices) :
    (SimpleGraph.fromEdgeSet ((sgmc3_blockEdges B ∪ X : Finset (Sym2 (Fin N))) :
      Set (Sym2 (Fin N)))).IsAcyclic := by
  classical
  cases B with
  | pair i j hij =>
    have hi : ∀ e ∈ X, i ∉ e := fun e he hmem => hdisj e he i hmem (by simp [SignBlock.indices])
    have hj : ∀ e ∈ X, j ∉ e := fun e he hmem => hdisj e he j hmem (by simp [SignBlock.indices])
    have hnr : ¬ (SimpleGraph.fromEdgeSet (X : Set (Sym2 (Fin N)))).Reachable i j := fun h =>
      sgmc3_iso X j hj i hij h.symm
    have heq : (SimpleGraph.fromEdgeSet ((sgmc3_blockEdges (SignBlock.pair i j hij) ∪ X :
        Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))) =
        SimpleGraph.fromEdgeSet (X : Set (Sym2 (Fin N))) ⊔ SimpleGraph.edge i j := by
      simp only [sgmc3_blockEdges]
      rw [Finset.coe_union, SimpleGraph.fromEdgeSet_union, sup_comm]
      simp [SimpleGraph.edge, Finset.coe_singleton]
    rw [heq]
    exact (SimpleGraph.isAcyclic_add_edge_iff_of_not_reachable i j hnr).2 hX
  | triple i j k hij hik hjk Θ =>
    have hi : ∀ e ∈ X, i ∉ e := fun e he hmem => hdisj e he i hmem (by simp [SignBlock.indices])
    have hj : ∀ e ∈ X, j ∉ e := fun e he hmem => hdisj e he j hmem (by simp [SignBlock.indices])
    have hk : ∀ e ∈ X, k ∉ e := fun e he hmem => hdisj e he k hmem (by simp [SignBlock.indices])
    have hnr1 : ¬ (SimpleGraph.fromEdgeSet (X : Set (Sym2 (Fin N)))).Reachable i j := fun h =>
      sgmc3_iso X j hj i hij h.symm
    have heq1 : (SimpleGraph.fromEdgeSet (({s(i, j)} ∪ X : Finset (Sym2 (Fin N))) :
        Set (Sym2 (Fin N)))) =
        SimpleGraph.fromEdgeSet (X : Set (Sym2 (Fin N))) ⊔ SimpleGraph.edge i j := by
      rw [Finset.coe_union, SimpleGraph.fromEdgeSet_union, sup_comm]
      simp [SimpleGraph.edge, Finset.coe_singleton]
    have hA1 : (SimpleGraph.fromEdgeSet (({s(i, j)} ∪ X : Finset (Sym2 (Fin N))) :
        Set (Sym2 (Fin N)))).IsAcyclic := by
      rw [heq1]
      exact (SimpleGraph.isAcyclic_add_edge_iff_of_not_reachable i j hnr1).2 hX
    have hkX : ∀ e ∈ ({s(i, j)} ∪ X : Finset (Sym2 (Fin N))), k ∉ e := by
      intro e he
      rcases Finset.mem_union.1 he with he | he
      · rw [Finset.mem_singleton] at he
        subst he
        simp [Sym2.mem_iff, Ne.symm hik, Ne.symm hjk]
      · exact hk e he
    have hnr2 : ¬ (SimpleGraph.fromEdgeSet (({s(i, j)} ∪ X : Finset (Sym2 (Fin N))) :
        Set (Sym2 (Fin N)))).Reachable i k := fun h =>
      sgmc3_iso _ k hkX i hik h.symm
    have heq2 : (SimpleGraph.fromEdgeSet ((sgmc3_blockEdges (SignBlock.triple i j k hij hik hjk Θ)
        ∪ X : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))) =
        SimpleGraph.fromEdgeSet (({s(i, j)} ∪ X : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N))) ⊔
          SimpleGraph.edge i k := by
      have hs : sgmc3_blockEdges (SignBlock.triple i j k hij hik hjk Θ) ∪ X =
          insert s(i, k) ({s(i, j)} ∪ X) := by
        ext x
        simp only [sgmc3_blockEdges, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hs, Finset.coe_insert, Set.insert_eq, SimpleGraph.fromEdgeSet_union, sup_comm]
      rfl
    rw [heq2]
    exact (SimpleGraph.isAcyclic_add_edge_iff_of_not_reachable i k hnr2).2 hA1

/-- The seed of blocks with pairwise disjoint labels is acyclic. -/
theorem sgmc3_seedOf_acyclic {r : ℕ} (blocks : Fin r → SignBlock N)
    (hd : SignBlocksDisjoint blocks) (S : Finset (Fin r)) :
    (SimpleGraph.fromEdgeSet (sgmc3_seedOf blocks S : Set (Sym2 (Fin N)))).IsAcyclic := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [sgmc3_seedOf]
  | insert e S he ih =>
    rw [sgmc3_seedOf, Finset.biUnion_insert]
    have hdisj : ∀ f ∈ sgmc3_seedOf blocks S, ∀ p ∈ f, p ∉ (blocks e).indices := by
      intro f hf p hp
      rw [sgmc3_seedOf, Finset.mem_biUnion] at hf
      obtain ⟨e', he', hfe⟩ := hf
      have hne : e' ≠ e := fun h => he (h ▸ he')
      have hpd := sgmc3_blockEdges_mem (blocks e') f hfe p hp
      intro hpe
      exact Finset.disjoint_left.1 (hd hne) hpd hpe
    exact sgmc3_block_acyclic (blocks e) _ (by simpa [sgmc3_seedOf] using ih) hdisj

theorem sgmc3_seed_acyclic {r : ℕ} (blocks : Fin r → SignBlock N)
    (hd : SignBlocksDisjoint blocks) :
    (SimpleGraph.fromEdgeSet (sgmc3_seed blocks : Set (Sym2 (Fin N)))).IsAcyclic := by
  rw [sgmc3_seed_eq]
  exact sgmc3_seedOf_acyclic blocks hd _

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.SignCore.Sgw5A
public import RieszChaos.ProofsB.SignCore.Sgw6A
public import RieszChaos.ProofsB.SignCore.Sgw6B

/-! # G6: the product over the parts of a partition is bounded by a sum over forests
(prefix `sgw6`). -/

@[expose] public section
open Finset
open scoped Classical

namespace RieszChaos.ProofsB

/-- The union of the edge sets chosen for the blocks. -/
def sgw6U {ι V : Type*} [Fintype ι] [DecidableEq (Sym2 V)] (g : Finset ι → Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  Finset.univ.biUnion g

theorem sgw6U_mem {ι V : Type*} [Fintype ι] [DecidableEq (Sym2 V)] (g : Finset ι → Finset (Sym2 V)) (e : Sym2 V) :
    e ∈ sgw6U g ↔ ∃ F, e ∈ g F := by
  unfold sgw6U
  simp [Finset.mem_biUnion]

theorem sgw6U_sub {ι V : Type*} [Fintype ι] [DecidableEq (Sym2 V)] (g : Finset ι → Finset (Sym2 V)) (F : Finset ι) :
    g F ⊆ sgw6U g :=
  fun _ he => (sgw6U_mem g _).2 ⟨F, he⟩

theorem sgw6_empty_of_small {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L] {m : ℕ}
    {F : Finset ι} {G : Finset (Sym2 (ι ⊕ L))} (hF : F.card ≤ 1) (hG : G ∈ sgw5T m F) :
    G = ∅ := by
  unfold sgw5T at hG
  rw [if_pos hF, Finset.mem_singleton] at hG
  exact hG

theorem sgw6_big_of_mem {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L] {m : ℕ}
    {F : Finset ι} {G : Finset (Sym2 (ι ⊕ L))} (hF : 2 ≤ F.card) (hG : G ∈ sgw5T m F) :
    G.card ≤ m ∧ SgwConn G ∧ F.map (Function.Embedding.inl : ι ↪ ι ⊕ L) ⊆ sgwVerts G := by
  unfold sgw5T at hG
  rw [if_neg (show ¬ F.card ≤ 1 by omega), Finset.mem_filter] at hG
  exact hG.2

/-- The facts about one choice `g` of edge sets, one for each block. -/
theorem sgw6_g_facts {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L] {m : ℕ}
    (P : Finset (Finset ι)) (g : Finset ι → Finset (Sym2 (ι ⊕ L)))
    (hg : ∀ F, g F ∈ (if F ∈ P then sgw5T m F else {∅})) (F : Finset ι) :
    ((F ∉ P ∨ F.card ≤ 1) → g F = ∅) ∧ (g F).card ≤ m ∧ (∀ e ∈ g F, ¬ e.IsDiag) ∧
      (F ∈ P → 2 ≤ F.card → SgwConn (g F) ∧
        F.map (Function.Embedding.inl : ι ↪ ι ⊕ L) ⊆ sgwVerts (g F)) := by
  have h := hg F
  by_cases hP : F ∈ P
  · rw [if_pos hP] at h
    by_cases hc : F.card ≤ 1
    · have h0 := sgw6_empty_of_small hc h
      refine ⟨fun _ => h0, by rw [h0]; simp, fun e he => by rw [h0] at he; simp at he,
        fun _ h2 => absurd h2 (by omega)⟩
    · obtain ⟨h1, h2, h3⟩ := sgw6_big_of_mem (show 2 ≤ F.card by omega) h
      refine ⟨fun hh => ?_, h1, fun e he => ?_, fun _ _ => ⟨h2, h3⟩⟩
      · rcases hh with hh | hh
        · exact absurd hP hh
        · exact absurd hh hc
      · unfold SgwConn at h2
        exact h2.1 e he
  · rw [if_neg hP, Finset.mem_singleton] at h
    refine ⟨fun _ => h, by rw [h]; simp, fun e he => by rw [h] at he; simp at he,
      fun hh _ => absurd hh hP⟩

open scoped Classical in
/-- G6. The product over the parts of a partition is bounded by a sum over forests. -/
theorem sgw_forest (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) : ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {L : Type} [Fintype L] {ω : Sym2 (ι ⊕ L) → ℝ}, (∀ e, 0 ≤ ω e ∧ ω e ≤ 1) →
      ∀ Q : Finpartition (Finset.univ : Finset ι),
        ∏ E ∈ Q.parts, sgwBlock ω m E ≤
          C * ∑ T : Finset (Sym2 (ι ⊕ L)), if SgwForest Q K T then ∏ e ∈ T, ω e else 0 := by
  refine ⟨Fintype.card (Finset ι) * m,
    ((2 ^ ((2 * (Fintype.card (Finset ι) * m)) ^ 2 * Fintype.card (Finset ι)) : ℕ) : ℝ),
    by positivity, ?_⟩
  intro L _ ω hω Q
  set K := Fintype.card (Finset ι) * m with hK
  set N := Fintype.card (Finset ι) with hN
  have hwb : ∀ E ∈ Q.parts, sgwBlock ω m E = ∑ G ∈ sgw5T m E, ∏ e ∈ G, ω e :=
    fun E _ => sgw5_block_eq ω m E
  have hexp := sgw5_expand ω Q.parts (sgw5T m) (sgwBlock ω m) hwb
  set X : Finset (Finset ι → Finset (Sym2 (ι ⊕ L))) :=
    Fintype.piFinset (fun F : Finset ι => if F ∈ Q.parts then sgw5T (L := L) m F
      else ({∅} : Finset (Finset (Sym2 (ι ⊕ L))))) with hX
  have hfact : ∀ g ∈ X, ∀ F : Finset ι,
      ((F ∉ Q.parts ∨ F.card ≤ 1) → g F = ∅) ∧ (g F).card ≤ m ∧ (∀ e ∈ g F, ¬ e.IsDiag) ∧
        (F ∈ Q.parts → 2 ≤ F.card → SgwConn (g F) ∧
          F.map (Function.Embedding.inl : ι ↪ ι ⊕ L) ⊆ sgwVerts (g F)) := fun g hg F =>
    sgw6_g_facts Q.parts g (fun F => Fintype.mem_piFinset.1 hg F) F
  have hcardU : ∀ g ∈ X, (sgw6U g).card ≤ K := by
    intro g hg
    unfold sgw6U
    exact sgw5_card_biUnion m g (fun F => ((hfact g hg F).2.1))
  have hnd : ∀ g ∈ X, ∀ e ∈ sgw6U g, ¬ e.IsDiag := by
    intro g hg e he
    obtain ⟨F, hF⟩ := (sgw6U_mem g e).1 he
    exact (hfact g hg F).2.2.1 e hF
  have hjU : ∀ g ∈ X, ∀ F ∈ Q.parts, 2 ≤ F.card → ∀ a ∈ F, ∀ b ∈ F,
      SgwJoin (sgw6U g) (.inl a) (.inl b) := by
    intro g hg F hF hcard a ha b hb
    obtain ⟨hc, hv⟩ := (hfact g hg F).2.2.2 hF hcard
    have hva : (Function.Embedding.inl a : ι ⊕ _) ∈ sgwVerts (g F) :=
      hv (Finset.mem_map_of_mem _ ha)
    have hvb : (Function.Embedding.inl b : ι ⊕ _) ∈ sgwVerts (g F) :=
      hv (Finset.mem_map_of_mem _ hb)
    have hJ : SgwJoin (g F) (.inl a) (.inl b) := by
      unfold SgwConn at hc
      exact hc.2 _ hva _ hvb
    exact sgw5_join_mono (g F) (sgw6U g) (sgw6U_sub g F) hJ
  have hforest : ∀ G : Finset (Sym2 (ι ⊕ L)), ∃ T ⊆ G,
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (ι ⊕ L)))).IsAcyclic ∧
        ∀ a b : ι ⊕ L, SgwJoin T a b ↔ SgwJoin G a b :=
    fun G => sgw6_exists_forest G
  choose Tf hTsub hTac hTjoin using hforest
  have hforestT : ∀ g ∈ X, SgwForest Q K (Tf (sgw6U g)) := by
    intro g hg
    unfold SgwForest
    refine ⟨le_trans (Finset.card_le_card (hTsub _)) (hcardU g hg), ?_, hTac _, ?_, ?_⟩
    · intro e he
      exact hnd g hg e (hTsub _ he)
    · intro E hE hcard a ha b hb
      exact (hTjoin _ _ _).2 (hjU g hg E hE hcard a ha b hb)
    · intro v hv
      obtain ⟨e, he, hve⟩ := (sgw5_mem_verts _ v).1 hv
      obtain ⟨F, hF⟩ := (sgw6U_mem g e).1 (hTsub _ he)
      have hFP : F ∈ Q.parts ∧ 2 ≤ F.card := by
        by_contra hcon
        have hor : F ∉ Q.parts ∨ F.card ≤ 1 := by
          by_cases h1 : F ∈ Q.parts
          · right
            by_contra h2
            exact hcon ⟨h1, by omega⟩
          · left
            exact h1
        have h0 := (hfact g hg F).1 hor
        rw [h0] at hF
        simp at hF
      obtain ⟨hFP, hFc⟩ := hFP
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < F.card)
      obtain ⟨hc, hv'⟩ := (hfact g hg F).2.2.2 hFP hFc
      have hvg : v ∈ sgwVerts (g F) := (sgw5_mem_verts _ v).2 ⟨e, hF, hve⟩
      have hJ : SgwJoin (g F) v (.inl a) := by
        unfold SgwConn at hc
        exact hc.2 _ hvg _ (hv' (Finset.mem_map_of_mem _ ha))
      have hJU : SgwJoin (sgw6U g) v (.inl a) := sgw5_join_mono (g F) (sgw6U g) (sgw6U_sub g F) hJ
      exact ⟨F, hFP, hFc, a, ha, (hTjoin _ _ _).2 hJU⟩
  have hab : ∀ g ∈ X, (∏ F, ∏ e ∈ g F, ω e) ≤ ∏ e ∈ Tf (sgw6U g), ω e := by
    intro g hg
    have h1 : ∏ F, ∏ e ∈ g F, ω e ≤ ∏ e ∈ sgw6U g, ω e :=
      sgw5_prod_biUnion_le ω (fun e => (hω e).1) (fun e => (hω e).2) Finset.univ g
    exact h1.trans (sgw6_prod_le_of_subset hω (hTsub _))
  have hut : ∀ g ∈ X, Tf (sgw6U g) ∈ Finset.univ.filter (fun T => SgwForest Q K T) :=
    fun g hg => Finset.mem_filter.2 ⟨Finset.mem_univ _, hforestT g hg⟩
  have hb : ∀ T : Finset (Sym2 (ι ⊕ L)), 0 ≤ ∏ e ∈ T, ω e :=
    fun T => Finset.prod_nonneg fun e _ => (hω e).1
  have hfib : ∀ T ∈ Finset.univ.filter (fun T => SgwForest Q K T),
      (X.filter (fun g => Tf (sgw6U g) = T)).card ≤ 2 ^ ((2 * K) ^ 2 * N) := by
    intro T hT
    have hTK : T.card ≤ K := by
      have hTF := (Finset.mem_filter.1 hT).2
      unfold SgwForest at hTF
      exact hTF.1
    have hsub : X.filter (fun g => Tf (sgw6U g) = T) ⊆
        Fintype.piFinset (fun _ : Finset ι => (sgw6S T).powerset) := by
      intro g hg
      obtain ⟨hgX, hTg⟩ := Finset.mem_filter.1 hg
      rw [Fintype.mem_piFinset]
      intro F
      rw [Finset.mem_powerset]
      intro e he
      have hspec := hTjoin (sgw6U g)
      simp only [hTg] at hspec
      exact sgw6_edge_mem_S hspec (sgw6U_sub g F he) (hnd g hgX e (sgw6U_sub g F he))
    calc (X.filter (fun g => Tf (sgw6U g) = T)).card
        ≤ (Fintype.piFinset (fun _ : Finset ι => (sgw6S T).powerset)).card :=
          Finset.card_le_card hsub
      _ = ∏ _F : Finset ι, (sgw6S T).powerset.card := Fintype.card_piFinset _
      _ = (2 ^ (sgw6S T).card) ^ N := by simp [Finset.card_powerset, hN]
      _ ≤ (2 ^ ((2 * K) ^ 2)) ^ N :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num)
            ((sgw6_card_S T).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hTK) 2))) _
      _ = 2 ^ ((2 * K) ^ 2 * N) := by rw [← pow_mul]
  calc ∏ E ∈ Q.parts, sgwBlock ω m E = ∑ g ∈ X, ∏ F, ∏ e ∈ g F, ω e := hexp
    _ ≤ ((2 ^ ((2 * K) ^ 2 * N) : ℕ) : ℝ) *
          ∑ T ∈ Finset.univ.filter (fun T => SgwForest Q K T), ∏ e ∈ T, ω e :=
        sgw6_sum_le_of_fiber X _ (fun g => Tf (sgw6U g)) (fun g => ∏ F, ∏ e ∈ g F, ω e)
          (fun T => ∏ e ∈ T, ω e) _ hb hab hut hfib
    _ = ((2 ^ ((2 * K) ^ 2 * N) : ℕ) : ℝ) *
          ∑ T : Finset (Sym2 (ι ⊕ L)), if SgwForest Q K T then ∏ e ∈ T, ω e else 0 := by
        rw [Finset.sum_filter]

end RieszChaos.ProofsB

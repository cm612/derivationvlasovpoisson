module

public import RieszChaos.ProofsB.SignCore.Sgw5A

/-! # G5, combinatorics of the hull (prefix `sgw5`). -/

@[expose] public section
open Finset
open scoped Classical

namespace RieszChaos.ProofsB

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L]

theorem sgw5_mem_T_small {m : ℕ} {F : Finset ι} {G : Finset (Sym2 (ι ⊕ L))}
    (h : F.card ≤ 1) (hG : G ∈ sgw5T (L := L) m F) : G = ∅ := by
  unfold sgw5T at hG
  rw [if_pos h] at hG
  simpa using hG

theorem sgw5_mem_T_big {m : ℕ} {F : Finset ι} {G : Finset (Sym2 (ι ⊕ L))}
    (h : 2 ≤ F.card) (hG : G ∈ sgw5T (L := L) m F) :
    G.card ≤ m ∧ SgwConn G ∧ F.map (Function.Embedding.inl : ι ↪ ι ⊕ L) ⊆ sgwVerts G := by
  unfold sgw5T at hG
  rw [if_neg (by omega), Finset.mem_filter] at hG
  exact ⟨hG.2.1, hG.2.2.1, hG.2.2.2⟩

theorem sgw5_verts_mono {V : Type*} [Fintype V] {G H : Finset (Sym2 V)} (h : G ⊆ H) :
    sgwVerts G ⊆ sgwVerts H := by
  intro v hv
  rw [sgw5_mem_verts] at hv ⊢
  obtain ⟨e, he, hve⟩ := hv
  exact ⟨e, h he, hve⟩

theorem sgw5_piece_join {G : Finset (Sym2 (ι ⊕ L))} {F : Finset ι} (hc : SgwConn G)
    (hF : F.map (Function.Embedding.inl : ι ↪ ι ⊕ L) ⊆ sgwVerts G) {z : ι} (hz : z ∈ F)
    {v : ι ⊕ L} (hv : v ∈ sgwVerts G) : SgwJoin G v (Sum.inl z) := by
  have hzv : (Sum.inl z : ι ⊕ L) ∈ sgwVerts G := hF (Finset.mem_map_of_mem _ hz)
  exact hc.2 v hv _ hzv

theorem sgw5_g_card {m : ℕ} (𝓕 : Finset (Finset ι)) (g : Finset ι → Finset (Sym2 (ι ⊕ L)))
    (hg : g ∈ Fintype.piFinset (fun F => if F ∈ 𝓕 then sgw5T (L := L) m F else {∅})) :
    (Finset.univ.biUnion g).card ≤ Fintype.card (Finset ι) * m := by
  apply sgw5_card_biUnion m g
  intro F
  have hm := Fintype.mem_piFinset.1 hg F
  split_ifs at hm with hF
  · by_cases h2 : 2 ≤ F.card
    · exact (sgw5_mem_T_big h2 hm).1
    · rw [sgw5_mem_T_small (by omega) hm]
      simp
  · rw [Finset.mem_singleton] at hm
    rw [hm]
    simp

/-- The connectivity of the union of the pieces of a cover of `E`. -/
theorem sgw5_conn {m : ℕ} (𝓕 : Finset (Finset ι)) (g : Finset ι → Finset (Sym2 (ι ⊕ L)))
    (hg : g ∈ Fintype.piFinset (fun F => if F ∈ 𝓕 then sgw5T (L := L) m F else {∅}))
    (hcond : SgqConn 𝓕) (E : Finset ι) (hE : 2 ≤ E.card) (hcov : E ⊆ 𝓕.sup id) :
    SgwConn (Finset.univ.biUnion g) ∧
      E.map (Function.Embedding.inl : ι ↪ ι ⊕ L) ⊆ sgwVerts (Finset.univ.biUnion g) := by
  have hmem : ∀ F, g F ∈ (if F ∈ 𝓕 then sgw5T (L := L) m F else {∅}) :=
    fun F => Fintype.mem_piFinset.1 hg F
  have hgF : ∀ F, g F ⊆ Finset.univ.biUnion g :=
    fun F => Finset.subset_biUnion_of_mem g (Finset.mem_univ F)
  -- the pieces of the big members
  have hpc : ∀ F ∈ 𝓕, 2 ≤ F.card → SgwConn (g F) ∧ (g F).card ≤ m ∧
      F.map (Function.Embedding.inl : ι ↪ ι ⊕ L) ⊆ sgwVerts (g F) := by
    intro F hF h2
    have hm := hmem F
    rw [if_pos hF] at hm
    exact ⟨(sgw5_mem_T_big h2 hm).2.1, (sgw5_mem_T_big h2 hm).1, (sgw5_mem_T_big h2 hm).2.2⟩
  -- every edge of the union lies in a big piece
  have hedge : ∀ e ∈ Finset.univ.biUnion g, ∃ F ∈ 𝓕, 2 ≤ F.card ∧ e ∈ g F := by
    intro e he
    obtain ⟨F, -, heF⟩ := Finset.mem_biUnion.1 he
    have hm := hmem F
    by_cases hF : F ∈ 𝓕
    · rw [if_pos hF] at hm
      by_cases h2 : 2 ≤ F.card
      · exact ⟨F, hF, h2, heF⟩
      · have h0 := sgw5_mem_T_small (by omega) hm
        rw [h0] at heF
        simp at heF
    · rw [if_neg hF, Finset.mem_singleton] at hm
      rw [hm] at heF
      simp at heF
  -- two points of a member are equal or joined in the union
  have hpair : ∀ F ∈ 𝓕, ∀ z ∈ F, ∀ x ∈ F,
      z = x ∨ SgwJoin (Finset.univ.biUnion g) (Sum.inl z) (Sum.inl x) := by
    intro F hF z hz x hx
    by_cases h2 : 2 ≤ F.card
    · right
      obtain ⟨hc, -, hsub⟩ := hpc F hF h2
      have j : SgwJoin (g F) (Sum.inl z) (Sum.inl x) :=
        sgw5_piece_join hc hsub hx (hsub (Finset.mem_map_of_mem _ hz))
      exact sgw5_join_mono (g F) _ (hgF F) j
    · left
      exact Finset.card_le_one.1 (by omega) z hz x hx
  obtain ⟨x0, hx0⟩ : E.Nonempty := Finset.card_pos.1 (by omega)
  -- all members are joined to `inl x0`
  have hgood : ∀ F ∈ 𝓕, ∀ z ∈ F, SgwJoin (Finset.univ.biUnion g) (Sum.inl z) (Sum.inl x0) := by
    set 𝓖 := 𝓕.filter (fun F => ∀ z ∈ F, SgwJoin (Finset.univ.biUnion g) (Sum.inl z) (Sum.inl x0))
      with h𝓖
    have hsub : 𝓖 ⊆ 𝓕 := Finset.filter_subset _ _
    have hne : 𝓖.Nonempty := by
      obtain ⟨F0, hF0, hx0F⟩ := Finset.mem_sup.1 (hcov hx0)
      refine ⟨F0, Finset.mem_filter.2 ⟨hF0, fun z hz => ?_⟩⟩
      rcases hpair F0 hF0 z hz x0 hx0F with h | h
      · rw [h]
        exact sgw5_join_refl _ _
      · exact h
    have hall : 𝓖 = 𝓕 := by
      by_contra hne2
      obtain ⟨x, hxI⟩ := hcond 𝓖 hsub hne hne2
      obtain ⟨hxG, hxN⟩ := Finset.mem_inter.1 hxI
      obtain ⟨F, hFG, hxF⟩ := Finset.mem_sup.1 hxG
      obtain ⟨F', hF'N, hxF'⟩ := Finset.mem_sup.1 hxN
      rw [Finset.mem_sdiff] at hF'N
      have hFgood := (Finset.mem_filter.1 hFG).2
      have hnot : ¬ ∀ z ∈ F', SgwJoin (Finset.univ.biUnion g) (Sum.inl z) (Sum.inl x0) :=
        fun h => hF'N.2 (Finset.mem_filter.2 ⟨hF'N.1, h⟩)
      apply hnot
      intro z hz
      rcases hpair F' hF'N.1 z hz x hxF' with h | h
      · rw [h]
        exact hFgood x hxF
      · exact sgw5_join_trans h (hFgood x hxF)
    intro F hF z hz
    have hF2 : F ∈ 𝓖 := by
      rw [hall]
      exact hF
    exact (Finset.mem_filter.1 hF2).2 z hz
  -- every vertex of the union is joined to `inl x0`
  have hvert : ∀ v ∈ sgwVerts (Finset.univ.biUnion g),
      SgwJoin (Finset.univ.biUnion g) v (Sum.inl x0) := by
    intro v hv
    obtain ⟨e, heU, hve⟩ := (sgw5_mem_verts _ v).1 hv
    obtain ⟨F, hF, h2, heF⟩ := hedge e heU
    obtain ⟨hc, -, hsub⟩ := hpc F hF h2
    obtain ⟨z, hz⟩ : F.Nonempty := Finset.card_pos.1 (by omega)
    have hvF : v ∈ sgwVerts (g F) := (sgw5_mem_verts _ v).2 ⟨e, heF, hve⟩
    have j1 : SgwJoin (g F) v (Sum.inl z) := sgw5_piece_join hc hsub hz hvF
    exact sgw5_join_trans (sgw5_join_mono (g F) _ (hgF F) j1) (hgood F hF z hz)
  have hconnU : SgwConn (Finset.univ.biUnion g) := by
    refine ⟨?_, fun a ha b hb => sgw5_join_trans (hvert a ha) (sgw5_join_symm (hvert b hb))⟩
    intro e he
    obtain ⟨F, hF, h2, heF⟩ := hedge e he
    obtain ⟨hc, -, -⟩ := hpc F hF h2
    exact hc.1 e heF
  refine ⟨hconnU, ?_⟩
  intro w hw
  obtain ⟨x, hxE, rfl⟩ := Finset.mem_map.1 hw
  obtain ⟨F, hF, hxF⟩ := Finset.mem_sup.1 (hcov hxE)
  by_cases h2 : 2 ≤ F.card
  · obtain ⟨-, -, hsub⟩ := hpc F hF h2
    exact sgw5_verts_mono (hgF F) (hsub (Finset.mem_map_of_mem _ hxF))
  · have hF1 : F.card ≤ 1 := by omega
    have hFx : F = {x} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hxF, fun y hy => Finset.card_le_one.1 hF1 y hy x hxF⟩
    have hne2 : ({F} : Finset (Finset ι)) ≠ 𝓕 := by
      intro heq
      have hsub1 : E ⊆ {x} := by
        intro y hy
        obtain ⟨G, hG, hyG⟩ := Finset.mem_sup.1 (hcov hy)
        rw [← heq, Finset.mem_singleton] at hG
        rw [hG, hFx] at hyG
        simpa using hyG
      have := Finset.card_le_card hsub1
      simp at this
      omega
    obtain ⟨y, hyI⟩ := hcond {F} (Finset.singleton_subset_iff.2 hF) (Finset.singleton_nonempty F) hne2
    obtain ⟨hy1, hy2⟩ := Finset.mem_inter.1 hyI
    rw [Finset.sup_singleton] at hy1
    have hyx : y = x := by
      rw [hFx] at hy1
      simpa using hy1
    obtain ⟨F', hF'm, hyF'⟩ := Finset.mem_sup.1 hy2
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hF'm
    have hF'x : x ∈ F' := by
      rw [← hyx]
      exact hyF'
    have h2' : 2 ≤ F'.card := by
      by_contra hc
      apply hF'm.2
      have h1 : F'.card ≤ 1 := by omega
      rw [hFx]
      exact Finset.eq_singleton_iff_unique_mem.2 ⟨hF'x, fun z hz => Finset.card_le_one.1 h1 z hz x hF'x⟩
    obtain ⟨-, -, hsub'⟩ := hpc F' hF'm.1 h2'
    exact sgw5_verts_mono (hgF F') (hsub' (Finset.mem_map_of_mem _ hF'x))

/-- The validity of a pair: a cover of `E` by connected families with the expansion `g`. -/
def sgw5Valid {L : Type*} [Fintype L] (m : ℕ) (E : Finset ι)
    (p : Finset (Finset ι) × (Finset ι → Finset (Sym2 (ι ⊕ L)))) : Prop :=
  (SgqConn p.1 ∧ E ⊆ p.1.sup id) ∧
    p.2 ∈ Fintype.piFinset (fun F => if F ∈ p.1 then sgw5T (L := L) m F else {∅})

theorem sgw5_valid_props {m : ℕ} {E : Finset ι} (hE : 2 ≤ E.card) {K : ℕ}
    (hK : Fintype.card (Finset ι) * m ≤ K)
    {p : Finset (Finset ι) × (Finset ι → Finset (Sym2 (ι ⊕ L)))} (hp : sgw5Valid (L := L) m E p) :
    (Finset.univ.biUnion p.2).card ≤ K ∧ SgwConn (Finset.univ.biUnion p.2) ∧
      E.map (Function.Embedding.inl : ι ↪ ι ⊕ L) ⊆ sgwVerts (Finset.univ.biUnion p.2) := by
  obtain ⟨⟨hc, hcov⟩, hg⟩ := hp
  obtain ⟨h1, h2⟩ := sgw5_conn p.1 p.2 hg hc E hE hcov
  exact ⟨(sgw5_g_card p.1 p.2 hg).trans hK, h1, h2⟩

theorem sgw5_count (m K : ℕ) (E : Finset ι) (G : Finset (Sym2 (ι ⊕ L))) (hG : G.card ≤ K) :
    (Finset.univ.filter fun p : Finset (Finset ι) × (Finset ι → Finset (Sym2 (ι ⊕ L))) =>
        sgw5Valid (L := L) m E p ∧ Finset.univ.biUnion p.2 = G).card ≤
      2 ^ Fintype.card (Finset ι) * (2 ^ K) ^ Fintype.card (Finset ι) := by
  calc _ ≤ (Finset.univ ×ˢ Fintype.piFinset (fun _ : Finset ι => G.powerset)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_product, Fintype.mem_piFinset]
        refine ⟨Finset.mem_univ _, fun F => ?_⟩
        rw [Finset.mem_powerset, ← hp.2]
        exact Finset.subset_biUnion_of_mem p.2 (Finset.mem_univ F)
    _ ≤ 2 ^ Fintype.card (Finset ι) * (2 ^ K) ^ Fintype.card (Finset ι) := by
        rw [Finset.card_product, Fintype.card_piFinset]
        simp only [Finset.card_powerset, Finset.prod_const, Finset.card_univ, Fintype.card_finset]
        apply Nat.mul_le_mul le_rfl
        apply Nat.pow_le_pow_left
        exact Nat.pow_le_pow_right (by norm_num) hG

end RieszChaos.ProofsB

module

public import ChaosF.Section7.SignedDefs
public import ChaosF.Section7.Proofs.SignedColourPack

/-! # Marker matchings, deterministic part (A)

From a coarse list `S` (`Coarse` with bound `Λ ≤ D`), the contributing pairs of the marker
(`i < j` in `S`, a coarse visit `Cand` in `[t₁,t₂]`, and a witness `k` with `MarkEnc`) are coloured
so that each colour class is a family of disjoint pairs, pairwise non-adjacent in the coarse graph,
with distinct witnesses not equal to endpoints of other pairs of the class. The colouring uses the
conflict graph "same coarse component", whose degree is at most `Λ`.
The counts `count` and `other` of `MarkMatch` are not part of this step. -/

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory S6 ChaosF.Proofs

variable {N : ℕ}

/-- The contributing pairs of the marker on the list `S`. -/
noncomputable def mkr_pairs (F : Pred) (s A h' t₁ t₂ : ℝ) (Zh : Config N) (S : Finset (Fin N)) :
    Finset (Fin N × Fin N) := by
  classical
  exact (S ×ˢ S).filter fun p => p.1 < p.2 ∧ F.Cand s Zh A (Icc t₁ t₂) p.1 p.2 ∧
    ∃ k, k ≠ p.1 ∧ k ≠ p.2 ∧ (MarkEnc F s Zh h' p.1 k ∨ MarkEnc F s Zh h' p.2 k)

theorem mem_mkr_pairs {F : Pred} {s A h' t₁ t₂ : ℝ} {Zh : Config N} {S : Finset (Fin N)}
    {p : Fin N × Fin N} :
    p ∈ mkr_pairs F s A h' t₁ t₂ Zh S ↔ (p.1 ∈ S ∧ p.2 ∈ S) ∧ p.1 < p.2 ∧
      F.Cand s Zh A (Icc t₁ t₂) p.1 p.2 ∧
      ∃ k, k ≠ p.1 ∧ k ≠ p.2 ∧ (MarkEnc F s Zh h' p.1 k ∨ MarkEnc F s Zh h' p.2 k) := by
  unfold mkr_pairs
  simp only [Finset.mem_filter, Finset.mem_product, and_assoc]

/-- A witness of the pair `i j`: some `k ≠ i, j` with an encounter of `k` with `i` or `j`. -/
noncomputable def mkr_wit (F : Pred) (s h' : ℝ) (Zh : Config N) (i j : Fin N) : Fin N := by
  classical
  exact if h : ∃ k, k ≠ i ∧ k ≠ j ∧ (MarkEnc F s Zh h' i k ∨ MarkEnc F s Zh h' j k) then
    Classical.choose h else i

theorem mkr_wit_spec {F : Pred} {s h' : ℝ} {Zh : Config N} {i j : Fin N}
    (h : ∃ k, k ≠ i ∧ k ≠ j ∧ (MarkEnc F s Zh h' i k ∨ MarkEnc F s Zh h' j k)) :
    mkr_wit F s h' Zh i j ≠ i ∧ mkr_wit F s h' Zh i j ≠ j ∧
      (MarkEnc F s Zh h' i (mkr_wit F s h' Zh i j) ∨ MarkEnc F s Zh h' j (mkr_wit F s h' Zh i j)) := by
  unfold mkr_wit
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- The coarse conflict graph: two distinct vertices of the list are adjacent when they lie in the
same coarse component. -/
noncomputable def mkr_comp (F : Pred) (s A : ℝ) (Zh : Config N) (S : Finset (Fin N)) :
    SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun x y => x ∈ S ∧ y ∈ S ∧ (F.cgraph s Zh A).Reachable x y

theorem mkr_comp_adj_iff {F : Pred} {s A : ℝ} {Zh : Config N} {S : Finset (Fin N)} {x y : Fin N} :
    (mkr_comp F s A Zh S).Adj x y ↔ x ≠ y ∧ x ∈ S ∧ y ∈ S ∧ (F.cgraph s Zh A).Reachable x y := by
  unfold mkr_comp
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨hx, hy, hr⟩ | ⟨hy, hx, hr⟩⟩
    · exact ⟨hne, hx, hy, hr⟩
    · exact ⟨hne, hx, hy, hr.symm⟩
  · rintro ⟨hne, hx, hy, hr⟩
    exact ⟨hne, Or.inl ⟨hx, hy, hr⟩⟩

theorem mkr_comp_degree {F : Pred} {s A Λ : ℝ} {Zh : Config N} {S : Finset (Fin N)}
    (hS : F.Coarse s Zh A Λ S) (D : ℕ) (hD : Λ ≤ (D : ℝ)) [DecidableRel (mkr_comp F s A Zh S).Adj]
    (v : Fin N) : ((mkr_comp F s A Zh S).neighborFinset v).card ≤ D := by
  classical
  by_cases hv : v ∈ S
  · have hsub : (mkr_comp F s A Zh S).neighborFinset v ⊆ F.ccomp s Zh A v := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset, mkr_comp_adj_iff] at hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2.2.2⟩
    exact (Finset.card_le_card hsub).trans (by exact_mod_cast (hS.comp v hv).trans hD)
  · have hno : (mkr_comp F s A Zh S).neighborFinset v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      rw [SimpleGraph.mem_neighborFinset, mkr_comp_adj_iff] at hu
      exact hv hu.2.1
    simp [hno]

theorem mkr_cgraph_adj {F : Pred} {s A : ℝ} {Zh : Config N} {J : Set ℝ} (hJ : J ⊆ Icc F.α F.θ)
    {i j : Fin N} (hc : F.Cand s Zh A J i j) : (F.cgraph s Zh A).Adj i j := by
  obtain ⟨hne, _, t, ht, hn⟩ := hc
  unfold Pred.cgraph
  rw [SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl ⟨t, hJ ht, hn⟩⟩

theorem mkr_enc_adj {F : Pred} {s A h' : ℝ} {Zh : Config N} {i k : Fin N} (hA : 7 ≤ A)
    (hik : i ≠ k) (h : MarkEnc F s Zh h' i k) : (F.cgraph s Zh A).Adj i k := by
  obtain ⟨t, ht, _, hn⟩ := h
  have h0 : 0 ≤ scRf N := by unfold scRf powScale; positivity
  unfold Pred.cgraph
  rw [SimpleGraph.fromRel_adj]
  exact ⟨hik, Or.inl ⟨t, ht, hn.trans (mul_le_mul_of_nonneg_right hA h0)⟩⟩

/-- A matching of the marker, without the counts `count` and `other` of `MarkMatch`. -/
structure MkrShape (F : Pred) (s A : ℝ) (Zh : Config N) (S : Finset (Fin N)) (t₁ t₂ h' : ℝ)
    {n : ℕ} (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N) : Prop where
  matching : IsMatching M
  mem : ∀ e, (M e).1 ∈ S ∧ (M e).2 ∈ S
  cand : ∀ e, F.Cand s Zh A (Icc t₁ t₂) (M e).1 (M e).2
  inj : Function.Injective w
  third : ∀ e d, w e ≠ (M d).1 ∧ w e ≠ (M d).2
  enc : ∀ e, MarkEnc F s Zh h' (M e).1 (w e) ∨ MarkEnc F s Zh h' (M e).2 (w e)
  nonadj : NonAdj F s A Zh M
  sep : ∀ e d, e ≠ d → ¬ (F.cgraph s Zh A).Reachable (M e).1 (M d).1

/-- **Deterministic part (A) of the matchings.** -/
theorem mkr_deterministic (F : Pred) (s A Λ t₁ t₂ h' : ℝ) (Zh : Config N) (S : Finset (Fin N))
    (hS : F.Coarse s Zh A Λ S) (hA : 7 ≤ A) (hJ : Icc t₁ t₂ ⊆ Icc F.α F.θ) (D : ℕ) (hD : Λ ≤ (D : ℝ)) :
    ∃ (n : Fin (2 * D * (D + 1) + 1) → ℕ) (M : ∀ r, Fin (n r) → Fin N × Fin N)
      (w : ∀ r, Fin (n r) → Fin N),
      (∀ r, MkrShape F s A Zh S t₁ t₂ h' (M r) (w r)) ∧
      (∀ r e, M r e ∈ mkr_pairs F s A h' t₁ t₂ Zh S) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → F.Cand s Zh A (Icc t₁ t₂) i j →
        (∃ k, k ≠ i ∧ k ≠ j ∧ (MarkEnc F s Zh h' i k ∨ MarkEnc F s Zh h' j k)) →
        ∃! p : (r : Fin (2 * D * (D + 1) + 1)) × Fin (n r),
          M p.1 p.2 = (i, j) ∨ M p.1 p.2 = (j, i) := by
  classical
  let G := mkr_comp F s A Zh S
  let E := mkr_pairs F s A h' t₁ t₂ Zh S
  let sym : Fin N × Fin N → Sym2 (Fin N) := fun p => Sym2.mk p.1 p.2
  let T := E.image sym
  have hE : ∀ p ∈ E, (p.1 ∈ S ∧ p.2 ∈ S) ∧ p.1 < p.2 ∧ F.Cand s Zh A (Icc t₁ t₂) p.1 p.2 ∧
      ∃ k, k ≠ p.1 ∧ k ≠ p.2 ∧ (MarkEnc F s Zh h' p.1 k ∨ MarkEnc F s Zh h' p.2 k) :=
    fun p hp => mem_mkr_pairs.mp hp
  have hT : ∀ p ∈ T, p ∈ G.edgeSet := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨hi, hj⟩, _, hc, _⟩ := hE q hq
    change Sym2.mk q.1 q.2 ∈ G.edgeSet
    rw [SimpleGraph.mem_edgeSet]
    exact mkr_comp_adj_iff.mpr ⟨(mkr_cgraph_adj hJ hc).ne, hi, hj,
      (mkr_cgraph_adj hJ hc).reachable⟩
  have heq : ∀ p ∈ E, ∀ q ∈ E, sym p = sym q → p = q := by
    intro p hp q hq h
    change Sym2.mk p.1 p.2 = Sym2.mk q.1 q.2 at h
    rcases Sym2.eq_iff.mp h with h | h
    · exact Prod.ext h.1 h.2
    · have h1 := (hE p hp).2.1
      have h2 := (hE q hq).2.1
      rw [h.1, h.2] at h1
      exact absurd h2 (not_lt.mpr h1.le)
  obtain ⟨d, hd⟩ := induced_matching_colouring_proof G T hT D (mkr_comp_degree hS D hD)
  obtain ⟨n, M, hM, hu⟩ := signed_pack_colours E _ (fun p => d (sym p))
  have hmemS (r : Fin (2 * D * (D + 1) + 1)) (e : Fin (n r)) :
      (M r e).1 ∈ S ∧ (M r e).2 ∈ S := (hE (M r e) (hM r e).1).1
  have hlt (r : Fin (2 * D * (D + 1) + 1)) (e : Fin (n r)) : (M r e).1 < (M r e).2 :=
    (hE (M r e) (hM r e).1).2.1
  -- the separation of the colour classes
  have hsep : ∀ r (e f : Fin (n r)), e ≠ f → ∀ x y : Fin N,
      (x = (M r e).1 ∨ x = (M r e).2) → (y = (M r f).1 ∨ y = (M r f).2) →
      x ≠ y ∧ ¬ G.Adj x y := by
    intro r e f hef x y hx hy
    have hneq : sym (M r e) ≠ sym (M r f) := by
      intro hh
      have heq' := heq (M r e) (hM r e).1 (M r f) (hM r f).1 hh
      obtain ⟨p, hp, hu'⟩ := hu (M r f) (hM r f).1
      have hp₁ := hu' ⟨r, e⟩ heq'
      have hp₂ := hu' ⟨r, f⟩ rfl
      exact hef (by cases hp₁.trans hp₂.symm; rfl)
    have hc : d (sym (M r e)) = d (sym (M r f)) := (hM r e).2.trans (hM r f).2.symm
    have h := hd _ (Finset.mem_image_of_mem sym (hM r e).1) _
      (Finset.mem_image_of_mem sym (hM r f).1) hneq hc x (Sym2.mem_iff.mpr hx : x ∈ sym (M r e)) y
      (Sym2.mem_iff.mpr hy : y ∈ sym (M r f))
    exact h
  have hendS : ∀ r (e : Fin (n r)) (x : Fin N), (x = (M r e).1 ∨ x = (M r e).2) → x ∈ S := by
    intro r e x hx
    rcases hx with rfl | rfl
    · exact (hmemS r e).1
    · exact (hmemS r e).2
  have hna' : ∀ r (e f : Fin (n r)), e ≠ f → ∀ u : Fin N, (u = (M r e).1 ∨ u = (M r e).2) →
      ∀ v : Fin N, (v = (M r f).1 ∨ v = (M r f).2) → ¬ (F.cgraph s Zh A).Adj u v := by
    intro r e f hef u hu' v hv' hadj
    exact (hsep r e f hef u v hu' hv').2
      (mkr_comp_adj_iff.mpr ⟨hadj.ne, hendS r e u hu', hendS r f v hv', hadj.reachable⟩)
  have hseps : ∀ r (e d : Fin (n r)), e ≠ d → ¬ (F.cgraph s Zh A).Reachable (M r e).1 (M r d).1 := by
    intro r e d hed hr
    have h := hsep r e d hed (M r e).1 (M r d).1 (Or.inl rfl) (Or.inl rfl)
    exact h.2 (mkr_comp_adj_iff.mpr ⟨h.1, hendS r e _ (Or.inl rfl), hendS r d _ (Or.inl rfl), hr⟩)
  have hna : ∀ r, NonAdj F s A Zh (M r) := by
    intro r e f hef u hu' v hv'
    exact hna' r e f hef u (by simpa using hu') v (by simpa using hv')
  have hmatch : ∀ r, IsMatching (M r) := by
    intro r a b hab
    cases a with
    | inl e =>
      cases b with
      | inl f =>
        by_cases he : e = f
        · exact congrArg Sum.inl he
        · exact ((hsep r e f he (M r e).1 (M r f).1 (Or.inl rfl) (Or.inl rfl)).1 hab).elim
      | inr f =>
        by_cases he : e = f
        · subst he
          exact ((ne_of_lt (hlt r e)) hab).elim
        · exact ((hsep r e f he (M r e).1 (M r f).2 (Or.inl rfl) (Or.inr rfl)).1 hab).elim
    | inr e =>
      cases b with
      | inl f =>
        by_cases he : e = f
        · subst he
          exact ((ne_of_lt (hlt r e)) hab.symm).elim
        · exact ((hsep r e f he (M r e).2 (M r f).1 (Or.inr rfl) (Or.inl rfl)).1 hab).elim
      | inr f =>
        by_cases he : e = f
        · exact congrArg Sum.inr he
        · exact ((hsep r e f he (M r e).2 (M r f).2 (Or.inr rfl) (Or.inr rfl)).1 hab).elim
  let w : ∀ r, Fin (n r) → Fin N := fun r e => mkr_wit F s h' Zh (M r e).1 (M r e).2
  have hws : ∀ r (e : Fin (n r)), w r e ≠ (M r e).1 ∧ w r e ≠ (M r e).2 ∧
      (MarkEnc F s Zh h' (M r e).1 (w r e) ∨ MarkEnc F s Zh h' (M r e).2 (w r e)) :=
    fun r e => mkr_wit_spec (hE (M r e) (hM r e).1).2.2.2
  have hwadj : ∀ r (e : Fin (n r)), ∃ x : Fin N, (x = (M r e).1 ∨ x = (M r e).2) ∧
      (F.cgraph s Zh A).Adj x (w r e) := by
    intro r e
    obtain ⟨h1, h2, h3⟩ := hws r e
    rcases h3 with h3 | h3
    · exact ⟨(M r e).1, Or.inl rfl, mkr_enc_adj hA (Ne.symm h1) h3⟩
    · exact ⟨(M r e).2, Or.inr rfl, mkr_enc_adj hA (Ne.symm h2) h3⟩
  have hthird : ∀ r (e d : Fin (n r)), e ≠ d → ∀ y : Fin N, (y = (M r d).1 ∨ y = (M r d).2) →
      w r e ≠ y := by
    intro r e d hed y hy hwy
    obtain ⟨x, hx, hadj⟩ := hwadj r e
    have hadj' : (F.cgraph s Zh A).Adj x y := by rw [hwy] at hadj; exact hadj
    exact hna' r e d hed x hx y hy hadj'
  have hthird' : ∀ r (e d : Fin (n r)), w r e ≠ (M r d).1 ∧ w r e ≠ (M r d).2 := by
    intro r e d
    by_cases hed : e = d
    · subst hed
      exact ⟨(hws r e).1, (hws r e).2.1⟩
    · exact ⟨hthird r e d hed _ (Or.inl rfl), hthird r e d hed _ (Or.inr rfl)⟩
  have hinj : ∀ r, Function.Injective (w r) := by
    intro r e f hwef
    by_contra hef
    obtain ⟨x, hx, hxadj⟩ := hwadj r e
    obtain ⟨y, hy, hyadj⟩ := hwadj r f
    have hyadj' : (F.cgraph s Zh A).Adj y (w r e) := by rw [hwef]; exact hyadj
    have hreach : (F.cgraph s Zh A).Reachable x y := hxadj.reachable.trans hyadj'.reachable.symm
    have hxy := hsep r e f hef x y hx hy
    exact hxy.2 (mkr_comp_adj_iff.mpr ⟨hxy.1, hendS r e x hx, hendS r f y hy, hreach⟩)
  refine ⟨n, M, w, fun r => ⟨hmatch r, fun e => hmemS r e,
    fun e => (hE (M r e) (hM r e).1).2.2.1, hinj r, fun e d => hthird' r e d,
    fun e => (hws r e).2.2, hna r, hseps r⟩, fun r e => (hM r e).1, ?_⟩
  intro i hi j hj hij hcand hk
  have hmem : (i, j) ∈ E := mem_mkr_pairs.mpr ⟨⟨hi, hj⟩, hij, hcand, hk⟩
  obtain ⟨p, hp, hu'⟩ := hu (i, j) hmem
  refine ⟨p, Or.inl hp, ?_⟩
  intro q hq
  apply hu'
  rcases hq with hq | hq
  · exact hq
  · have h1 := hlt q.1 q.2
    rw [hq] at h1
    exact (lt_asymm hij (show j < i from h1)).elim

end ChaosF.S7

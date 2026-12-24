module

public import ChaosF.Section3.MixedDefs

/-! # Part F, Section 3: monotonicity of the sampling tests (prefix `cc_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

lemma cc_rpow_le_of_le {x : ℝ} (hx : 1 ≤ x) {a b : ℝ} (h : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx h

lemma cc_npow_le_of_le {x : ℝ} (hx : 1 ≤ x) {a b : ℕ} (h : a ≤ b) : x ^ a ≤ x ^ b :=
  pow_le_pow_right₀ hx h

lemma cc_sc_nonneg (e : ℝ) (N : ℕ) : 0 ≤ sc e N := Real.rpow_nonneg (Nat.cast_nonneg N) e

lemma cc_sc_pos (e : ℝ) (N : ℕ) (hN : 1 ≤ N) : 0 < sc e N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) e

lemma cc_one_le (N : ℕ) (hN : 1 ≤ N) : (1 : ℝ) ≤ N := by exact_mod_cast hN

lemma cc_Ok_mono (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (hN : 1 ≤ N) {m m' : ℕ} (hm : m ≤ m') (τ : VisitTest)
    (h : τ.Ok φ t₀ N m) : τ.Ok φ t₀ N m' := by
  obtain ⟨z, hz, hp⟩ := h.path
  refine ⟨⟨z, hz.trans (cc_npow_le_of_le (cc_one_le N hN) hm), hp⟩, h.slab, h.mesh, ?_⟩
  intro x hx
  obtain ⟨h1, h2⟩ := h.poly x hx
  have hm' : (m : ℝ) ≤ m' := Nat.cast_le.mpr hm
  refine ⟨?_, ?_⟩
  · exact (cc_rpow_le_of_le (cc_one_le N hN) (by linarith)).trans h1
  · exact h2.trans (cc_npow_le_of_le (cc_one_le N hN) hm)

lemma cc_Ok_U_pos (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (hN : 1 ≤ N) {m : ℕ} (τ : VisitTest)
    (h : τ.Ok φ t₀ N m) : 0 < τ.U := by
  have := (h.poly τ.U (by simp)).1
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hN) _) this

lemma cc_Hit_mono (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) {K K' : ℝ} (hK : K ≤ K') (τ : VisitTest) (hU : 0 ≤ τ.U)
    {u : ℝ} {z : Phase} (h : τ.Hit φ t₀ K u z) : τ.Hit φ t₀ K' u z := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right hK hU)⟩

lemma cc_Hit₂_mono (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) {K K' D' : ℝ} (hK : K ≤ K') (τ τ' : VisitTest)
    (hU : 0 ≤ τ.U) (hU' : 0 ≤ τ'.U) {z z' : Phase} (h : τ.Hit₂ φ t₀ K D' τ' z z') : τ.Hit₂ φ t₀ K' D' τ' z z' := by
  obtain ⟨u, u', hd, h1, h2⟩ := h
  exact ⟨u, u', hd, cc_Hit_mono φ t₀ hK τ hU h1, cc_Hit_mono φ t₀ hK τ' hU' h2⟩

lemma cc_card_live_mono (O : Finset (Fin N)) (P Q : Fin N → Prop) (h : ∀ j, P j → Q j) :
    ((live O P).card : ℝ) ≤ ((live O Q).card : ℝ) := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, h j hj.2⟩

lemma cc_card_filter_mono (P Q : Fin N → Prop) {dP : DecidablePred P} {dQ : DecidablePred Q} (h : ∀ j, P j → Q j) :
    ((@Finset.filter (Fin N) P dP Finset.univ).card : ℝ) ≤ ((@Finset.filter (Fin N) Q dQ Finset.univ).card : ℝ) := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact h j hj

lemma cc_rpow_neg_le {N : ℕ} (hN : 1 ≤ N) {m m' : ℕ} (hm : m ≤ m') :
    (N : ℝ) ^ (-(m' : ℝ)) ≤ (N : ℝ) ^ (-(m : ℝ)) := by
  have : (m : ℝ) ≤ m' := Nat.cast_le.mpr hm
  exact cc_rpow_le_of_le (cc_one_le N hN) (by linarith)

lemma cc_U2_nonneg (e : ℝ) (N : ℕ) (l : ℕ) : 0 ≤ (2 : ℝ) ^ l * (sc e N / 2) :=
  mul_nonneg (by positivity) (div_nonneg (cc_sc_nonneg _ _) zero_le_two)

lemma cc_VisitOK_mono (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O : Finset (Fin N)) (hN : 1 ≤ N)
    {m m' : ℕ} {K K' C : ℝ} (hm : m ≤ m') (hK : K ≤ K') (h : VisitOK φ t₀ Z O m' K' C) : VisitOK φ t₀ Z O m K C := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun τ hτ => ?_, fun τ τ' hτ hτ' D' hD' => ?_⟩
  · have hτ' := cc_Ok_mono φ t₀ N hN hm τ hτ
    refine le_trans (cc_card_live_mono O _ _ fun j hj => ?_) (h1 τ hτ')
    obtain ⟨u, hu⟩ := hj
    exact ⟨u, cc_Hit_mono φ t₀ hK τ (cc_Ok_U_pos φ t₀ N hN τ hτ).le hu⟩
  · have hτ2 := cc_Ok_mono φ t₀ N hN hm τ hτ
    have hτ3 := cc_Ok_mono φ t₀ N hN hm τ' hτ'
    have hD'' : (N : ℝ) ^ (-(m' : ℝ)) ≤ D' := (cc_rpow_neg_le hN hm).trans hD'
    refine le_trans (cc_card_live_mono O _ _ fun j hj => ?_) (h2 τ τ' hτ2 hτ3 D' hD'')
    exact cc_Hit₂_mono φ t₀ hK τ τ' (cc_Ok_U_pos φ t₀ N hN τ hτ).le (cc_Ok_U_pos φ t₀ N hN τ' hτ').le hj

lemma cc_ListOK_mono (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O : Finset (Fin N)) (hN : 1 ≤ N)
    {m m' m₀ : ℕ} {K K' κ c₁ c₁' C : ℝ} (hm : m ≤ m') (hK : K ≤ K') (hc : c₁' ≤ c₁)
    (h : ListOK φ t₀ Z O m' m₀ K' κ c₁' C) : ListOK φ t₀ Z O m m₀ K κ c₁ C := by
  intro L₁ L₂ D' hL hD' hL1 hL2 hsum
  have hL' : ∀ τ ∈ L₁ ∪ L₂, τ.Ok φ t₀ N m' ∧ τ.B / τ.U ≤ D' / 8 :=
    fun τ hτ => ⟨cc_Ok_mono φ t₀ N hN hm τ (hL τ hτ).1, (hL τ hτ).2⟩
  have hD'' : (N : ℝ) ^ (-(m' : ℝ)) ≤ D' := (cc_rpow_neg_le hN hm).trans hD'
  obtain ⟨hA, hB⟩ := h L₁ L₂ D' hL' hD'' hL1 hL2 hsum
  have hU1 : ∀ τ ∈ L₁, 0 ≤ τ.U := fun τ hτ => (cc_Ok_U_pos φ t₀ N hN τ (hL τ (Finset.mem_union_left _ hτ)).1).le
  have hU2 : ∀ τ ∈ L₂, 0 ≤ τ.U := fun τ hτ => (cc_Ok_U_pos φ t₀ N hN τ (hL τ (Finset.mem_union_right _ hτ)).1).le
  refine ⟨le_trans (cc_card_live_mono O _ _ fun j hj => ?_) hA, fun hant 𝒯 hdis hT => ?_⟩
  · obtain ⟨τ, hτ, τ', hτ', hH⟩ := hj
    exact ⟨τ, hτ, τ', hτ', cc_Hit₂_mono φ t₀ hK τ τ' (hU1 τ hτ) (hU2 τ' hτ') hH⟩
  · have hant' : sc (2 * eH) N * (N : ℝ) ^ c₁' ≤ D' :=
      le_trans (mul_le_mul_of_nonneg_left (cc_rpow_le_of_le (cc_one_le N hN) hc) (cc_sc_nonneg _ _)) hant
    refine hB hant' 𝒯 hdis fun T hTm => ?_
    obtain ⟨hd, hIT, j, hj, j', hj', τ, hτ, τ', hτ', hH⟩ := hT T hTm
    exact ⟨hd, hIT, j, hj, j', hj', τ, hτ, τ', hτ', cc_Hit₂_mono φ t₀ hK τ τ' (hU1 τ hτ) (hU2 τ' hτ') hH⟩

lemma cc_ForestTube_mono (hN : 1 ≤ N) {g K K' U₂ : ℝ} {m m' : ℕ} {τ : VisitTest}
    (hm : m ≤ m') (hK : K ≤ K') (h : ForestTube N g K U₂ m τ) : ForestTube N g K' U₂ m' τ := by
  obtain ⟨z, hz, hp⟩ := h.line
  have hX : 0 ≤ theta2 N g * sc eW N / J2 N g := by
    unfold theta2 J2
    exact div_nonneg (mul_nonneg (cc_sc_nonneg _ _) (cc_sc_nonneg _ _)) (cc_sc_nonneg _ _)
  refine ⟨⟨z, hz.trans (cc_npow_le_of_le (cc_one_le N hN) hm), hp⟩, h.slab, ⟨h.width.1, h.width.2.trans ?_⟩, h.speed⟩
  exact mul_le_mul_of_nonneg_right hK hX

lemma cc_fls_mono (β : ℝ) (N : ℕ) (k g U₂ : ℝ) {Λ Λ' : ℝ} (hk : 0 ≤ k) (hU : 0 ≤ U₂) (hΛ : Λ ≤ Λ') :
    forestListSize β N k g U₂ Λ ≤ forestListSize β N k g U₂ Λ' := by
  unfold forestListSize
  apply mul_le_mul_of_nonneg_right hΛ
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg hk (sq_nonneg _)) (cc_sc_nonneg _ _)
  · exact mul_nonneg (cc_sc_nonneg _ _) (le_min zero_le_one hU)

lemma cc_Qualifies_mono (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) {Z : Config N} {g K K' : ℝ} {Lst : Finset VisitTest}
    {T : Finset (Fin N)} {v : Pos} (hK : K ≤ K') (hL : ∀ τ ∈ Lst, 0 ≤ τ.U)
    (h : Qualifies φ t₀ Z g K Lst T v) : Qualifies φ t₀ Z g K' Lst T v := by
  obtain ⟨⟨j, hj, hv⟩, j', hj', τ, hτ, u, hu⟩ := h
  refine ⟨⟨j, hj, hv.trans (mul_le_mul_of_nonneg_right hK (cc_sc_nonneg _ _))⟩, j', hj', τ, hτ, u,
    cc_Hit_mono φ t₀ hK τ (hL τ hτ) hu⟩

lemma cc_ForestOK₁_mono (φ : ℝ → ℝ → Phase → Phase) (t₀ β k : ℝ) (Z : Config N) (hN : 1 ≤ N)
    {m m' m₀ : ℕ} {K K' Λ Λ' C : ℝ} (hm : m ≤ m') (hK : K ≤ K') (hΛ : Λ ≤ Λ') (hk : 0 ≤ k)
    (h : ForestOK₁ φ t₀ β k Z m' m₀ K' Λ' C) : ForestOK₁ φ t₀ β k Z m m₀ K Λ C := by
  intro g hg hc l U₂ hU Lst hLst hcard Vs hVsc hVsn 𝒯 hdis hT
  have hU₂ : 0 ≤ U₂ := cc_U2_nonneg _ _ _
  have hpos : ∀ τ ∈ Lst, 0 ≤ τ.U := fun τ hτ => by
    have := (hLst τ hτ).speed
    rw [this]; exact hU₂
  refine h g hg hc l (hU.trans (cc_npow_le_of_le (cc_one_le N hN) hm)) Lst
    (fun τ hτ => cc_ForestTube_mono hN hm hK (hLst τ hτ)) (hcard.trans (cc_fls_mono β N k g _ hk hU₂ hΛ))
    Vs hVsc (fun v hv => (hVsn v hv).trans (cc_npow_le_of_le (cc_one_le N hN) hm)) 𝒯 hdis
    (fun T hT' => ?_)
  obtain ⟨hIT, v, hv, hQ⟩ := hT T hT'
  exact ⟨hIT, v, hv, cc_Qualifies_mono φ t₀ hK hpos hQ⟩

lemma cc_ForestLists_mono (β : ℝ) (hN : 1 ≤ N) {k : ℝ} {m m' : ℕ} {K K' Λ Λ' : ℝ} {lists : ℕ → Finset VisitTest}
    (hm : m ≤ m') (hK : K ≤ K') (hΛ : Λ ≤ Λ') (hk : 0 ≤ k) (h : ForestLists N β k m K Λ lists) :
    ForestLists N β k m' K' Λ' lists := by
  intro l
  obtain ⟨h1, h2, h3⟩ := h l
  refine ⟨fun τ hτ => cc_ForestTube_mono hN hm hK (h1 τ hτ), fun hlt => h2 ((cc_npow_le_of_le (cc_one_le N hN) hm).trans_lt hlt), ?_⟩
  exact h3.trans (cc_fls_mono β N k EStar _ hk (cc_U2_nonneg _ _ _) hΛ)

lemma cc_IsBuilt_mono (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (m₀ : ℕ) (hN : 1 ≤ N)
    {m m' : ℕ} {K K' : ℝ} {lists : ℕ → Finset VisitTest} {S R : Finset (Fin N)} {Aux : Finset Pos} {n : ℕ}
    {T : Fin n → Finset (Fin N)} (hm : m ≤ m') (hK : K ≤ K') (hpos : ∀ l, ∀ τ ∈ lists l, 0 ≤ τ.U)
    (h : IsBuilt φ t₀ Z m₀ m K lists S R Aux T) : IsBuilt φ t₀ Z m₀ m' K' lists S R Aux T where
  union := h.union
  disjoint := h.disjoint
  tree := h.tree
  aux := fun v hv => (h.aux v hv).trans (cc_npow_le_of_le (cc_one_le N hN) hm)
  parent := fun i => by
    obtain ⟨l, v, hQ, hv⟩ := h.parent i
    exact ⟨l, v, cc_Qualifies_mono φ t₀ hK (hpos l) hQ, hv⟩

lemma cc_ForestOK₂_mono (φ : ℝ → ℝ → Phase → Phase) (t₀ β k : ℝ) (Z : Config N) (m₀ : ℕ) (hN : 1 ≤ N)
    {m m' : ℕ} {K K' Λ Λ' γ : ℝ} (hm : m ≤ m') (hK : K ≤ K') (hΛ : Λ ≤ Λ') (hk : 0 ≤ k)
    (h : ForestOK₂ φ t₀ β k Z m' m₀ K' Λ' γ) : ForestOK₂ φ t₀ β k Z m m₀ K Λ γ := by
  intro lists hL S R Aux n T hB hk1 hk2
  have hpos : ∀ l, ∀ τ ∈ lists l, 0 ≤ τ.U := fun l τ hτ => by
    have := ((hL l).1 τ hτ).speed
    rw [this]; exact cc_U2_nonneg _ _ _
  exact h lists (cc_ForestLists_mono β hN hm hK hΛ hk hL)  S R Aux n T
    (cc_IsBuilt_mono φ t₀ Z m₀ hN hm hK hpos hB) hk1 hk2

lemma cc_OneListOK_mono (φ : ℝ → ℝ → Phase → Phase) (t₀ k : ℝ) (Z : Config N) (hN : 1 ≤ N)
    {m m' : ℕ} {K K' C : ℝ} (hm : m ≤ m') (hK : K ≤ K') (h : OneListOK φ t₀ k Z m' K' C) : OneListOK φ t₀ k Z m K C := by
  intro Lst hcard hOk
  have key : ∀ j, (∃ τ ∈ Lst, ∃ u, τ.Hit φ t₀ K u (Z j)) → (∃ τ ∈ Lst, ∃ u, τ.Hit φ t₀ K' u (Z j)) := by
    rintro j ⟨τ, hτ, u, hu⟩
    exact ⟨τ, hτ, u, cc_Hit_mono φ t₀ hK τ (cc_Ok_U_pos φ t₀ N hN τ (hOk τ hτ)).le hu⟩
  have hOk' : ∀ τ ∈ Lst, τ.Ok φ t₀ N m' := fun τ hτ => cc_Ok_mono φ t₀ N hN hm τ (hOk τ hτ)
  exact (cc_card_filter_mono _ _ key).trans (h Lst hcard hOk')

/-- **Monotonicity of the sampling tests** (`SampleTests` is monotone in all its parameters). -/
theorem cc_SampleTests_mono (D : Block N) (hN : 1 ≤ N) (hk : 0 ≤ D.k) {m m' m₀ : ℕ} {K K' c₁ c₁' Λ Λ' C γ : ℝ}
    {𝒦 𝒦' 𝒵 𝒵' : Finset ℝ} (hm : m ≤ m') (hK : K ≤ K') (hc : c₁' ≤ c₁) (hΛ : Λ ≤ Λ')
    (h𝒦 : ∀ x ∈ 𝒦, x ∈ 𝒦') (h𝒵 : ∀ x ∈ 𝒵, x ∈ 𝒵')
    (h : Entries.SampleTests D m' m₀ K' c₁' Λ' C γ 𝒦' 𝒵') : Entries.SampleTests D m m₀ K c₁ Λ C γ 𝒦 𝒵 where
  visits := cc_VisitOK_mono D.φ D.t₀ (D.γ 0) D.O hN hm hK h.visits
  lists := fun κ hκ => cc_ListOK_mono D.φ D.t₀ (D.γ 0) D.O hN hm hK hc (h.lists κ (h𝒦 κ hκ))
  forest₁ := cc_ForestOK₁_mono D.φ D.t₀ D.β D.k (D.γ 0) hN hm hK hΛ hk h.forest₁
  forest₂ := cc_ForestOK₂_mono D.φ D.t₀ D.β D.k (D.γ 0) m₀ hN hm hK hΛ hk h.forest₂
  restart := fun x hx l hl => cc_OneListOK_mono D.φ _ _ _ hN hm hK (h.restart x (h𝒵 x hx) l hl)

end ChaosF.Proofs

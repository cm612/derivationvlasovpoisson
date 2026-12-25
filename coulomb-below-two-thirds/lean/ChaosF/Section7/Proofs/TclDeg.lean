module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.PairCapFast

/-! # Point A: the degree bound (Job TCL)

`tcl_fine_near`: a fine pair `Fine(i,j)` (with `ypos = dz.1`) gives a coarse encounter `‖rel_{ij}(t)‖ ≤ 20 R` in `[α,θ]`.
`tcl_degree`: on a list `S ⊆ S'` with `F.Coarse _ Z 20 Λ₁ S'`, for a family of triples `(τ0,τ1,τ2)` in `S` with `Fine(τ0,τ1)`
and an encounter of `τ0, τ2` within `20R`, every label lies in at most `3 ⌈Λ₁⌉₊²` triples.
-/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

/-- A fine pair has a coarse encounter within `20 R` in `[α, θ]` (`ypos = dz.1` and `‖dz - rel‖ ≤ 2R`). -/
theorem tcl_fine_near {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf κ z : ℝ) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hκ : 0 ≤ κ)
    (hκρ : κ * scRho N ≤ scRf N) (hzρ : z ≤ scRho N) (ha1 : L.I.a ∈ Icc F.α F.θ) (hab : L.I.a ≤ L.I.b)
    (hsb : L.I.from' back ≤ L.I.b) (hbT : L.I.b ≤ L.T') (hTθ : L.T' ≤ F.θ) (i j : Fin N)
    (hf : Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j) :
    ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i j t).1‖ ≤ 20 * scRf N := by
  obtain ⟨-, -, t, ht, hy⟩ := hf
  have hR : 0 ≤ scRf N := by unfold scRf powScale; positivity
  have hrad : κ * z ≤ scRf N := (mul_le_mul_of_nonneg_left hzρ hκ).trans hκρ
  have hyt : ‖(F.dz (L.I.from' back) Z i j t).1‖ ≤ scRf N := by
    have := hy.trans hrad
    unfold ypos at this
    exact this
  have ht' : t ∈ Icc (L.I.from' back) F.θ := ⟨hsb.trans ht.1, ht.2.trans hTθ⟩
  have htα : t ∈ Icc F.α F.θ := ⟨(ha1.1.trans hab).trans ht.1, ht'.2⟩
  have herr := (cap_pred_rel_errors (L.I.from' back) Z P Bs T pad Cf cf hS i j t ht').1
  refine ⟨t, htα, ?_⟩
  have htri := norm_sub_le (F.dz (L.I.from' back) Z i j t).1 ((F.dz (L.I.from' back) Z i j t).1 - (F.rel (L.I.from' back) Z i j t).1)
  rw [sub_sub_cancel] at htri
  linarith

/-- **Degree** (point A): on a coarse list `S' ⊇ S`, every label of a family of triples `(τ0,τ1,τ2)` in `S` (with `Fine(τ0,τ1)`
and an encounter of `τ0, τ2` within `20R`) lies in at most `3 ⌈Λ₁⌉₊²` triples. -/
theorem tcl_degree {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf κ z Λ₁ : ℝ) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hκ : 0 ≤ κ)
    (hκρ : κ * scRho N ≤ scRf N) (hzρ : z ≤ scRho N) (ha1 : L.I.a ∈ Icc F.α F.θ) (hab : L.I.a ≤ L.I.b)
    (hsb : L.I.from' back ≤ L.I.b) (hbT : L.I.b ≤ L.T') (hTθ : L.T' ≤ F.θ)
    (S' : Finset (Fin N)) (hCo : F.Coarse (L.I.from' back) Z 20 Λ₁ S') (S : Finset (Fin N)) (hSS : S ⊆ S')
    (𝒮 : Finset (Fin 3 → Fin N))
    (h𝒮 : ∀ τ ∈ 𝒮, Function.Injective τ ∧ (∀ i, τ i ∈ S) ∧
      Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z (τ 0) (τ 2) t).1‖ ≤ 20 * scRf N) (v : Fin N) :
    (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 3 * ⌈Λ₁⌉₊ ^ 2 := by
  have hadj : ∀ i k : Fin N, i ≠ k → (∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i k t).1‖ ≤ 20 * scRf N) →
      (F.cgraph (L.I.from' back) Z 20).Adj i k := fun i k hne h =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl h⟩
  have hreach : ∀ τ ∈ 𝒮, (F.cgraph (L.I.from' back) Z 20).Reachable (τ 0) (τ 1) ∧
      (F.cgraph (L.I.from' back) Z 20).Reachable (τ 0) (τ 2) := by
    intro τ hτ
    obtain ⟨hinj, -, hF, henc⟩ := h𝒮 τ hτ
    have h02 : τ 0 ≠ τ 2 := fun h => absurd (@hinj 0 2 h) (by decide)
    have hne : τ 0 ≠ τ 1 := by
      have hF2 := hF
      unfold Fine at hF2
      exact hF2.1
    constructor
    · exact (hadj _ _ hne (tcl_fine_near F L back Z P Bs T pad Cf cf κ z hS hκ hκρ hzρ ha1 hab hsb hbT hTθ _ _ hF)).reachable
    · exact (hadj _ _ h02 henc).reachable
  by_cases hvS : v ∈ S
  · have hcomp : ((F.ccomp (L.I.from' back) Z 20 v).card : ℝ) ≤ Λ₁ := hCo.comp v (hSS hvS)
    obtain ⟨C, hCdef⟩ : ∃ C : Finset (Fin N), C = F.ccomp (L.I.from' back) Z 20 v := ⟨_, rfl⟩
    have hCcard : C.card ≤ ⌈Λ₁⌉₊ := by
      rw [hCdef]
      have : ((F.ccomp (L.I.from' back) Z 20 v).card : ℝ) ≤ (⌈Λ₁⌉₊ : ℝ) := hcomp.trans (Nat.le_ceil Λ₁)
      exact_mod_cast this
    have hmemC : ∀ k, (F.cgraph (L.I.from' back) Z 20).Reachable v k → k ∈ C := by
      intro k hk
      rw [hCdef]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
    have hm0 : ∀ τ ∈ 𝒮, τ 0 = v → τ 1 ∈ C ∧ τ 2 ∈ C := by
      intro τ hτ h0
      obtain ⟨r1, r2⟩ := hreach τ hτ
      rw [h0] at r1 r2
      exact ⟨hmemC _ r1, hmemC _ r2⟩
    have hm1 : ∀ τ ∈ 𝒮, τ 1 = v → τ 0 ∈ C ∧ τ 2 ∈ C := by
      intro τ hτ h1
      obtain ⟨r1, r2⟩ := hreach τ hτ
      rw [h1] at r1
      have r0 := r1.symm
      exact ⟨hmemC _ r0, hmemC _ (r0.trans r2)⟩
    have hm2 : ∀ τ ∈ 𝒮, τ 2 = v → τ 0 ∈ C ∧ τ 1 ∈ C := by
      intro τ hτ h2
      obtain ⟨r1, r2⟩ := hreach τ hτ
      rw [h2] at r2
      have r0 := r2.symm
      exact ⟨hmemC _ r0, hmemC _ (r0.trans r1)⟩
    have hD0 : (𝒮.filter fun τ => τ 0 = v).card ≤ ⌈Λ₁⌉₊ * ⌈Λ₁⌉₊ := by
      calc (𝒮.filter fun τ => τ 0 = v).card ≤ (C ×ˢ C).card :=
            Finset.card_le_card_of_injOn (fun τ => (τ 1, τ 2))
              (by
                intro τ hτ
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hτ ⊢
                exact hm0 τ hτ.1 hτ.2)
              (by
                intro τ hτ τ' hτ' h
                simp only [Finset.mem_coe, Finset.mem_filter] at hτ hτ'
                simp only [Prod.mk.injEq] at h
                funext q
                fin_cases q
                · exact hτ.2.trans hτ'.2.symm
                · exact h.1
                · exact h.2)
        _ = C.card * C.card := Finset.card_product _ _
        _ ≤ ⌈Λ₁⌉₊ * ⌈Λ₁⌉₊ := Nat.mul_le_mul hCcard hCcard
    have hD1 : (𝒮.filter fun τ => τ 1 = v).card ≤ ⌈Λ₁⌉₊ * ⌈Λ₁⌉₊ := by
      calc (𝒮.filter fun τ => τ 1 = v).card ≤ (C ×ˢ C).card :=
            Finset.card_le_card_of_injOn (fun τ => (τ 0, τ 2))
              (by
                intro τ hτ
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hτ ⊢
                exact hm1 τ hτ.1 hτ.2)
              (by
                intro τ hτ τ' hτ' h
                simp only [Finset.mem_coe, Finset.mem_filter] at hτ hτ'
                simp only [Prod.mk.injEq] at h
                funext q
                fin_cases q
                · exact h.1
                · exact hτ.2.trans hτ'.2.symm
                · exact h.2)
        _ = C.card * C.card := Finset.card_product _ _
        _ ≤ ⌈Λ₁⌉₊ * ⌈Λ₁⌉₊ := Nat.mul_le_mul hCcard hCcard
    have hD2 : (𝒮.filter fun τ => τ 2 = v).card ≤ ⌈Λ₁⌉₊ * ⌈Λ₁⌉₊ := by
      calc (𝒮.filter fun τ => τ 2 = v).card ≤ (C ×ˢ C).card :=
            Finset.card_le_card_of_injOn (fun τ => (τ 0, τ 1))
              (by
                intro τ hτ
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hτ ⊢
                exact hm2 τ hτ.1 hτ.2)
              (by
                intro τ hτ τ' hτ' h
                simp only [Finset.mem_coe, Finset.mem_filter] at hτ hτ'
                simp only [Prod.mk.injEq] at h
                funext q
                fin_cases q
                · exact h.1
                · exact h.2
                · exact hτ.2.trans hτ'.2.symm)
        _ = C.card * C.card := Finset.card_product _ _
        _ ≤ ⌈Λ₁⌉₊ * ⌈Λ₁⌉₊ := Nat.mul_le_mul hCcard hCcard
    have hsplit : (𝒮.filter fun τ => ∃ i, τ i = v) ⊆
        ((𝒮.filter fun τ => τ 0 = v) ∪ (𝒮.filter fun τ => τ 1 = v)) ∪ (𝒮.filter fun τ => τ 2 = v) := by
      intro τ hτ
      obtain ⟨hτ𝒮, i, hi⟩ := Finset.mem_filter.1 hτ
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hτ𝒮, hi⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hτ𝒮, hi⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hτ𝒮, hi⟩)
    calc (𝒮.filter fun τ => ∃ i, τ i = v).card
        ≤ (((𝒮.filter fun τ => τ 0 = v) ∪ (𝒮.filter fun τ => τ 1 = v)) ∪ (𝒮.filter fun τ => τ 2 = v)).card :=
          Finset.card_le_card hsplit
      _ ≤ ((𝒮.filter fun τ => τ 0 = v) ∪ (𝒮.filter fun τ => τ 1 = v)).card + (𝒮.filter fun τ => τ 2 = v).card :=
          Finset.card_union_le _ _
      _ ≤ (𝒮.filter fun τ => τ 0 = v).card + (𝒮.filter fun τ => τ 1 = v).card + (𝒮.filter fun τ => τ 2 = v).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 3 * ⌈Λ₁⌉₊ ^ 2 := by
          have : 3 * ⌈Λ₁⌉₊ ^ 2 = ⌈Λ₁⌉₊ * ⌈Λ₁⌉₊ + ⌈Λ₁⌉₊ * ⌈Λ₁⌉₊ + ⌈Λ₁⌉₊ * ⌈Λ₁⌉₊ := by ring
          omega
  · have hempty : (𝒮.filter fun τ => ∃ i, τ i = v) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro τ hτ
      obtain ⟨hτ𝒮, i, hi⟩ := Finset.mem_filter.1 hτ
      apply hvS
      rw [← hi]
      exact (h𝒮 τ hτ𝒮).2.1 i
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

end ChaosF.Proofs

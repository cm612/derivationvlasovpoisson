module

public import ChaosF.Section7.Proofs.StgSrcB

/-! # Source clause, part E: the blocking number of a family of quadruples (prefix `sts_`)

`sts_block` (U3): the quadruples `![e.1, e.2, kk e, ll e]` of a finite set `B` of pairs, with degree bounds on the
first two labels, the witness labels and the tube relation `V`, have conflict degree at most `4 (d₁ + d₃ + d₂ d₃)`.
`sts_block_card`: the map `e ↦ ![e.1, e.2, kk e, ll e]` is injective on `B`.
-/

@[expose] public section

namespace ChaosF.Proofs

open Finset Classical

/-- The quadruple of a pair with its two witnesses. -/
def sts_quad {N : ℕ} (kk ll : Fin N × Fin N → Fin N) (e : Fin N × Fin N) : Fin 4 → Fin N :=
  ![e.1, e.2, kk e, ll e]

/-- The quadruples hit by a fixed label `m`: at most `d₁ + d₃ + d₂ d₃` pairs. -/
theorem sts_block_key {N : ℕ} (B : Finset (Fin N × Fin N)) (kk ll : Fin N × Fin N → Fin N) (V Nb : Fin N → Fin N → Prop)
    (d₁ d₂ d₃ : ℕ)
    (hV : ∀ e ∈ B, V e.1 (kk e)) (hNb : ∀ e ∈ B, Nb (kk e) (ll e))
    (h1 : ∀ m, (B.filter fun e => e.1 = m ∨ e.2 = m).card ≤ d₁) (h2 : ∀ m, (univ.filter fun k => Nb k m).card ≤ d₂)
    (h3 : ∀ m, (B.filter fun e => V e.1 m).card ≤ d₃) (m : Fin N) :
    (B.filter fun e => ∃ a, sts_quad kk ll e a = m).card ≤ d₁ + d₃ + d₂ * d₃ := by
  have hk : ∀ k : Fin N, (B.filter fun e => kk e = k).card ≤ d₃ := by
    intro k
    refine le_trans (card_le_card fun e he => ?_) (h3 k)
    rw [mem_filter] at he ⊢
    refine ⟨he.1, ?_⟩
    have := hV e he.1
    rw [he.2] at this
    exact this
  have hsub : B.filter (fun e => ∃ a, sts_quad kk ll e a = m) ⊆
      (B.filter fun e => e.1 = m ∨ e.2 = m) ∪ (B.filter fun e => V e.1 m) ∪
        (univ.filter fun k => Nb k m).biUnion (fun k => B.filter fun e => kk e = k) := by
    intro e he
    rw [mem_filter] at he
    obtain ⟨heB, a, ha⟩ := he
    fin_cases a
    · have h0 : e.1 = m := by simpa [sts_quad] using ha
      exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨heB, Or.inl h0⟩))
    · have h0 : e.2 = m := by simpa [sts_quad] using ha
      exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨heB, Or.inr h0⟩))
    · have h0 : kk e = m := by simpa [sts_quad] using ha
      have hVm : V e.1 m := by rw [← h0]; exact hV e heB
      exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨heB, hVm⟩))
    · have h0 : ll e = m := by simpa [sts_quad] using ha
      have hNm : Nb (kk e) m := by rw [← h0]; exact hNb e heB
      exact mem_union_right _ (mem_biUnion.2 ⟨kk e, mem_filter.2 ⟨mem_univ _, hNm⟩,
        mem_filter.2 ⟨heB, rfl⟩⟩)
  have hA3 : ((univ.filter fun k => Nb k m).biUnion (fun k => B.filter fun e => kk e = k)).card ≤ d₂ * d₃ := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum fun k _ => hk k).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h2 m)
  calc (B.filter fun e => ∃ a, sts_quad kk ll e a = m).card
      ≤ ((B.filter fun e => e.1 = m ∨ e.2 = m) ∪ (B.filter fun e => V e.1 m) ∪
        (univ.filter fun k => Nb k m).biUnion (fun k => B.filter fun e => kk e = k)).card := card_le_card hsub
    _ ≤ ((B.filter fun e => e.1 = m ∨ e.2 = m) ∪ (B.filter fun e => V e.1 m)).card +
        ((univ.filter fun k => Nb k m).biUnion (fun k => B.filter fun e => kk e = k)).card := card_union_le _ _
    _ ≤ ((B.filter fun e => e.1 = m ∨ e.2 = m).card + (B.filter fun e => V e.1 m).card) +
        ((univ.filter fun k => Nb k m).biUnion (fun k => B.filter fun e => kk e = k)).card :=
          Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ (d₁ + d₃) + d₂ * d₃ := Nat.add_le_add (Nat.add_le_add (h1 m) (h3 m)) hA3
    _ = d₁ + d₃ + d₂ * d₃ := rfl

/-- **U3, blocking** (`sts_block`): every quadruple of the family conflicts with at most `4 (d₁ + d₃ + d₂ d₃)` others. -/
theorem sts_block {N : ℕ} (B : Finset (Fin N × Fin N)) (kk ll : Fin N × Fin N → Fin N) (V Nb : Fin N → Fin N → Prop)
    (d₁ d₂ d₃ : ℕ)
    (hV : ∀ e ∈ B, V e.1 (kk e)) (hNb : ∀ e ∈ B, Nb (kk e) (ll e))
    (h1 : ∀ m, (B.filter fun e => e.1 = m ∨ e.2 = m).card ≤ d₁) (h2 : ∀ m, (univ.filter fun k => Nb k m).card ≤ d₂)
    (h3 : ∀ m, (B.filter fun e => V e.1 m).card ≤ d₃) :
    ∀ τ ∈ B.image (fun e => ![e.1, e.2, kk e, ll e]),
      ((B.image fun e => ![e.1, e.2, kk e, ll e]).filter fun σ => ∃ a b, σ a = τ b).card ≤ 4 * (d₁ + d₃ + d₂ * d₃) := by
  intro τ hτ
  have hsub : ((B.image fun e => ![e.1, e.2, kk e, ll e]).filter fun σ => ∃ a b, σ a = τ b) ⊆
      univ.biUnion (fun b : Fin 4 => (B.filter fun e => ∃ a, sts_quad kk ll e a = τ b).image (sts_quad kk ll)) := by
    intro σ hσ
    rw [mem_filter, mem_image] at hσ
    obtain ⟨⟨e', he', rfl⟩, a, b, hab⟩ := hσ
    rw [mem_biUnion]
    refine ⟨b, mem_univ _, mem_image.2 ⟨e', mem_filter.2 ⟨he', a, hab⟩, rfl⟩⟩
  calc ((B.image fun e => ![e.1, e.2, kk e, ll e]).filter fun σ => ∃ a b, σ a = τ b).card
      ≤ (univ.biUnion (fun b : Fin 4 => (B.filter fun e => ∃ a, sts_quad kk ll e a = τ b).image (sts_quad kk ll))).card :=
        card_le_card hsub
    _ ≤ ∑ b : Fin 4, ((B.filter fun e => ∃ a, sts_quad kk ll e a = τ b).image (sts_quad kk ll)).card :=
        card_biUnion_le
    _ ≤ ∑ b : Fin 4, (d₁ + d₃ + d₂ * d₃) := sum_le_sum fun b _ =>
        (card_image_le).trans (sts_block_key B kk ll V Nb d₁ d₂ d₃ hV hNb h1 h2 h3 (τ b))
    _ = 4 * (d₁ + d₃ + d₂ * d₃) := by simp [sum_const]

/-- The map `e ↦ ![e.1, e.2, kk e, ll e]` is injective on the pairs: `B.image` has the size of `B`. -/
theorem sts_block_card {N : ℕ} (B : Finset (Fin N × Fin N)) (kk ll : Fin N × Fin N → Fin N) :
    (B.image fun e => ![e.1, e.2, kk e, ll e]).card = B.card := by
  apply card_image_of_injOn
  intro e _ e' _ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext h0 h1

end ChaosF.Proofs

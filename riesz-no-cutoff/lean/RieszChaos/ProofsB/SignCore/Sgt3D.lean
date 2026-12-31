module

public import RieszChaos.ProofsB.SignCore.Sgt3C
public import RieszChaos.ProofsB.SignCore.Sgt2

/-! # T3, the counting of forests by their outer labels (prefix `sgt3`). -/

@[expose] public section
open Finset MeasureTheory
open scoped Classical ENNReal

namespace RieszChaos.ProofsB

/-- The inequality between the powers of `c` and `β`. -/
theorem sgt3_pow_le {c β : ℝ} {t l v : ℕ} (hc : 0 ≤ c) (hcb : c ≤ β ^ 2) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (h : 2 * l + v ≤ 2 * t) : c ^ t ≤ c ^ l * β ^ v := by
  have hc1 : c ≤ 1 := by nlinarith
  have h1 : c ^ (2 * t) ≤ c ^ (2 * l + v) := pow_le_pow_of_le_one hc hc1 h
  have h2 : c ^ v ≤ (β ^ 2) ^ v := pow_le_pow_left₀ hc hcb v
  have h3 : (c ^ t) ^ 2 ≤ (c ^ l * β ^ v) ^ 2 := by
    calc (c ^ t) ^ 2 = c ^ (2 * t) := by rw [← pow_mul, mul_comm]
      _ ≤ c ^ (2 * l + v) := h1
      _ = (c ^ l) ^ 2 * c ^ v := by ring
      _ ≤ (c ^ l) ^ 2 * (β ^ 2) ^ v := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (c ^ l * β ^ v) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (pow_nonneg hc t) (mul_nonneg (pow_nonneg hc l) (pow_nonneg hβ0 v))
    two_ne_zero).1 h3

theorem sgt3_pow_le' {c β : ℝ} {t l v : ℕ} (hc : 0 ≤ c) (hcb : c ≤ β ^ 2) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (h : 2 * l + v ≤ 2 * t) :
    ENNReal.ofReal c ^ t ≤ ENNReal.ofReal c ^ l * ENNReal.ofReal β ^ v := by
  rw [← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_pow hβ0,
    ← ENNReal.ofReal_mul (pow_nonneg hc _)]
  exact ENNReal.ofReal_le_ofReal (sgt3_pow_le hc hcb hβ0 hβ1 h)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {lam : ι → Finset (Fin N)}

/-- The outer labels touched by a set of edges. -/
noncomputable def sgtO (lam : ι → Finset (Fin N)) (T : Finset (Sym2 (ι ⊕ SgtOut lam))) : Finset (SgtOut lam) :=
  Finset.univ.filter fun p => Sum.inr p ∈ sgwVerts T

/-- The edges of `D`-vertices, with outer labels in `S`. -/
theorem sgt3_card_X (S : Finset (SgtOut lam)) :
    (Finset.univ.filter fun e : Sym2 (ι ⊕ SgtOut lam) =>
      ∀ v ∈ e, ∀ p : SgtOut lam, v = Sum.inr p → p ∈ S).card ≤ (Fintype.card ι + S.card) ^ 2 := by
  set D := Finset.univ.filter fun v : ι ⊕ SgtOut lam => ∀ p : SgtOut lam, v = Sum.inr p → p ∈ S
    with hD
  have hDc : D.card ≤ Fintype.card ι + S.card := by
    have hsub : D ⊆ (Finset.univ.image Sum.inl) ∪ (S.image Sum.inr) := by
      intro v hv
      rw [hD, Finset.mem_filter] at hv
      rcases v with i | p
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hv.2 p rfl, rfl⟩)
    calc D.card ≤ ((Finset.univ.image Sum.inl) ∪ (S.image Sum.inr)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.image Sum.inl).card + (S.image Sum.inr).card := Finset.card_union_le _ _
      _ ≤ Finset.univ.card + S.card := add_le_add Finset.card_image_le
          (Finset.card_image_le.trans le_rfl)
      _ = Fintype.card ι + S.card := by rw [Finset.card_univ]
  have hsub2 : (Finset.univ.filter fun e : Sym2 (ι ⊕ SgtOut lam) =>
      ∀ v ∈ e, ∀ p : SgtOut lam, v = Sum.inr p → p ∈ S) ⊆
      ((D ×ˢ D).image fun uv => s(uv.1, uv.2)) := by
    intro e he
    rw [Finset.mem_filter] at he
    induction e using Sym2.ind with
    | mk u v =>
      rw [Finset.mem_image]
      refine ⟨(u, v), Finset.mem_product.2 ⟨?_, ?_⟩, rfl⟩
      · rw [hD, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun p hp => he.2 u (Sym2.mem_mk_left u v) p hp⟩
      · rw [hD, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun p hp => he.2 v (Sym2.mem_mk_right u v) p hp⟩
  calc _ ≤ ((D ×ˢ D).image fun uv => s(uv.1, uv.2)).card := Finset.card_le_card hsub2
    _ ≤ (D ×ˢ D).card := Finset.card_image_le
    _ = D.card * D.card := Finset.card_product _ _
    _ ≤ (Fintype.card ι + S.card) * (Fintype.card ι + S.card) := Nat.mul_le_mul hDc hDc
    _ = (Fintype.card ι + S.card) ^ 2 := by ring

end RieszChaos.ProofsB

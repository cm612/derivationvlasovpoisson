module

public import RieszChaos.ProofsB.SignCore.SgtDefs

/-! # T3, projection of marks and expansion of the contracted weights (prefix `sgt3`). -/

@[expose] public section
open Finset
open scoped Classical

namespace RieszChaos.ProofsB

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {lam : ι → Finset (Fin N)}

/-- The vertex of the contracted graph carrying a mark. -/
noncomputable def sgtProj (lam : ι → Finset (Fin N)) (p : Fin N) : ι ⊕ SgtOut lam :=
  if h : ∃ e, p ∈ lam e then Sum.inl h.choose else Sum.inr ⟨p, fun e he => h ⟨e, he⟩⟩

/-- The projection of an edge of marks. -/
noncomputable def sgtPr (lam : ι → Finset (Fin N)) (e : Sym2 (Fin N)) : Sym2 (ι ⊕ SgtOut lam) :=
  Sym2.map (sgtProj lam) e

theorem sgtProj_inl (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e')) {p : Fin N} {e : ι}
    (h : p ∈ lam e) : sgtProj lam p = Sum.inl e := by
  unfold sgtProj
  rw [dif_pos ⟨e, h⟩]
  congr 1
  have hc : p ∈ lam (⟨e, h⟩ : ∃ e', p ∈ lam e').choose := (⟨e, h⟩ : ∃ e', p ∈ lam e').choose_spec
  by_contra hne
  exact Finset.disjoint_left.1 (hd _ _ hne) hc h

theorem sgtProj_inr {p : Fin N} (h : ∀ e, p ∉ lam e) :
    sgtProj lam p = Sum.inr ⟨p, h⟩ := by
  unfold sgtProj
  rw [dif_neg (fun ⟨e, he⟩ => h e he)]

theorem sgtProj_mem (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e')) (p : Fin N)
    (a : ι ⊕ SgtOut lam) : p ∈ sgtPts lam a ↔ sgtProj lam p = a := by
  rcases a with e | q
  · simp only [sgtPts]
    constructor
    · intro h
      exact sgtProj_inl hd h
    · intro h
      by_cases hx : ∃ e', p ∈ lam e'
      · obtain ⟨e', he'⟩ := hx
        rw [sgtProj_inl hd he'] at h
        obtain rfl := Sum.inl.inj h
        exact he'
      · push_neg at hx
        rw [sgtProj_inr hx] at h
        exact absurd h (by simp)
  · simp only [sgtPts, Finset.mem_singleton]
    constructor
    · intro h
      have hq : ∀ e, p ∉ lam e := by
        rw [h]
        exact q.2
      rw [sgtProj_inr hq]
      congr 1
      exact Subtype.ext h
    · intro h
      by_cases hx : ∃ e', p ∈ lam e'
      · obtain ⟨e', he'⟩ := hx
        rw [sgtProj_inl hd he'] at h
        simp at h
      · push_neg at hx
        rw [sgtProj_inr hx] at h
        exact congrArg Subtype.val (Sum.inr.inj h)

theorem sgtPts_card (hcard : ∀ e, (lam e).card ≤ 3) (a : ι ⊕ SgtOut lam) :
    (sgtPts lam a).card ≤ 3 := by
  rcases a with e | q
  · exact hcard e
  · simp [sgtPts]

theorem sgtPts_disj (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e')) {a b : ι ⊕ SgtOut lam}
    (hab : a ≠ b) : Disjoint (sgtPts lam a) (sgtPts lam b) :=
  Finset.disjoint_left.2 fun p ha hb =>
    hab (((sgtProj_mem hd p a).1 ha).symm.trans ((sgtProj_mem hd p b).1 hb))

theorem sgtF_eq_image (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e')) {a b : ι ⊕ SgtOut lam}
    (hab : a ≠ b) :
    (Finset.univ.filter fun e' : Sym2 (Fin N) => sgtPr lam e' = s(a, b)) =
      ((sgtPts lam a) ×ˢ (sgtPts lam b)).image (fun pq => s(pq.1, pq.2)) := by
  ext e'
  induction e' using Sym2.ind with
  | mk p q =>
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Finset.mem_product, Prod.exists]
    have hpr : sgtPr lam s(p, q) = s(sgtProj lam p, sgtProj lam q) := rfl
    rw [hpr]
    simp only [Sym2.eq_iff, ← sgtProj_mem hd]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨p, q, ⟨h1, h2⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨q, p, ⟨h2, h1⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hy, hx⟩

theorem sgtF_card (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e')) (hcard : ∀ e, (lam e).card ≤ 3)
    {a b : ι ⊕ SgtOut lam} (hab : a ≠ b) :
    (Finset.univ.filter fun e' : Sym2 (Fin N) => sgtPr lam e' = s(a, b)).card ≤ 9 := by
  rw [sgtF_eq_image hd hab]
  calc _ ≤ ((sgtPts lam a) ×ˢ (sgtPts lam b)).card := Finset.card_image_le
    _ = (sgtPts lam a).card * (sgtPts lam b).card := Finset.card_product _ _
    _ ≤ 3 * 3 := Nat.mul_le_mul (sgtPts_card hcard a) (sgtPts_card hcard b)

theorem sgtW_eq (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e')) {w : Sym2 (Fin N) → ℝ}
    {a b : ι ⊕ SgtOut lam} (hab : a ≠ b) :
    sgtW lam w s(a, b) = ∑ e' : Sym2 (Fin N), if sgtPr lam e' = s(a, b) then w e' else 0 := by
  have hinj : Set.InjOn (fun pq : (Fin N) × (Fin N) => s(pq.1, pq.2))
      ↑((sgtPts lam a) ×ˢ (sgtPts lam b)) := by
    rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hxy hxy'
    simp only at h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · exfalso
      have hy' : y' ∈ sgtPts lam b := hxy'.2
      have hx : x ∈ sgtPts lam a := hxy.1
      have hxb : x ∈ sgtPts lam b := by
        rw [h1]
        exact hy'
      exact Finset.disjoint_left.1 (sgtPts_disj hd hab) hx hxb
  simp only [sgtW, Sym2.lift_mk, if_neg hab]
  rw [← Finset.sum_filter, sgtF_eq_image hd hab, Finset.sum_image hinj, Finset.sum_product]

theorem sgtW_eq' (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e')) {w : Sym2 (Fin N) → ℝ}
    (x : Sym2 (ι ⊕ SgtOut lam)) (hx : ¬ x.IsDiag) :
    sgtW lam w x = ∑ e' : Sym2 (Fin N), if sgtPr lam e' = x then w e' else 0 := by
  induction x using Sym2.ind with
  | mk a b => exact sgtW_eq hd (fun h => hx (Sym2.mk_isDiag_iff.2 h))

theorem sgtW_nonneg (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e')) {w : Sym2 (Fin N) → ℝ}
    (hw : ∀ e, 0 ≤ w e) (x : Sym2 (ι ⊕ SgtOut lam)) : 0 ≤ sgtW lam w x := by
  induction x using Sym2.ind with
  | mk a b =>
    by_cases hab : a = b
    · subst hab
      simp [sgtW]
    · rw [sgtW_eq hd hab]
      exact Finset.sum_nonneg fun e' _ => by
        split_ifs
        · exact hw e'
        · exact le_rfl

/-- The expansion of a product of contracted weights over the lifts. -/
theorem sgt_expand (hd : ∀ e e', e ≠ e' → Disjoint (lam e) (lam e'))
    {T : Finset (Sym2 (ι ⊕ SgtOut lam))} (hT : ∀ e ∈ T, ¬ e.IsDiag) {w : Sym2 (Fin N) → ℝ}
    (hw : ∀ e, 0 ≤ w e) :
    ∏ e ∈ T, ENNReal.ofReal (sgtW lam w e) =
      ∑ σ : T → Sym2 (Fin N), ∏ i : T, ENNReal.ofReal (if sgtPr lam (σ i) = i.1 then w (σ i) else 0) := by
  rw [← Finset.prod_coe_sort T]
  have h1 : ∀ i : T, ENNReal.ofReal (sgtW lam w i.1) =
      ∑ e' : Sym2 (Fin N), ENNReal.ofReal (if sgtPr lam e' = i.1 then w e' else 0) := by
    intro i
    rw [sgtW_eq' hd i.1 (hT i.1 i.2), ENNReal.ofReal_sum_of_nonneg]
    intro e' _
    split_ifs
    · exact hw e'
    · exact le_rfl
  rw [Finset.prod_congr rfl (fun i _ => h1 i), Fintype.prod_sum]

end RieszChaos.ProofsB

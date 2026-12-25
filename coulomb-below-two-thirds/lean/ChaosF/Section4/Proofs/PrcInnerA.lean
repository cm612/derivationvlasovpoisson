module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Part F, Section 4: dyadic cells and counting for the inner prices (`S:prices`)

Deterministic finite combinatorics used in `PrcInner`.  A value `x ≥ b > 0` is put in the dyadic
cell `prcIdx b x = ⌈log₂(x/b)⌉`: then `x ≤ b 2^{idx} < 2x`.  A relation `R` of bounded degree on a
finite set `S` (symmetric, every label has at most `Λ` neighbours in `S`) is used to count the
triples `(i,j,k)` of `S` with `R i j`, `R i k` that meet a given set `O`: there are at most `3Λ²|O|`. -/

@[expose] public section

namespace ChaosF.Proofs

open Finset

/-- The dyadic cell index of `x` relative to the base `b`: `⌈log₂(x/b)⌉`. -/
noncomputable def prcIdx (b x : ℝ) : ℕ := ⌈Real.logb 2 (x / b)⌉₊

/-- The cell of `x` (`b ≤ x`): `x ≤ b 2^{idx} < 2x`. -/
lemma prc_idx_spec {b x : ℝ} (hb : 0 < b) (hx : b ≤ x) :
    x ≤ b * 2 ^ prcIdx b x ∧ b * 2 ^ prcIdx b x < 2 * x := by
  have hq : 1 ≤ x / b := by rw [le_div_iff₀ hb]; linarith
  have hqpos : 0 < x / b := by linarith
  have hy : 0 ≤ Real.logb 2 (x / b) := Real.logb_nonneg (by norm_num) hq
  have hpow : (2 : ℝ) ^ Real.logb 2 (x / b) = x / b :=
    Real.rpow_logb (by norm_num) (by norm_num) hqpos
  have hA1 : Real.logb 2 (x / b) ≤ (prcIdx b x : ℝ) := Nat.le_ceil _
  have hA2 : (prcIdx b x : ℝ) < Real.logb 2 (x / b) + 1 := Nat.ceil_lt_add_one hy
  have h1 : (2 : ℝ) ^ Real.logb 2 (x / b) ≤ (2 : ℝ) ^ (prcIdx b x : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hA1
  have h2 : (2 : ℝ) ^ (prcIdx b x : ℝ) < (2 : ℝ) ^ (Real.logb 2 (x / b) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hA2
  have h3 : (2 : ℝ) ^ (Real.logb 2 (x / b) + 1) = 2 * (x / b) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, hpow]; ring
  rw [hpow] at h1
  rw [h3] at h2
  have hxb : b * (x / b) = x := by field_simp
  have hpow' : (2 : ℝ) ^ (prcIdx b x : ℝ) = (2 : ℝ) ^ prcIdx b x := Real.rpow_natCast _ _
  rw [hpow'] at h1 h2
  constructor
  · calc x = b * (x / b) := hxb.symm
      _ ≤ b * 2 ^ prcIdx b x := mul_le_mul_of_nonneg_left h1 hb.le
  · calc b * 2 ^ prcIdx b x < b * (2 * (x / b)) := mul_lt_mul_of_pos_left h2 hb
      _ = 2 * (b * (x / b)) := by ring
      _ = 2 * x := by rw [hxb]

/-- A cell index bounded by `A` whenever the values are at most `M` and `b 2^A ≥ 2M`. -/
lemma prc_idx_lt {b x M : ℝ} {A : ℕ} (hb : 0 < b) (hx : b ≤ x) (hM : x ≤ M) (hA : 2 * M ≤ b * 2 ^ A) :
    prcIdx b x < A := by
  obtain ⟨_, h2⟩ := prc_idx_spec hb hx
  by_contra hc
  have hle : A ≤ prcIdx b x := not_lt.1 hc
  have : (2 : ℝ) ^ A ≤ 2 ^ prcIdx b x := pow_le_pow_right₀ (by norm_num) hle
  have : b * 2 ^ A ≤ b * 2 ^ prcIdx b x := mul_le_mul_of_nonneg_left this hb.le
  linarith

/-- Summation along fibres: `∑_{t∈T} f t ≤ ∑_{c∈C} #{t∈T : g t = c} · W c` when `f t ≤ W (g t)`. -/
theorem prc_inn_fiber {α β : Type*} [DecidableEq β] (T : Finset α) (g : α → β) (f : α → ℝ)
    (C : Finset β) (hC : ∀ t ∈ T, g t ∈ C) (W : β → ℝ) (hW : ∀ t ∈ T, f t ≤ W (g t)) :
    ∑ t ∈ T, f t ≤ ∑ c ∈ C, ((T.filter fun t => g t = c).card : ℝ) * W c := by
  rw [← Finset.sum_fiberwise_of_maps_to hC]
  refine sum_le_sum fun c _ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun t ht => ?_
  rw [mem_filter] at ht
  have := hW t ht.1
  rwa [ht.2] at this

/-- The pairs `(j,k)` of `S` with `R x j` and `R j k`... more precisely: pairs `(y,z)` of `S` with
`R y x` and `R y z` number at most `Λ²`, by the degree bound. -/
theorem prc_inn_pair_count {N : ℕ} (S : Finset (Fin N)) (R : Fin N → Fin N → Prop) [DecidableRel R]
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hsymm : ∀ x y, R x y → R y x)
    (hdeg : ∀ x ∈ S, ((S.filter fun y => R x y).card : ℝ) ≤ Λ) (x : Fin N) (hx : x ∈ S) :
    (((S ×ˢ S).filter fun p => R p.1 x ∧ R p.1 p.2).card : ℝ) ≤ Λ ^ 2 := by
  set N' := S.filter fun y => R y x with hN'
  have hN'eq : N' = S.filter fun y => R x y := by
    ext y
    simp only [hN', mem_filter]
    exact ⟨fun h => ⟨h.1, hsymm _ _ h.2⟩, fun h => ⟨h.1, hsymm _ _ h.2⟩⟩
  have hN'card : (N'.card : ℝ) ≤ Λ := by rw [hN'eq]; exact hdeg x hx
  have hsub : (S ×ˢ S).filter (fun p => R p.1 x ∧ R p.1 p.2) ⊆
      N'.biUnion (fun y => (S.filter fun z => R y z).image fun z => (y, z)) := by
    intro p hp
    rw [mem_filter, mem_product] at hp
    rw [mem_biUnion]
    refine ⟨p.1, ?_, ?_⟩
    · rw [hN', mem_filter]; exact ⟨hp.1.1, hp.2.1⟩
    · rw [mem_image]
      exact ⟨p.2, mem_filter.2 ⟨hp.1.2, hp.2.2⟩, rfl⟩
  calc (((S ×ˢ S).filter fun p => R p.1 x ∧ R p.1 p.2).card : ℝ)
      ≤ ((N'.biUnion (fun y => (S.filter fun z => R y z).image fun z => (y, z))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ y ∈ N', (((S.filter fun z => R y z).image fun z => (y, z)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _y ∈ N', Λ := by
        refine sum_le_sum fun y hy => ?_
        have hyS : y ∈ S := (mem_filter.1 hy).1
        have h1 : (((S.filter fun z => R y z).image fun z => (y, z)).card : ℝ)
            ≤ ((S.filter fun z => R y z).card : ℝ) := by exact_mod_cast card_image_le
        exact h1.trans (hdeg y hyS)
    _ = (N'.card : ℝ) * Λ := by simp [sum_const, nsmul_eq_mul]
    _ ≤ Λ * Λ := mul_le_mul_of_nonneg_right hN'card hΛ
    _ = Λ ^ 2 := by ring

/-- **Triples meeting a set.**  The triples `(i,j,k)` of `S` with `R i j`, `R i k` such that one of
`i,j,k` lies in `O` number at most `3Λ²|O ∩ S|`, when every label of `S` has at most `Λ`
`R`-neighbours in `S` and `R` is symmetric. -/
theorem prc_inn_triple_count {N : ℕ} (S : Finset (Fin N)) (R : Fin N → Fin N → Prop) [DecidableRel R]
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hsymm : ∀ x y, R x y → R y x)
    (hdeg : ∀ x ∈ S, ((S.filter fun y => R x y).card : ℝ) ≤ Λ) (O : Finset (Fin N)) :
    ((((S ×ˢ S ×ˢ S).filter fun t => R t.1 t.2.1 ∧ R t.1 t.2.2).filter
        fun t => t.1 ∈ O ∨ t.2.1 ∈ O ∨ t.2.2 ∈ O).card : ℝ)
      ≤ 3 * Λ ^ 2 * ((O.filter fun x => x ∈ S).card : ℝ) := by
  set T := (S ×ˢ S ×ˢ S).filter fun t => R t.1 t.2.1 ∧ R t.1 t.2.2 with hT
  set O' := O.filter fun x => x ∈ S with hO'
  have hmemT : ∀ t ∈ T, t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S := by
    intro t ht
    rw [hT, mem_filter, mem_product, mem_product] at ht
    exact ⟨ht.1.1, ht.1.2.1, ht.1.2.2⟩
  have hsub : ((T.filter fun t => t.1 ∈ O ∨ t.2.1 ∈ O ∨ t.2.2 ∈ O)) ⊆
      O'.biUnion (fun x => (T.filter fun t => t.1 = x) ∪ (T.filter fun t => t.2.1 = x) ∪
        (T.filter fun t => t.2.2 = x)) := by
    intro t ht
    rw [mem_filter] at ht
    obtain ⟨htT, hO⟩ := ht
    obtain ⟨hS1, hS2, hS3⟩ := hmemT t htT
    rw [mem_biUnion]
    rcases hO with h | h | h
    · refine ⟨t.1, mem_filter.2 ⟨h, hS1⟩, ?_⟩
      exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨htT, rfl⟩))
    · refine ⟨t.2.1, mem_filter.2 ⟨h, hS2⟩, ?_⟩
      exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨htT, rfl⟩))
    · refine ⟨t.2.2, mem_filter.2 ⟨h, hS3⟩, ?_⟩
      exact mem_union_right _ (mem_filter.2 ⟨htT, rfl⟩)
  -- each of the three role-sets has at most `Λ²` elements
  have hrole1 : ∀ x ∈ S, ((T.filter fun t => t.1 = x).card : ℝ) ≤ Λ ^ 2 := by
    intro x hx
    have hmaps : ∀ t ∈ T.filter (fun t => t.1 = x),
        (fun t : Fin N × Fin N × Fin N => (t.2.1, t.2.2)) t ∈
          (S.filter fun y => R x y) ×ˢ (S.filter fun y => R x y) := by
      intro t ht
      rw [mem_filter] at ht
      obtain ⟨htT, h1⟩ := ht
      obtain ⟨hS1, hS2, hS3⟩ := hmemT t htT
      rw [hT, mem_filter] at htT
      rw [mem_product, mem_filter, mem_filter]
      refine ⟨⟨hS2, ?_⟩, ⟨hS3, ?_⟩⟩
      · rw [← h1]; exact htT.2.1
      · rw [← h1]; exact htT.2.2
    have hinj : Set.InjOn (fun t : Fin N × Fin N × Fin N => (t.2.1, t.2.2))
        ↑(T.filter fun t => t.1 = x) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, mem_filter] at ha hb
      simp only [Prod.mk.injEq] at hab
      have h1 : a.1 = b.1 := ha.2.trans hb.2.symm
      exact Prod.ext h1 (Prod.ext hab.1 hab.2)
    have hc := card_le_card_of_injOn _ (fun t ht => hmaps t ht) hinj
    rw [card_product] at hc
    have hc' : ((T.filter fun t => t.1 = x).card : ℝ) ≤ ((S.filter fun y => R x y).card : ℝ) *
        ((S.filter fun y => R x y).card : ℝ) := by exact_mod_cast hc
    have hd := hdeg x hx
    have hd0 : (0 : ℝ) ≤ ((S.filter fun y => R x y).card : ℝ) := Nat.cast_nonneg _
    calc ((T.filter fun t => t.1 = x).card : ℝ)
        ≤ ((S.filter fun y => R x y).card : ℝ) * ((S.filter fun y => R x y).card : ℝ) := hc'
      _ ≤ Λ * Λ := mul_le_mul hd hd hd0 hΛ
      _ = Λ ^ 2 := by ring
  have hrole23 : ∀ x ∈ S, ((T.filter fun t => t.2.1 = x).card : ℝ) ≤ Λ ^ 2 ∧
      ((T.filter fun t => t.2.2 = x).card : ℝ) ≤ Λ ^ 2 := by
    intro x hx
    have hP := prc_inn_pair_count S R Λ hΛ hsymm hdeg x hx
    constructor
    · have hmaps : ∀ t ∈ T.filter (fun t => t.2.1 = x),
          (fun t : Fin N × Fin N × Fin N => (t.1, t.2.2)) t ∈
            (S ×ˢ S).filter (fun p => R p.1 x ∧ R p.1 p.2) := by
        intro t ht
        rw [mem_filter] at ht
        obtain ⟨htT, h1⟩ := ht
        obtain ⟨hS1, hS2, hS3⟩ := hmemT t htT
        rw [hT, mem_filter] at htT
        rw [mem_filter, mem_product]
        refine ⟨⟨hS1, hS3⟩, ?_, ?_⟩
        · rw [← h1]; exact htT.2.1
        · exact htT.2.2
      have hinj : Set.InjOn (fun t : Fin N × Fin N × Fin N => (t.1, t.2.2))
          ↑(T.filter fun t => t.2.1 = x) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, mem_filter] at ha hb
        simp only [Prod.mk.injEq] at hab
        have h2 : a.2.1 = b.2.1 := ha.2.trans hb.2.symm
        exact Prod.ext hab.1 (Prod.ext h2 hab.2)
      have hc := card_le_card_of_injOn _ (fun t ht => hmaps t ht) hinj
      have hc' : ((T.filter fun t => t.2.1 = x).card : ℝ) ≤
          (((S ×ˢ S).filter (fun p => R p.1 x ∧ R p.1 p.2)).card : ℝ) := by exact_mod_cast hc
      exact hc'.trans hP
    · have hmaps : ∀ t ∈ T.filter (fun t => t.2.2 = x),
          (fun t : Fin N × Fin N × Fin N => (t.1, t.2.1)) t ∈
            (S ×ˢ S).filter (fun p => R p.1 x ∧ R p.1 p.2) := by
        intro t ht
        rw [mem_filter] at ht
        obtain ⟨htT, h1⟩ := ht
        obtain ⟨hS1, hS2, hS3⟩ := hmemT t htT
        rw [hT, mem_filter] at htT
        rw [mem_filter, mem_product]
        refine ⟨⟨hS1, hS2⟩, ?_, ?_⟩
        · rw [← h1]; exact htT.2.2
        · exact htT.2.1
      have hinj : Set.InjOn (fun t : Fin N × Fin N × Fin N => (t.1, t.2.1))
          ↑(T.filter fun t => t.2.2 = x) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, mem_filter] at ha hb
        simp only [Prod.mk.injEq] at hab
        have h2 : a.2.2 = b.2.2 := ha.2.trans hb.2.symm
        exact Prod.ext hab.1 (Prod.ext hab.2 h2)
      have hc := card_le_card_of_injOn _ (fun t ht => hmaps t ht) hinj
      have hc' : ((T.filter fun t => t.2.2 = x).card : ℝ) ≤
          (((S ×ˢ S).filter (fun p => R p.1 x ∧ R p.1 p.2)).card : ℝ) := by exact_mod_cast hc
      exact hc'.trans hP
  calc ((T.filter fun t => t.1 ∈ O ∨ t.2.1 ∈ O ∨ t.2.2 ∈ O).card : ℝ)
      ≤ ((O'.biUnion (fun x => (T.filter fun t => t.1 = x) ∪ (T.filter fun t => t.2.1 = x) ∪
          (T.filter fun t => t.2.2 = x))).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ x ∈ O', (((T.filter fun t => t.1 = x) ∪ (T.filter fun t => t.2.1 = x) ∪
          (T.filter fun t => t.2.2 = x)).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _x ∈ O', 3 * Λ ^ 2 := by
        refine sum_le_sum fun x hx => ?_
        have hxS : x ∈ S := (mem_filter.1 hx).2
        have u1 : (((T.filter fun t => t.1 = x) ∪ (T.filter fun t => t.2.1 = x) ∪
            (T.filter fun t => t.2.2 = x)).card : ℝ) ≤
            ((T.filter fun t => t.1 = x).card : ℝ) + ((T.filter fun t => t.2.1 = x).card : ℝ) +
              ((T.filter fun t => t.2.2 = x).card : ℝ) := by
          have a1 := card_union_le ((T.filter fun t => t.1 = x) ∪ (T.filter fun t => t.2.1 = x))
            (T.filter fun t => t.2.2 = x)
          have a2 := card_union_le (T.filter fun t => t.1 = x) (T.filter fun t => t.2.1 = x)
          have : (((T.filter fun t => t.1 = x) ∪ (T.filter fun t => t.2.1 = x) ∪
              (T.filter fun t => t.2.2 = x)).card : ℝ) ≤
              (((T.filter fun t => t.1 = x) ∪ (T.filter fun t => t.2.1 = x)).card : ℝ) +
                ((T.filter fun t => t.2.2 = x).card : ℝ) := by exact_mod_cast a1
          have : (((T.filter fun t => t.1 = x) ∪ (T.filter fun t => t.2.1 = x)).card : ℝ) ≤
              ((T.filter fun t => t.1 = x).card : ℝ) + ((T.filter fun t => t.2.1 = x).card : ℝ) := by
            exact_mod_cast a2
          linarith
        have h1 := hrole1 x hxS
        have h2 := (hrole23 x hxS).1
        have h3 := (hrole23 x hxS).2
        linarith
    _ = 3 * Λ ^ 2 * (O'.card : ℝ) := by simp [sum_const, nsmul_eq_mul]; ring

end ChaosF.Proofs

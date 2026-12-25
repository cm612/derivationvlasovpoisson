module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Job MKt, lemma D1: degrees of tuples

Let `A` be a finite set with three relations `R₁ R₂ R₃`, each with forward and backward degrees at most `D`
on `A` (`MktBd`). For tuples `τ : Fin 4 → V` with values in `A`, `R₁ (τ 0) (τ 1)`, `R₂ (τ 0) (τ 2)`,
`R₃ (τ c) (τ 3)` (`c ∈ {0,2}`), the number of tuples of a finite set `𝒮` having the value `v` at some
position is at most `4 D^3`. For `τ : Fin 3 → V` with `R₁ (τ 0) (τ 1)`, `R₂ (τ c) (τ 2)` (`c ∈ {0,1}`) the bound is
`3 D^2`. Each tuple with `τ i = v` is injected into an explicit finite set of the remaining coordinates,
built from products and sigma types of neighbourhoods, whose cardinality is at most `D^3` (resp. `D^2`).
-/

@[expose] public section

namespace ChaosF.Proofs

open Finset

variable {V : Type*} [DecidableEq V]

/-- Forward neighbours of `x` in `A`: `{y ∈ A | R x y}`. -/
def mkt_nf (R : V → V → Prop) [DecidableRel R] (A : Finset V) (x : V) : Finset V :=
  A.filter fun y => R x y

/-- Backward neighbours of `y` in `A`: `{x ∈ A | R x y}`. -/
def mkt_nb (R : V → V → Prop) [DecidableRel R] (A : Finset V) (y : V) : Finset V :=
  A.filter fun x => R x y

theorem mkt_mem_nf {R : V → V → Prop} [DecidableRel R] {A : Finset V} {x y : V} :
    y ∈ mkt_nf R A x ↔ y ∈ A ∧ R x y := by
  simp [mkt_nf]

theorem mkt_mem_nb {R : V → V → Prop} [DecidableRel R] {A : Finset V} {x y : V} :
    x ∈ mkt_nb R A y ↔ x ∈ A ∧ R x y := by
  simp [mkt_nb]

/-- The degree hypotheses on `A`: every forward and backward neighbourhood of `R₁`, `R₂`, `R₃` has at most `D` elements. -/
structure MktBd (A : Finset V) (R₁ R₂ R₃ : V → V → Prop) [DecidableRel R₁] [DecidableRel R₂]
    [DecidableRel R₃] (D : ℕ) : Prop where
  f1 : ∀ x, (mkt_nf R₁ A x).card ≤ D
  b1 : ∀ y, (mkt_nb R₁ A y).card ≤ D
  f2 : ∀ x, (mkt_nf R₂ A x).card ≤ D
  b2 : ∀ y, (mkt_nb R₂ A y).card ≤ D
  f3 : ∀ x, (mkt_nf R₃ A x).card ≤ D
  b3 : ∀ y, (mkt_nb R₃ A y).card ≤ D

/-- Sigma counting: base at most `n`, fibres at most `m`. -/
theorem mkt_sig_card {β : Type*} (S : Finset V) (M : V → Finset β) (n m : ℕ)
    (hS : S.card ≤ n) (hM : ∀ a, (M a).card ≤ m) : (S.sigma M).card ≤ n * m := by
  rw [Finset.card_sigma]
  calc ∑ a ∈ S, (M a).card ≤ ∑ _a ∈ S, m := Finset.sum_le_sum fun a _ => hM a
    _ = S.card * m := by simp
    _ ≤ n * m := Nat.mul_le_mul_right m hS

/-- Injective images: a finset maps injectively into a finset of at least its size. -/
theorem mkt_inj_card {α β : Type*} [DecidableEq α] (T : Finset α) (f : α → β) (K : Finset β)
    (hK : ∀ x ∈ T, f x ∈ K) (hinj : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y) : T.card ≤ K.card :=
  Finset.card_le_card_of_injOn f (fun x hx => hK x hx) (fun x hx y hy hxy => hinj x hx y hy hxy)

theorem mkt_ext4 (τ τ' : Fin 4 → V) (h0 : τ 0 = τ' 0) (h1 : τ 1 = τ' 1) (h2 : τ 2 = τ' 2)
    (h3 : τ 3 = τ' 3) : τ = τ' := by
  funext j
  fin_cases j <;> assumption

theorem mkt_ext3 (τ τ' : Fin 3 → V) (h0 : τ 0 = τ' 0) (h1 : τ 1 = τ' 1) (h2 : τ 2 = τ' 2) :
    τ = τ' := by
  funext j
  fin_cases j <;> assumption

section Four

variable {A : Finset V} {R₁ R₂ R₃ : V → V → Prop} [DecidableRel R₁] [DecidableRel R₂]
  [DecidableRel R₃] {D : ℕ}

/-! Position `i` of the value `v` for tuples with `c = 0` (`R₃ (τ 0) (τ 3)`). -/

theorem mkt_t4_00 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 4 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 0) (τ 2) ∧ R₃ (τ 0) (τ 3)) (v : V) :
    (𝒮.filter fun τ => τ 0 = v).card ≤ D * (D * D) := by
  refine (mkt_inj_card _ (fun τ => (τ 1, τ 2, τ 3))
    (mkt_nf R₁ A v ×ˢ (mkt_nf R₂ A v ×ˢ mkt_nf R₃ A v)) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h0⟩ := hτ
    obtain ⟨hA, r1, r2, r3⟩ := hS τ hm
    rw [h0] at r1 r2 r3
    simp only [mem_product, mkt_mem_nf]
    exact ⟨⟨hA 1, r1⟩, ⟨hA 2, r2⟩, hA 3, r3⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨e1, e2, e3⟩ := heq
    exact mkt_ext4 τ τ' (hτ.2.trans hτ'.2.symm) e1 e2 e3
  · rw [card_product, card_product]
    exact Nat.mul_le_mul (hd.f1 v) (Nat.mul_le_mul (hd.f2 v) (hd.f3 v))

theorem mkt_t4_01 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 4 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 0) (τ 2) ∧ R₃ (τ 0) (τ 3)) (v : V) :
    (𝒮.filter fun τ => τ 1 = v).card ≤ D * (D * D) := by
  refine (mkt_inj_card _ (fun τ => (⟨τ 0, (τ 2, τ 3)⟩ : Σ _ : V, V × V))
    ((mkt_nb R₁ A v).sigma fun a => mkt_nf R₂ A a ×ˢ mkt_nf R₃ A a) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h1⟩ := hτ
    obtain ⟨hA, r1, r2, r3⟩ := hS τ hm
    rw [h1] at r1
    simp only [mem_sigma, mem_product, mkt_mem_nb, mkt_mem_nf]
    exact ⟨⟨hA 0, r1⟩, ⟨hA 2, r2⟩, hA 3, r3⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨e0, e2, e3⟩ := heq
    exact mkt_ext4 τ τ' e0 (hτ.2.trans hτ'.2.symm) e2 e3
  · exact mkt_sig_card _ _ D (D * D) (hd.b1 v)
      (fun a => by rw [card_product]; exact Nat.mul_le_mul (hd.f2 a) (hd.f3 a))

theorem mkt_t4_02 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 4 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 0) (τ 2) ∧ R₃ (τ 0) (τ 3)) (v : V) :
    (𝒮.filter fun τ => τ 2 = v).card ≤ D * (D * D) := by
  refine (mkt_inj_card _ (fun τ => (⟨τ 0, (τ 1, τ 3)⟩ : Σ _ : V, V × V))
    ((mkt_nb R₂ A v).sigma fun a => mkt_nf R₁ A a ×ˢ mkt_nf R₃ A a) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h2⟩ := hτ
    obtain ⟨hA, r1, r2, r3⟩ := hS τ hm
    rw [h2] at r2
    simp only [mem_sigma, mem_product, mkt_mem_nb, mkt_mem_nf]
    exact ⟨⟨hA 0, r2⟩, ⟨hA 1, r1⟩, hA 3, r3⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨e0, e1, e3⟩ := heq
    exact mkt_ext4 τ τ' e0 e1 (hτ.2.trans hτ'.2.symm) e3
  · exact mkt_sig_card _ _ D (D * D) (hd.b2 v)
      (fun a => by rw [card_product]; exact Nat.mul_le_mul (hd.f1 a) (hd.f3 a))

theorem mkt_t4_03 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 4 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 0) (τ 2) ∧ R₃ (τ 0) (τ 3)) (v : V) :
    (𝒮.filter fun τ => τ 3 = v).card ≤ D * (D * D) := by
  refine (mkt_inj_card _ (fun τ => (⟨τ 0, (τ 1, τ 2)⟩ : Σ _ : V, V × V))
    ((mkt_nb R₃ A v).sigma fun a => mkt_nf R₁ A a ×ˢ mkt_nf R₂ A a) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h3⟩ := hτ
    obtain ⟨hA, r1, r2, r3⟩ := hS τ hm
    rw [h3] at r3
    simp only [mem_sigma, mem_product, mkt_mem_nb, mkt_mem_nf]
    exact ⟨⟨hA 0, r3⟩, ⟨hA 1, r1⟩, hA 2, r2⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨e0, e1, e2⟩ := heq
    exact mkt_ext4 τ τ' e0 e1 e2 (hτ.2.trans hτ'.2.symm)
  · exact mkt_sig_card _ _ D (D * D) (hd.b3 v)
      (fun a => by rw [card_product]; exact Nat.mul_le_mul (hd.f1 a) (hd.f2 a))

/-! Position `i` of the value `v` for tuples with `c = 2` (`R₃ (τ 2) (τ 3)`). -/

theorem mkt_t4_20 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 4 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 0) (τ 2) ∧ R₃ (τ 2) (τ 3)) (v : V) :
    (𝒮.filter fun τ => τ 0 = v).card ≤ D * (D * D) := by
  refine (mkt_inj_card _ (fun τ => (τ 1, (⟨τ 2, τ 3⟩ : Σ _ : V, V)))
    (mkt_nf R₁ A v ×ˢ (mkt_nf R₂ A v).sigma fun b => mkt_nf R₃ A b) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h0⟩ := hτ
    obtain ⟨hA, r1, r2, r3⟩ := hS τ hm
    rw [h0] at r1 r2
    simp only [mem_sigma, mem_product, mkt_mem_nf]
    exact ⟨⟨hA 1, r1⟩, ⟨hA 2, r2⟩, hA 3, r3⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨e1, e2, e3⟩ := heq
    exact mkt_ext4 τ τ' (hτ.2.trans hτ'.2.symm) e1 e2 e3
  · rw [card_product]
    exact Nat.mul_le_mul (hd.f1 v) (mkt_sig_card _ _ D D (hd.f2 v) (fun b => hd.f3 b))

theorem mkt_t4_21 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 4 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 0) (τ 2) ∧ R₃ (τ 2) (τ 3)) (v : V) :
    (𝒮.filter fun τ => τ 1 = v).card ≤ D * (D * D) := by
  refine (mkt_inj_card _ (fun τ => (⟨τ 0, (⟨τ 2, τ 3⟩ : Σ _ : V, V)⟩ : Σ _ : V, Σ _ : V, V))
    ((mkt_nb R₁ A v).sigma fun a => (mkt_nf R₂ A a).sigma fun b => mkt_nf R₃ A b) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h1⟩ := hτ
    obtain ⟨hA, r1, r2, r3⟩ := hS τ hm
    rw [h1] at r1
    simp only [mem_sigma, mem_product, mkt_mem_nb, mkt_mem_nf]
    exact ⟨⟨hA 0, r1⟩, ⟨hA 2, r2⟩, hA 3, r3⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨e0, e2, e3⟩ := heq
    exact mkt_ext4 τ τ' e0 (hτ.2.trans hτ'.2.symm) e2 e3
  · exact mkt_sig_card _ _ D (D * D) (hd.b1 v)
      (fun a => mkt_sig_card _ _ D D (hd.f2 a) (fun b => hd.f3 b))

theorem mkt_t4_22 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 4 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 0) (τ 2) ∧ R₃ (τ 2) (τ 3)) (v : V) :
    (𝒮.filter fun τ => τ 2 = v).card ≤ D * (D * D) := by
  refine (mkt_inj_card _ (fun τ => (⟨τ 0, (τ 1, τ 3)⟩ : Σ _ : V, V × V))
    ((mkt_nb R₂ A v).sigma fun a => mkt_nf R₁ A a ×ˢ mkt_nf R₃ A v) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h2⟩ := hτ
    obtain ⟨hA, r1, r2, r3⟩ := hS τ hm
    rw [h2] at r2 r3
    simp only [mem_sigma, mem_product, mkt_mem_nb, mkt_mem_nf]
    exact ⟨⟨hA 0, r2⟩, ⟨hA 1, r1⟩, hA 3, r3⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨e0, e1, e3⟩ := heq
    exact mkt_ext4 τ τ' e0 e1 (hτ.2.trans hτ'.2.symm) e3
  · exact mkt_sig_card _ _ D (D * D) (hd.b2 v)
      (fun a => by rw [card_product]; exact Nat.mul_le_mul (hd.f1 a) (hd.f3 v))

theorem mkt_t4_23 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 4 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 0) (τ 2) ∧ R₃ (τ 2) (τ 3)) (v : V) :
    (𝒮.filter fun τ => τ 3 = v).card ≤ D * (D * D) := by
  refine (mkt_inj_card _ (fun τ => (⟨τ 2, (⟨τ 0, τ 1⟩ : Σ _ : V, V)⟩ : Σ _ : V, Σ _ : V, V))
    ((mkt_nb R₃ A v).sigma fun b => (mkt_nb R₂ A b).sigma fun a => mkt_nf R₁ A a) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h3⟩ := hτ
    obtain ⟨hA, r1, r2, r3⟩ := hS τ hm
    rw [h3] at r3
    simp only [mem_sigma, mem_product, mkt_mem_nb, mkt_mem_nf]
    exact ⟨⟨hA 2, r3⟩, ⟨hA 0, r2⟩, hA 1, r1⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨e2, e0, e1⟩ := heq
    exact mkt_ext4 τ τ' e0 e1 e2 (hτ.2.trans hτ'.2.symm)
  · exact mkt_sig_card _ _ D (D * D) (hd.b3 v)
      (fun b => mkt_sig_card _ _ D D (hd.b2 b) (fun a => hd.f1 a))

end Four

/-! ## Fin 3 tuples -/

section Three

variable {A : Finset V} {R₁ R₂ R₃ : V → V → Prop} [DecidableRel R₁] [DecidableRel R₂]
  [DecidableRel R₃] {D : ℕ}

theorem mkt_t3_00 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 3 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 0) (τ 2)) (v : V) :
    (𝒮.filter fun τ => τ 0 = v).card ≤ D * D := by
  refine (mkt_inj_card _ (fun τ => (τ 1, τ 2)) (mkt_nf R₁ A v ×ˢ mkt_nf R₂ A v) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h0⟩ := hτ
    obtain ⟨hA, r1, r2⟩ := hS τ hm
    rw [h0] at r1 r2
    simp only [mem_product, mkt_mem_nf]
    exact ⟨⟨hA 1, r1⟩, hA 2, r2⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨e1, e2⟩ := heq
    exact mkt_ext3 τ τ' (hτ.2.trans hτ'.2.symm) e1 e2
  · rw [card_product]
    exact Nat.mul_le_mul (hd.f1 v) (hd.f2 v)

theorem mkt_t3_01 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 3 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 0) (τ 2)) (v : V) :
    (𝒮.filter fun τ => τ 1 = v).card ≤ D * D := by
  refine (mkt_inj_card _ (fun τ => (⟨τ 0, τ 2⟩ : Σ _ : V, V))
    ((mkt_nb R₁ A v).sigma fun a => mkt_nf R₂ A a) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h1⟩ := hτ
    obtain ⟨hA, r1, r2⟩ := hS τ hm
    rw [h1] at r1
    simp only [mem_sigma, mkt_mem_nb, mkt_mem_nf]
    exact ⟨⟨hA 0, r1⟩, hA 2, r2⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨e0, e2⟩ := heq
    exact mkt_ext3 τ τ' e0 (hτ.2.trans hτ'.2.symm) e2
  · exact mkt_sig_card _ _ D D (hd.b1 v) (fun a => hd.f2 a)

theorem mkt_t3_02 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 3 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 0) (τ 2)) (v : V) :
    (𝒮.filter fun τ => τ 2 = v).card ≤ D * D := by
  refine (mkt_inj_card _ (fun τ => (⟨τ 0, τ 1⟩ : Σ _ : V, V))
    ((mkt_nb R₂ A v).sigma fun a => mkt_nf R₁ A a) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h2⟩ := hτ
    obtain ⟨hA, r1, r2⟩ := hS τ hm
    rw [h2] at r2
    simp only [mem_sigma, mkt_mem_nb, mkt_mem_nf]
    exact ⟨⟨hA 0, r2⟩, hA 1, r1⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨e0, e1⟩ := heq
    exact mkt_ext3 τ τ' e0 e1 (hτ.2.trans hτ'.2.symm)
  · exact mkt_sig_card _ _ D D (hd.b2 v) (fun a => hd.f1 a)

/-! Tuples with `c = 1` (`R₂ (τ 1) (τ 2)`). -/

theorem mkt_t3_10 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 3 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 1) (τ 2)) (v : V) :
    (𝒮.filter fun τ => τ 0 = v).card ≤ D * D := by
  refine (mkt_inj_card _ (fun τ => (⟨τ 1, τ 2⟩ : Σ _ : V, V))
    ((mkt_nf R₁ A v).sigma fun a => mkt_nf R₂ A a) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h0⟩ := hτ
    obtain ⟨hA, r1, r2⟩ := hS τ hm
    rw [h0] at r1
    simp only [mem_sigma, mkt_mem_nf]
    exact ⟨⟨hA 1, r1⟩, hA 2, r2⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨e1, e2⟩ := heq
    exact mkt_ext3 τ τ' (hτ.2.trans hτ'.2.symm) e1 e2
  · exact mkt_sig_card _ _ D D (hd.f1 v) (fun a => hd.f2 a)

theorem mkt_t3_11 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 3 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 1) (τ 2)) (v : V) :
    (𝒮.filter fun τ => τ 1 = v).card ≤ D * D := by
  refine (mkt_inj_card _ (fun τ => (τ 0, τ 2)) (mkt_nb R₁ A v ×ˢ mkt_nf R₂ A v) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h1⟩ := hτ
    obtain ⟨hA, r1, r2⟩ := hS τ hm
    rw [h1] at r1 r2
    simp only [mem_product, mkt_mem_nb, mkt_mem_nf]
    exact ⟨⟨hA 0, r1⟩, hA 2, r2⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨e0, e2⟩ := heq
    exact mkt_ext3 τ τ' e0 (hτ.2.trans hτ'.2.symm) e2
  · rw [card_product]
    exact Nat.mul_le_mul (hd.b1 v) (hd.f2 v)

theorem mkt_t3_12 (hd : MktBd A R₁ R₂ R₃ D) (𝒮 : Finset (Fin 3 → V))
    (hS : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 1) (τ 2)) (v : V) :
    (𝒮.filter fun τ => τ 2 = v).card ≤ D * D := by
  refine (mkt_inj_card _ (fun τ => (⟨τ 1, τ 0⟩ : Σ _ : V, V))
    ((mkt_nb R₂ A v).sigma fun b => mkt_nb R₁ A b) ?_ ?_).trans ?_
  · intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, h2⟩ := hτ
    obtain ⟨hA, r1, r2⟩ := hS τ hm
    rw [h2] at r2
    simp only [mem_sigma, mkt_mem_nb]
    exact ⟨⟨hA 1, r2⟩, hA 0, r1⟩
  · intro τ hτ τ' hτ' heq
    rw [mem_filter] at hτ hτ'
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨e1, e0⟩ := heq
    exact mkt_ext3 τ τ' e0 e1 (hτ.2.trans hτ'.2.symm)
  · exact mkt_sig_card _ _ D D (hd.b2 v) (fun b => hd.b1 b)

end Three

variable {A : Finset V} {R₁ R₂ R₃ : V → V → Prop} [DecidableRel R₁] [DecidableRel R₂]
  [DecidableRel R₃] {D : ℕ}

/-- Covering: a tuple with some coordinate `v` lies in one of the four coordinate fibres. -/
theorem mkt_cover4 (𝒮 : Finset (Fin 4 → V)) (v : V) (k : ℕ)
    (h0 : (𝒮.filter fun τ => τ 0 = v).card ≤ k) (h1 : (𝒮.filter fun τ => τ 1 = v).card ≤ k)
    (h2 : (𝒮.filter fun τ => τ 2 = v).card ≤ k) (h3 : (𝒮.filter fun τ => τ 3 = v).card ≤ k) :
    (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 4 * k := by
  have hsub : 𝒮.filter (fun τ => ∃ i, τ i = v) ⊆ (𝒮.filter fun τ => τ 0 = v) ∪
      (𝒮.filter fun τ => τ 1 = v) ∪ (𝒮.filter fun τ => τ 2 = v) ∪ (𝒮.filter fun τ => τ 3 = v) := by
    intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, i, hi⟩ := hτ
    simp only [mem_union, mem_filter]
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl ⟨hm, hi⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hm, hi⟩))
    · exact Or.inl (Or.inr ⟨hm, hi⟩)
    · exact Or.inr ⟨hm, hi⟩
  have e4 := card_le_card hsub
  have e1 := card_union_le (𝒮.filter fun τ => τ 0 = v) (𝒮.filter fun τ => τ 1 = v)
  have e2 := card_union_le ((𝒮.filter fun τ => τ 0 = v) ∪ (𝒮.filter fun τ => τ 1 = v))
    (𝒮.filter fun τ => τ 2 = v)
  have e3 := card_union_le (((𝒮.filter fun τ => τ 0 = v) ∪ (𝒮.filter fun τ => τ 1 = v)) ∪
    (𝒮.filter fun τ => τ 2 = v)) (𝒮.filter fun τ => τ 3 = v)
  omega

/-- Covering for Fin 3 tuples. -/
theorem mkt_cover3 (𝒮 : Finset (Fin 3 → V)) (v : V) (k : ℕ)
    (h0 : (𝒮.filter fun τ => τ 0 = v).card ≤ k) (h1 : (𝒮.filter fun τ => τ 1 = v).card ≤ k)
    (h2 : (𝒮.filter fun τ => τ 2 = v).card ≤ k) :
    (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 3 * k := by
  have hsub : 𝒮.filter (fun τ => ∃ i, τ i = v) ⊆ (𝒮.filter fun τ => τ 0 = v) ∪
      (𝒮.filter fun τ => τ 1 = v) ∪ (𝒮.filter fun τ => τ 2 = v) := by
    intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hm, i, hi⟩ := hτ
    simp only [mem_union, mem_filter]
    fin_cases i
    · exact Or.inl (Or.inl ⟨hm, hi⟩)
    · exact Or.inl (Or.inr ⟨hm, hi⟩)
    · exact Or.inr ⟨hm, hi⟩
  have e3 := card_le_card hsub
  have e1 := card_union_le (𝒮.filter fun τ => τ 0 = v) (𝒮.filter fun τ => τ 1 = v)
  have e2 := card_union_le ((𝒮.filter fun τ => τ 0 = v) ∪ (𝒮.filter fun τ => τ 1 = v))
    (𝒮.filter fun τ => τ 2 = v)
  omega

/-- **D1, four-tuples**: with `c ∈ {0,2}`, the tuples through `v` number at most `4 D^3`. -/
theorem mkt_tuple_degree4 (hd : MktBd A R₁ R₂ R₃ D) (c : Fin 4) (hc : c = 0 ∨ c = 2)
    (𝒮 : Finset (Fin 4 → V))
    (h𝒮 : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ 0) (τ 2) ∧ R₃ (τ c) (τ 3))
    (v : V) :
    (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 4 * D ^ 3 := by
  rw [show D ^ 3 = D * (D * D) by ring]
  rcases hc with rfl | rfl
  · exact mkt_cover4 𝒮 v _ (mkt_t4_00 hd 𝒮 h𝒮 v) (mkt_t4_01 hd 𝒮 h𝒮 v)
      (mkt_t4_02 hd 𝒮 h𝒮 v) (mkt_t4_03 hd 𝒮 h𝒮 v)
  · exact mkt_cover4 𝒮 v _ (mkt_t4_20 hd 𝒮 h𝒮 v) (mkt_t4_21 hd 𝒮 h𝒮 v)
      (mkt_t4_22 hd 𝒮 h𝒮 v) (mkt_t4_23 hd 𝒮 h𝒮 v)

/-- **D1, three-tuples**: with `c ∈ {0,1}`, the tuples through `v` number at most `3 D^2`. -/
theorem mkt_tuple_degree3 (hd : MktBd A R₁ R₂ R₃ D) (c : Fin 3) (hc : c = 0 ∨ c = 1)
    (𝒮 : Finset (Fin 3 → V))
    (h𝒮 : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ R₁ (τ 0) (τ 1) ∧ R₂ (τ c) (τ 2))
    (v : V) :
    (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 3 * D ^ 2 := by
  rw [show D ^ 2 = D * D by ring]
  rcases hc with rfl | rfl
  · exact mkt_cover3 𝒮 v _ (mkt_t3_00 hd 𝒮 h𝒮 v) (mkt_t3_01 hd 𝒮 h𝒮 v) (mkt_t3_02 hd 𝒮 h𝒮 v)
  · exact mkt_cover3 𝒮 v _ (mkt_t3_10 hd 𝒮 h𝒮 v) (mkt_t3_11 hd 𝒮 h𝒮 v) (mkt_t3_12 hd 𝒮 h𝒮 v)

end ChaosF.Proofs

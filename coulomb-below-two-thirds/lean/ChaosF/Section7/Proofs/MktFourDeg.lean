module

public import ChaosF.Section7.Proofs.MktTupDeg
public import ChaosF.Section7.Proofs.MktDeg
public import ChaosF.Section7.Proofs.TclDeg

/-! # Job MKt, step (3) of `mkt_fourth`: degrees of quadruples

The relations of a quadruple `(τ0,τ1,τ2,τ3)`: the coarse relation `mkt_R1` (an adjacency of the coarse graph
`cgraph 20` with first label in the coarse list `S'`; both neighbourhoods are at most `Λ₁`, since a neighbour lies in
the component `ccomp`), and the near relation `Ne` of the frozen list `S₀` (`mkt_ne_card_le`).
`mkt_four_deg` gives the degree bound `4 D³` of `mkt_tuple_degree4`, with `D = max ⌈Λ₁⌉₊ ⌈Λn⌉₊`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical Finset

/-- The coarse relation: an adjacency of the coarse graph (radius `20 R`) with first label in `S'`. -/
def mkt_R1 (F : Pred) (N : ℕ) (s : ℝ) (Z : Config N) (S' : Finset (Fin N)) (x y : Fin N) : Prop :=
  x ∈ S' ∧ (F.cgraph s Z 20).Adj x y

/-- A fine pair with a coarse encounter gives the coarse relation. -/
theorem mkt_R1_of_enc {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N) (S' : Finset (Fin N)) (i j : Fin N)
    (hi : i ∈ S') (hne : i ≠ j) (henc : ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Z i j t).1‖ ≤ 20 * scRf N) :
    mkt_R1 F N s Z S' i j :=
  ⟨hi, (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl henc⟩⟩

/-- The coarse relation has neighbourhoods of size `≤ ⌈Λ₁⌉₊` on the list. -/
theorem mkt_R1_bd {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N) (S' : Finset (Fin N)) (Λ₁ : ℝ)
    (hCo : F.Coarse s Z 20 Λ₁ S') (A : Finset (Fin N)) :
    (∀ x, (mkt_nf (mkt_R1 F N s Z S') A x).card ≤ ⌈Λ₁⌉₊) ∧
      (∀ y, (mkt_nb (mkt_R1 F N s Z S') A y).card ≤ ⌈Λ₁⌉₊) := by
  have hcard : ∀ x ∈ S', ((F.ccomp s Z 20 x).card) ≤ ⌈Λ₁⌉₊ := fun x hx => by
    have : ((F.ccomp s Z 20 x).card : ℝ) ≤ Λ₁ := hCo.comp x hx
    have h2 : ((F.ccomp s Z 20 x).card : ℝ) ≤ (⌈Λ₁⌉₊ : ℝ) := this.trans (Nat.le_ceil Λ₁)
    exact_mod_cast h2
  constructor
  · intro x
    by_cases hx : x ∈ S'
    · refine le_trans (card_le_card ?_) (hcard x hx)
      intro y hy
      obtain ⟨-, hy⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨mem_univ _, (hy.2.reachable)⟩
    · have : mkt_nf (mkt_R1 F N s Z S') A x = ∅ := by
        apply filter_false_of_mem
        intro y _ hy
        exact hx hy.1
      rw [this]; simp
  · intro y
    by_cases hy : y ∈ S'
    · refine le_trans (card_le_card ?_) (hcard y hy)
      intro x hx
      obtain ⟨-, hx⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_univ _, (hx.2.symm.reachable)⟩
    · have : mkt_nb (mkt_R1 F N s Z S') A y = ∅ := by
        apply filter_false_of_mem
        intro x _ hx
        exact hy (hCo.closed x hx.1 y hx.2)
      rw [this]; simp

/-- The near relation `Ne` of the frozen list has neighbourhoods of size `≤ ⌈Λn⌉₊`. -/
theorem mkt_Ne_bd {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (S₀ A : Finset (Fin N))
    (Λn : ℝ) (hdeg : ∀ l ∈ S₀, (((S₀.erase l).filter fun i => L.I.near F.E back (Z l) (Z i)).card : ℝ) ≤ Λn) :
    (∀ x, (mkt_nf (fun x y => S7.Ne F L back Z S₀ x y) A x).card ≤ ⌈Λn⌉₊) ∧
      (∀ y, (mkt_nb (fun x y => S7.Ne F L back Z S₀ x y) A y).card ≤ ⌈Λn⌉₊) := by
  have hk : ∀ l ∈ S₀, (S₀.filter fun i => S7.Ne F L back Z S₀ i l).card ≤ ⌈Λn⌉₊ := fun l hl => by
    have h := mkt_ne_card_le F L back Z S₀ Λn hdeg l hl
    exact Nat.cast_le.1 (h.trans (Nat.le_ceil Λn))
  constructor
  · intro x
    by_cases hx : x ∈ S₀
    · refine le_trans (card_le_card ?_) (hk x hx)
      intro y hy
      obtain ⟨-, hy⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨hy.2.1, mkt_Ne_comm F L back Z S₀ x y hy⟩
    · have : mkt_nf (fun x y => S7.Ne F L back Z S₀ x y) A x = ∅ := by
        apply filter_false_of_mem
        intro y _ hy
        exact hx hy.1
      rw [this]; simp
  · intro y
    by_cases hy : y ∈ S₀
    · refine le_trans (card_le_card ?_) (hk y hy)
      intro x hx
      obtain ⟨-, hx⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hx.1, hx⟩
    · have : mkt_nb (fun x y => S7.Ne F L back Z S₀ x y) A y = ∅ := by
        apply filter_false_of_mem
        intro x _ hx
        exact hy hx.2.1
      rw [this]; simp

/-- **Degree of quadruples** (step (3)): the quadruples of one class through a label `v` number at most `4 D³`,
`D = max ⌈Λ₁⌉₊ ⌈Λn⌉₊`. The hypotheses are the relations of the quadruple (coarse adjacency of `(τ0,τ1)` and
`(τ0,τ2)`, near relation of `(τ c, τ 3)`) and the labels in `A`. -/
theorem mkt_four_deg {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (S₀ S' A : Finset (Fin N))
    (Λ₁ Λn : ℝ) (hCo : F.Coarse (L.I.from' back) Z 20 Λ₁ S')
    (hdeg : ∀ l ∈ S₀, (((S₀.erase l).filter fun i => L.I.near F.E back (Z l) (Z i)).card : ℝ) ≤ Λn)
    (c : Fin 4) (hc : c = 0 ∨ c = 2) (𝒮 : Finset (Fin 4 → Fin N))
    (h𝒮 : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ mkt_R1 F N (L.I.from' back) Z S' (τ 0) (τ 1) ∧
      mkt_R1 F N (L.I.from' back) Z S' (τ 0) (τ 2) ∧ S7.Ne F L back Z S₀ (τ c) (τ 3))
    (v : Fin N) :
    (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 4 * (max ⌈Λ₁⌉₊ ⌈Λn⌉₊) ^ 3 := by
  obtain ⟨hf1, hb1⟩ := mkt_R1_bd F (L.I.from' back) Z S' Λ₁ hCo A
  obtain ⟨hf3, hb3⟩ := mkt_Ne_bd F L back Z S₀ A Λn hdeg
  have hd : MktBd A (mkt_R1 F N (L.I.from' back) Z S') (mkt_R1 F N (L.I.from' back) Z S')
      (fun x y => S7.Ne F L back Z S₀ x y) (max ⌈Λ₁⌉₊ ⌈Λn⌉₊) :=
    { f1 := fun x => (hf1 x).trans (le_max_left _ _)
      b1 := fun y => (hb1 y).trans (le_max_left _ _)
      f2 := fun x => (hf1 x).trans (le_max_left _ _)
      b2 := fun y => (hb1 y).trans (le_max_left _ _)
      f3 := fun x => (hf3 x).trans (le_max_right _ _)
      b3 := fun y => (hb3 y).trans (le_max_right _ _) }
  exact mkt_tuple_degree4 hd c hc 𝒮 (fun τ hτ => h𝒮 τ hτ) v

end ChaosF.Proofs

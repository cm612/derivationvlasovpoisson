module

public import ChaosF.Section7.Proofs.MktFourDeg

/-! # Degrees of translated quadruples -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

def arr_hat_fourth_rel {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (S' : Finset (Fin N)) (i j : Fin N) : Prop :=
  i ∈ S' ∧ j ∈ S' ∧ j ∈ F.ccomp L.I.a Z 20 i ∧ i ∈ F.ccomp L.I.a Z 20 j

theorem arr_hat_fourth_degree {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) (S₀ S' A : Finset (Fin N))
    (Λ₁ Λn : ℝ) (hCo : F.Coarse L.I.a Z 20 Λ₁ S')
    (hdeg : ∀ l ∈ S₀, (((S₀.erase l).filter fun i => L.I.near F.E false (Z l) (Z i)).card : ℝ) ≤ Λn)
    (c : Fin 4) (hc : c = 0 ∨ c = 2) (𝒮 : Finset (Fin 4 → Fin N))
    (h𝒮 : ∀ τ ∈ 𝒮, (∀ i, τ i ∈ A) ∧ arr_hat_fourth_rel F L Z S' (τ 0) (τ 1) ∧
      arr_hat_fourth_rel F L Z S' (τ 0) (τ 2) ∧ S7.Ne F L false Z S₀ (τ c) (τ 3))
    (v : Fin N) :
    (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 4 * (max ⌈Λ₁⌉₊ ⌈Λn⌉₊) ^ 3 := by
  have hcard : ∀ x ∈ S', (F.ccomp L.I.a Z 20 x).card ≤ ⌈Λ₁⌉₊ := fun x hx => by
    exact_mod_cast (hCo.comp x hx).trans (Nat.le_ceil _)
  have hf1 (x : Fin N) :
      (mkt_nf (arr_hat_fourth_rel F L Z S') A x).card ≤ ⌈Λ₁⌉₊ := by
    by_cases hx : x ∈ S'
    · refine (Finset.card_le_card ?_).trans (hcard x hx)
      intro y hy
      exact (Finset.mem_filter.1 hy).2.2.2.1
    · unfold mkt_nf
      rw [Finset.filter_false_of_mem (fun y _ (hy : arr_hat_fourth_rel F L Z S' x y) => hx hy.1)]
      simp
  have hb1 (y : Fin N) :
      (mkt_nb (arr_hat_fourth_rel F L Z S') A y).card ≤ ⌈Λ₁⌉₊ := by
    by_cases hy : y ∈ S'
    · refine (Finset.card_le_card ?_).trans (hcard y hy)
      intro x hx
      exact (Finset.mem_filter.1 hx).2.2.2.2
    · unfold mkt_nb
      rw [Finset.filter_false_of_mem (fun x _ (hx : arr_hat_fourth_rel F L Z S' x y) => hy hx.2.1)]
      simp
  obtain ⟨hf3, hb3⟩ := mkt_Ne_bd F L false Z S₀ A Λn hdeg
  have hd : MktBd A (arr_hat_fourth_rel F L Z S') (arr_hat_fourth_rel F L Z S')
      (fun x y => S7.Ne F L false Z S₀ x y) (max ⌈Λ₁⌉₊ ⌈Λn⌉₊) :=
    { f1 := fun x => (hf1 x).trans (le_max_left _ _)
      b1 := fun y => (hb1 y).trans (le_max_left _ _)
      f2 := fun x => (hf1 x).trans (le_max_left _ _)
      b2 := fun y => (hb1 y).trans (le_max_left _ _)
      f3 := fun x => (hf3 x).trans (le_max_right _ _)
      b3 := fun y => (hb3 y).trans (le_max_right _ _) }
  exact mkt_tuple_degree4 hd c hc 𝒮 (fun τ hτ => h𝒮 τ hτ) v

end ChaosF.Proofs

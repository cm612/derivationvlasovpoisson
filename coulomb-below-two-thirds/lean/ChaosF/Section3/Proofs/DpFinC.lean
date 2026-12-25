module

public import ChaosF.Section3.Proofs.DpFinB

/-! # Part F, Section 3: union over the triples (prefix `dpfc_`)

`dpfc_union`: if every class `{j ∈ S : tr j = t}` satisfies the per-triple bound `#R ≤ k q` whenever `#R ≤ k`
(the hypothesis of `dp_countB`), then `#S ≤ #T · k q` for the finite set `T` of triples. The per-triple bound
is applied to a subset of card `⌊k⌋₊` when the class is larger than `k`; this contradicts `q < 1/2`.
`dpfc_poly`: the number of triples `(⌈C₁ L⌉₊+1)³` is at most `(C₁+2)³ L³`, absorbed by `N^(-eP/40000)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

/-- Union bound over a finite set of classes, with the bound on each class only for `#R ≤ k`. -/
theorem dpfc_union {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α) (T : Finset β)
    (tr : α → β) (hS : ∀ j ∈ S, tr j ∈ T) (k q : ℝ) (hk : 1 ≤ k) (hq : q < 1 / 2)
    (hbound : ∀ t ∈ T, ∀ R : Finset α, R ⊆ S → (∀ j ∈ R, tr j = t) → (R.card : ℝ) ≤ k →
      (R.card : ℝ) ≤ k * q) :
    (S.card : ℝ) ≤ (T.card : ℝ) * (k * q) := by
  have hk0 : 0 < k := by linarith
  have key : ∀ t ∈ T, ((S.filter fun j => tr j = t).card : ℝ) ≤ k * q := by
    intro t ht
    have hRS : S.filter (fun j => tr j = t) ⊆ S := filter_subset _ _
    have hRt : ∀ j ∈ S.filter (fun j => tr j = t), tr j = t := fun j hj => (mem_filter.mp hj).2
    by_cases hc : ((S.filter fun j => tr j = t).card : ℝ) ≤ k
    · exact hbound t ht _ hRS hRt hc
    · exfalso
      have hF1 : 1 ≤ ⌊k⌋₊ := Nat.le_floor (by exact_mod_cast hk)
      have hFk : (⌊k⌋₊ : ℝ) ≤ k := Nat.floor_le hk0.le
      have hcardF : ⌊k⌋₊ ≤ (S.filter fun j => tr j = t).card := by
        have : k < ((S.filter fun j => tr j = t).card : ℝ) := not_le.mp hc
        have h' : (⌊k⌋₊ : ℝ) ≤ ((S.filter fun j => tr j = t).card : ℝ) := le_trans hFk this.le
        exact_mod_cast h'
      obtain ⟨R', hR'R, hR'card⟩ := Finset.exists_subset_card_eq hcardF
      have hR'S : R' ⊆ S := hR'R.trans hRS
      have hR't : ∀ j ∈ R', tr j = t := fun j hj => hRt j (hR'R hj)
      have hle : (R'.card : ℝ) ≤ k := by
        rw [hR'card]; exact hFk
      have h1 := hbound t ht R' hR'S hR't hle
      rw [hR'card] at h1
      have hlt : k < 2 * (⌊k⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one k
        have h2 : (1 : ℝ) ≤ (⌊k⌋₊ : ℝ) := by exact_mod_cast hF1
        linarith
      have hkq : k * q < k * (1 / 2) := mul_lt_mul_of_pos_left hq hk0
      linarith
  have hsum := Finset.card_eq_sum_card_fiberwise (f := tr) (s := S) (t := T) hS
  rw [hsum]
  push_cast
  calc (∑ t ∈ T, ((S.filter fun j => tr j = t).card : ℝ))
      ≤ ∑ _t ∈ T, k * q := Finset.sum_le_sum key
    _ = (T.card : ℝ) * (k * q) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The number of triples `(lg, lf, lU) ∈ [0, B]³` with `B = ⌈C₁ L⌉₊` is at most `(C₁+2)³ L³`. -/
theorem dpfc_card_triples (C₁ : ℝ) (hC₁ : 1 ≤ C₁) (L : ℝ) (hL : 1 ≤ L) :
    (((Finset.range (⌈C₁ * L⌉₊ + 1)) ×ˢ (Finset.range (⌈C₁ * L⌉₊ + 1)) ×ˢ
      (Finset.range (⌈C₁ * L⌉₊ + 1))).card : ℝ) ≤ (C₁ + 2) ^ 3 * L ^ 3 := by
  rw [Finset.card_product, Finset.card_product, Finset.card_range]
  push_cast
  have hceil : (⌈C₁ * L⌉₊ : ℝ) ≤ C₁ * L + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ C₁ * L by nlinarith)
    linarith
  have hB : ((⌈C₁ * L⌉₊ : ℝ) + 1) ≤ (C₁ + 2) * L := by nlinarith
  have hB0 : (0 : ℝ) ≤ (⌈C₁ * L⌉₊ : ℝ) + 1 := by positivity
  have h3 : ((⌈C₁ * L⌉₊ : ℝ) + 1) ^ 3 ≤ ((C₁ + 2) * L) ^ 3 :=
    pow_le_pow_left₀ hB0 hB 3
  calc _ = ((⌈C₁ * L⌉₊ : ℝ) + 1) ^ 3 := by ring
    _ ≤ ((C₁ + 2) * L) ^ 3 := h3
    _ = (C₁ + 2) ^ 3 * L ^ 3 := by ring

end ChaosF.Proofs

end

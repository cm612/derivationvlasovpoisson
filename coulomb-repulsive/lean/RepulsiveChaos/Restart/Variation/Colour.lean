module
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
namespace RepulsiveChaos
open Finset


lemma colour_pair_card {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    ((Finset.univ : Finset (Fin N → Bool)).filter (fun κ => κ i = true ∧ κ j = false)).card
      = 2^(N-2) := by
  have h : (Finset.univ : Finset (Fin N → Bool)).filter (fun κ => κ i = true ∧ κ j = false)
      = Fintype.piFinset (fun k => if k = i then ({true} : Finset Bool)
          else if k = j then {false} else Finset.univ) := by
    ext κ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk; simp [h1]
      · by_cases hk' : k = j
        · subst hk'; simp [hk, h2]
        · simp [hk, hk']
    · intro h
      have hi := h i
      have hj := h j
      simp only [ite_true, Finset.mem_singleton, ] at hi hj
      exact ⟨by simpa [hij] using hi, by simpa [hij.symm] using hj⟩
  rw [h, Fintype.card_piFinset]
  have hprod : ∀ k : Fin N, (if k = i then ({true} : Finset Bool)
      else if k = j then {false} else Finset.univ).card
      = if k ∈ ({i, j} : Finset (Fin N)) then 1 else 2 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp
    · by_cases hk' : k = j
      · subst hk'; simp [hk]
      · simp [hk, hk']
  simp only [hprod]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hc : (Finset.univ.filter fun k : Fin N => k ∉ ({i, j} : Finset (Fin N)))
      = ({i, j} : Finset (Fin N))ᶜ := by ext; simp
  rw [hc, Finset.card_compl, Fintype.card_fin, Finset.card_pair hij]

theorem colour_average_identity {N : ℕ} (hN : 2 ≤ N) (X : Fin N → Fin N → ℝ) :
    ∑ κ : (Fin N → Bool), ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0) =
      (2:ℝ)^(N-2) * ∑ i, ∑ j, (if i ≠ j then X i j else 0) := by
  have hcell : ∀ i j : Fin N, ∑ κ : (Fin N → Bool),
      (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0) =
      if i ≠ j then (2:ℝ)^(N-2) * X i j else 0 := by
    intro i j
    by_cases hij : i ≠ j
    · simp only [hij, and_true, ne_eq, not_false_eq_true, ite_true]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        colour_pair_card i j hij]
      push_cast; ring
    · simp [hij]
  calc ∑ κ : (Fin N → Bool), ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0)
      = ∑ i, ∑ κ : (Fin N → Bool), ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0) :=
        Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ κ : (Fin N → Bool), (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, (if i ≠ j then (2:ℝ)^(N-2) * X i j else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcell i j
    _ = (2:ℝ)^(N-2) * ∑ i, ∑ j, (if i ≠ j then X i j else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i ≠ j <;> simp [hij]

end RepulsiveChaos

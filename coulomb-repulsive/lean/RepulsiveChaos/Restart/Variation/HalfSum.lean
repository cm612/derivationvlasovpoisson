module
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace RepulsiveChaos
open Finset

theorem half_sum_dominates {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    (a : ι → E) :
    (2:ℝ)^(Fintype.card ι) ≤
      2*((Finset.univ.filter (fun T : Finset ι => ‖∑ k, a k‖/2 ≤ ‖∑ k ∈ T, a k‖)).card : ℝ) := by
  classical
  set G := Finset.univ.filter (fun T : Finset ι => ‖∑ k, a k‖/2 ≤ ‖∑ k ∈ T, a k‖) with hG
  have hcov : (Finset.univ : Finset (Finset ι)) ⊆ G ∪ G.image (fun T => Tᶜ) := by
    intro T _
    by_cases h : ‖∑ k, a k‖/2 ≤ ‖∑ k ∈ T, a k‖
    · exact Finset.mem_union_left _ (by simp [hG, h])
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨Tᶜ, ?_, by simp⟩)
      have hsplit : ∑ k ∈ Tᶜ, a k + ∑ k ∈ T, a k = ∑ k, a k := Finset.sum_compl_add_sum T a
      have htri : ‖∑ k, a k‖ ≤ ‖∑ k ∈ Tᶜ, a k‖ + ‖∑ k ∈ T, a k‖ := by
        rw [← hsplit]; exact norm_add_le _ _
      have hlt : ‖∑ k ∈ T, a k‖ < ‖∑ k, a k‖/2 := lt_of_not_ge h
      simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
  have hcard : (Finset.univ : Finset (Finset ι)).card ≤ 2 * G.card := by
    calc (Finset.univ : Finset (Finset ι)).card ≤ (G ∪ G.image (fun T => Tᶜ)).card :=
          Finset.card_le_card hcov
      _ ≤ G.card + (G.image (fun T => Tᶜ)).card := Finset.card_union_le _ _
      _ ≤ G.card + G.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * G.card := by ring
  have hu : (Finset.univ : Finset (Finset ι)).card = 2^(Fintype.card ι) := by
    rw [Finset.card_univ, Fintype.card_finset]
  rw [show ((2:ℝ))^(Fintype.card ι) = ((2^(Fintype.card ι) : ℕ) : ℝ) by push_cast; ring, ← hu]
  exact_mod_cast hcard
end RepulsiveChaos

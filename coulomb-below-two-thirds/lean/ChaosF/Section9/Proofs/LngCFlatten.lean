module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Real.Basic

/-! Reindex the finite families of weighted tubes for the individual slabs. -/

@[expose] public section

namespace ChaosF.Proofs

open Classical
open scoped BigOperators

lemma lngC_sigma_sum_eq {J : Type} [Fintype J] (n : J → ℕ) (g : ∀ j, Fin (n j) → ℝ) :
    (∑ e : Fin (Fintype.card (Σ j, Fin (n j))),
      let p := (Fintype.equivFin (Σ j, Fin (n j))).symm e
      g p.1 p.2) = ∑ j, ∑ e, g j e := by
  calc
    _ = ∑ p : Σ j, Fin (n j), g p.1 p.2 :=
      (Fintype.equivFin (Σ j, Fin (n j))).symm.sum_comp (fun p => g p.1 p.2)
    _ = _ := Fintype.sum_sigma' g

/-- Flatten slab-wise weighted lists, preserving the total weight and every hit-weight bound. -/
theorem lngC_flatten {J I α : Type} [Fintype J] (n : J → ℕ) (τ : ∀ j, Fin (n j) → α)
    (ω : ∀ j, Fin (n j) → ℝ) (Ok : α → Prop) (Hit : I → α → Prop) (B : I → ℝ) (M : ℝ)
    (hok : ∀ j e, 0 ≤ ω j e ∧ Ok (τ j e)) (hm : ∑ j, ∑ e, ω j e ≤ M)
    (hb : ∀ i, B i ≤ ∑ j, ∑ e ∈ Finset.univ.filter (fun e => Hit i (τ j e)), ω j e) :
    ∃ (k : ℕ) (τ' : Fin k → α) (ω' : Fin k → ℝ), (∀ e, 0 ≤ ω' e ∧ Ok (τ' e)) ∧
      (∑ e, ω' e) ≤ M ∧ ∀ i, B i ≤ ∑ e ∈ Finset.univ.filter (fun e => Hit i (τ' e)), ω' e := by
  let k := Fintype.card (Σ j, Fin (n j))
  let idx : Fin k ≃ (Σ j, Fin (n j)) := (Fintype.equivFin _).symm
  let τ' (e : Fin k) := τ (idx e).1 (idx e).2
  let ω' (e : Fin k) := ω (idx e).1 (idx e).2
  refine ⟨k, τ', ω', fun e => hok (idx e).1 (idx e).2, (lngC_sigma_sum_eq n ω).le.trans hm, ?_⟩
  intro i
  have hi := hb i
  simp only [Finset.sum_filter] at hi ⊢
  exact hi.trans (lngC_sigma_sum_eq n (fun j e => if Hit i (τ j e) then ω j e else 0)).ge

end ChaosF.Proofs

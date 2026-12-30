module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ChaosF.Proofs
open Classical

/-- Slot 1 is the only resampled fine endpoint. Its velocity is
frozen, and the two physical edges of the near tuple avoid it.
Thus the local Q test itself, not an independent copy, is preserved. -/
theorem w1_hat_near_frozen_four {X V : Type*}
    (A : V→Prop) (Θ P : X×V→X×V→Prop)
    (c : Fin 4) (hc : c=0∨c=2) (w : Fin 4→X×V) (x : X)
    (h : (∀ i,A (w i).2) ∧ Θ (w 0) (w 2) ∧ P (w c) (w 3)) :
    let w' := Function.update w 1 (x,(w 1).2)
    (∀ i,A (w' i).2) ∧ Θ (w' 0) (w' 2) ∧ P (w' c) (w' 3) := by
  intro w'
  obtain ⟨hs,hΘ,hP⟩ := h
  have hc' : c≠1 := by rcases hc with h|h <;> rw [h] <;> decide
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases hi : i=1
    · subst i; simpa [w'] using hs 1
    · simpa [w',Function.update_of_ne hi] using hs i
  · simpa [w',Function.update_of_ne (by decide : (0:Fin 4)≠1),
      Function.update_of_ne (by decide : (2:Fin 4)≠1)] using hΘ
  · simpa [w',Function.update_of_ne hc',
      Function.update_of_ne (by decide : (3:Fin 4)≠1)] using hP

/-- Same frozen-slot argument for a triple with a past source.
The whole physical past test can be nonlocal in time. -/
theorem w1_hat_near_frozen_three {X V : Type*}
    (A : V→Prop) (P : X×V→X×V→Prop)
    (w : Fin 3→X×V) (x : X)
    (h : (∀ i,A (w i).2) ∧ P (w 0) (w 2)) :
    let w' := Function.update w 1 (x,(w 1).2)
    (∀ i,A (w' i).2) ∧ P (w' 0) (w' 2) := by
  intro w'
  obtain ⟨hs,hP⟩ := h
  refine ⟨?_,?_⟩
  · intro i
    by_cases hi : i=1
    · subst i; simpa [w'] using hs 1
    · simpa [w',Function.update_of_ne hi] using hs i
  · simpa [w',Function.update_of_ne (by decide : (0:Fin 3)≠1),
      Function.update_of_ne (by decide : (2:Fin 3)≠1)] using hP

/-- Shrinking the coarse fine-pair edge R to z supplies precisely
the factor (z/R)² and no additional scale loss. The remaining
tuple-edge factors X and Y are arbitrary. -/
theorem w1_hat_near_shrink_scale (C D L n τ R z X Y d : ℝ) (hR : R≠0) :
    C*((z/R)^2*(D*L^2*(n*(τ*R^2)*X*Y)))*d=
      (C*D)*L^2*(n*(τ*z^2)*X*Y)*d := by
  field_simp [hR] <;> ring

end ChaosF.Proofs

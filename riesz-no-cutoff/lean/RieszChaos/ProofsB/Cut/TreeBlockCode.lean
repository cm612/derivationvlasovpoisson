module

public import RieszChaos.ProofsB.Cut.TreeBlockData

@[expose] public section
namespace RieszChaos.ProofsB

open Finset

/-- The two blocks and the common mark of an incident slot have seven
coordinates. A pure block repeats its first label in the unused slot. -/
def cut_tree_block_code {N : ℕ} (a : CutTreeBlock N) : Fin 3 → Fin N :=
  ![a.i,a.j,a.k.getD a.i]

theorem cut_tree_block_code_inj {N : ℕ} {a b : CutTreeBlock N}
    (h : a.k.isSome = b.k.isSome) (he : cut_tree_block_code a = cut_tree_block_code b) :
    a = b := by
  have h₀ : a.i = b.i := congrFun he 0
  have h₁ : a.j = b.j := congrFun he 1
  have h₂ : a.k.getD a.i = b.k.getD b.i := congrFun he 2
  cases a with
  | mk ai aj ak ha hk =>
    cases b with
    | mk bi bj bk hb hl =>
      dsimp only at h₀ h₁ h₂ h
      subst bi bj
      cases ak <;> cases bk <;> simp_all

noncomputable def cut_tree_incident_code {N r : ℕ} {ι : Type*} (A : ι ↪ CutTreeBlock N)
    (hA : ∀ a b, (A a).k.isSome = (A b).k.isSome) :
    (Fin r → (Fin N × ι × ι)) ↪ (Fin r × (Unit ⊕ (Bool × Fin 3)) → Fin N) where
  toFun f t :=
    match t.2 with
    | .inl _ => (f t.1).1
    | .inr (b,k) => cut_tree_block_code (A (if b then (f t.1).2.1 else (f t.1).2.2)) k
  inj' := by
    intro f g h
    funext t
    have h₀ : (f t).1 = (g t).1 := congrFun h (t,Sum.inl ())
    have h₁ : (f t).2.1 = (g t).2.1 := by
      apply A.injective (cut_tree_block_code_inj (hA _ _) ?_)
      funext k
      exact congrFun h (t,Sum.inr (true,k))
    have h₂ : (f t).2.2 = (g t).2.2 := by
      apply A.injective (cut_tree_block_code_inj (hA _ _) ?_)
      funext k
      exact congrFun h (t,Sum.inr (false,k))
    exact Prod.ext h₀ (Prod.ext h₁ h₂)

end RieszChaos.ProofsB

module
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open Function Finset Classical
set_option backward.isDefEq.respectTransparency false

structure FreeRankedFin (n : ℕ) where
  val : Fin n

def freeRankEquiv (n : ℕ) : FreeRankedFin n ≃ Fin n :=
  ⟨FreeRankedFin.val,FreeRankedFin.mk,fun x => by cases x; rfl,fun _ => rfl⟩

noncomputable instance (n : ℕ) : Fintype (FreeRankedFin n) := Fintype.ofEquiv (Fin n) (freeRankEquiv n).symm

/-- A finite parent forest with a decreasing rank can be ordered with
each nontrivial parent preceding its child. -/
theorem free_forest_order {n : ℕ} (p : Fin n → Fin n) (r : Fin n → ℕ)
    (hr : ∀ i, p i ≠ i → r (p i) < r i) :
    ∃ e : Fin n ≃ Fin n, ∀ i, (e.symm (p (e i))).val ≤ i.val := by
  let key : FreeRankedFin n → ℕ ×ₗ Fin n := fun a => toLex (r a.val,a.val)
  have hkey : Function.Injective key := by
    intro x y h
    have hh := congrArg (fun z : ℕ ×ₗ Fin n => (ofLex z).2) h
    cases x; cases y; congr
  letI : LinearOrder (FreeRankedFin n) := LinearOrder.lift' key hkey
  let o : Fin n ≃o FreeRankedFin n := Fintype.orderIsoFinOfCardEq _ ((Fintype.card_congr (freeRankEquiv n : FreeRankedFin n ≃ Fin n)).trans (Fintype.card_fin n))
  let e : Fin n ≃ Fin n := o.toEquiv.trans (freeRankEquiv n)
  refine ⟨e,?_⟩
  intro i
  by_cases h : p (e i)=e i
  · simp [h]
  · have hlt : key (⟨p (e i)⟩ : FreeRankedFin n) < key (o i) := by
      exact Prod.Lex.left _ _ (hr _ h)
    have hlt' : (⟨p (e i)⟩ : FreeRankedFin n) < o i := hlt
    have hh : o.symm ⟨p (e i)⟩ < i := by
      have := o.symm.strictMono hlt'
      simpa using this
    exact (show (e.symm (p (e i))).val < i.val from hh).le
end ChaosF.Proofs

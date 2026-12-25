module

public import ChaosF.Section7.Proofs.SignedKernelPacket
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.S7

/-- A parent-before-child enumeration of a labelled tree, rooted at a
specified impulse vertex. Edge numbering is independent of the root.
The orientation disjunction is used because all analytic kernels are symmetric. -/
def SignedTreeEnumeration {m : ℕ} (left right : Fin m → Fin (m+1))
    (root : Fin (m+1)) : Prop :=
  ∃ (vert : Fin (m+1) → Fin (m+1)) (edge : Fin m → Fin m)
    (parent : Fin m → Fin (m+1)),
    Function.Injective vert ∧ Function.Injective edge ∧ vert 0 = root ∧
    ∀ j, (parent j).val < j.val+1 ∧
      ((vert (parent j) = left (edge j) ∧ vert j.succ = right (edge j)) ∨
       (vert (parent j) = right (edge j) ∧ vert j.succ = left (edge j)))

/-- Row one, also used for the coincident-leaf case of row two. -/
theorem signed_linear_tree (s : Fin 3) :
    SignedTreeEnumeration (![0, 0] : Fin 2 → Fin 3) ![1, 2] s := by
  fin_cases s
  · refine ⟨![0, 1, 2], ![0, 1], ![0, 0], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![1, 0, 2], ![0, 1], ![0, 1], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![2, 0, 1], ![1, 0], ![0, 1], ?_, ?_, ?_, ?_⟩ <;> decide

/-- Row two with distinct leaves. -/
theorem signed_quadratic_tree (s : Fin 4) :
    SignedTreeEnumeration (![0, 0, 0] : Fin 3 → Fin 4) ![1, 2, 3] s := by
  fin_cases s
  · refine ⟨![0, 1, 2, 3], ![0, 1, 2], ![0, 0, 0], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![1, 0, 2, 3], ![0, 1, 2], ![0, 1, 1], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![2, 0, 1, 3], ![1, 0, 2], ![0, 1, 1], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![3, 0, 1, 2], ![2, 0, 1], ![0, 1, 1], ?_, ?_, ?_, ?_⟩ <;> decide

/-- Row three. The cross edge may meet either endpoint of the first pair. -/
theorem signed_cross_tree (a : Fin 2) (s : Fin 4) :
    SignedTreeEnumeration (![0, 2, a.castLE (by decide)] : Fin 3 → Fin 4) ![1, 3, 2] s := by
  fin_cases a <;> fin_cases s
  · refine ⟨![0, 1, 2, 3], ![0, 2, 1], ![0, 0, 2], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![1, 0, 2, 3], ![0, 2, 1], ![0, 1, 2], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![2, 3, 0, 1], ![1, 2, 0], ![0, 0, 2], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![3, 2, 0, 1], ![1, 2, 0], ![0, 1, 2], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![0, 1, 2, 3], ![0, 2, 1], ![0, 1, 2], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![1, 0, 2, 3], ![0, 2, 1], ![0, 0, 2], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![2, 3, 1, 0], ![1, 2, 0], ![0, 0, 2], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![3, 2, 1, 0], ![1, 2, 0], ![0, 1, 2], ?_, ?_, ?_, ?_⟩ <;> decide

/-- Row four, with the exterior source distinct from both pairs. -/
theorem signed_exterior_tree (a b : Fin 2) (s : Fin 5) :
    SignedTreeEnumeration (![0, 2, a.castLE (by decide), b.castLE (by decide)] : Fin 4 → Fin 5)
      ![1, 3, 2, 4] s := by
  fin_cases a <;> fin_cases b <;> fin_cases s
  · refine ⟨![0, 1, 2, 3, 4], ![0, 2, 1, 3], ![0, 0, 2, 0], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![1, 0, 2, 3, 4], ![0, 2, 1, 3], ![0, 1, 2, 1], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![2, 3, 0, 1, 4], ![1, 2, 0, 3], ![0, 0, 2, 2], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![3, 2, 0, 1, 4], ![1, 2, 0, 3], ![0, 1, 2, 2], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![4, 0, 1, 2, 3], ![3, 0, 2, 1], ![0, 1, 1, 3], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![0, 1, 2, 3, 4], ![0, 2, 1, 3], ![0, 0, 2, 1], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![1, 0, 2, 3, 4], ![0, 2, 1, 3], ![0, 1, 2, 0], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![2, 3, 0, 1, 4], ![1, 2, 0, 3], ![0, 0, 2, 3], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![3, 2, 0, 1, 4], ![1, 2, 0, 3], ![0, 1, 2, 3], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![4, 1, 0, 2, 3], ![3, 0, 2, 1], ![0, 1, 2, 3], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![0, 1, 2, 3, 4], ![0, 2, 1, 3], ![0, 1, 2, 0], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![1, 0, 2, 3, 4], ![0, 2, 1, 3], ![0, 0, 2, 1], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![2, 3, 1, 0, 4], ![1, 2, 0, 3], ![0, 0, 2, 3], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![3, 2, 1, 0, 4], ![1, 2, 0, 3], ![0, 1, 2, 3], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![4, 0, 1, 2, 3], ![3, 0, 2, 1], ![0, 1, 2, 3], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![0, 1, 2, 3, 4], ![0, 2, 1, 3], ![0, 1, 2, 1], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![1, 0, 2, 3, 4], ![0, 2, 1, 3], ![0, 0, 2, 0], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![2, 3, 1, 0, 4], ![1, 2, 0, 3], ![0, 0, 2, 2], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![3, 2, 1, 0, 4], ![1, 2, 0, 3], ![0, 1, 2, 2], ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨![4, 1, 0, 2, 3], ![3, 0, 2, 1], ![0, 1, 1, 3], ?_, ?_, ?_, ?_⟩ <;> decide

end ChaosF.S7

module

public import RieszChaos.ProofsB.Cut.ForestSection

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- A directed seed (i,j) and any number of distinct additional labels
attached to either endpoint. The j label is the root. -/
structure CutVisitLabels {N : ℕ} (κ : Type) (i j : Fin N) where
  seed : i ≠ j
  leaf : κ → Fin N
  inj : Function.Injective leaf
  off_i : ∀ a, leaf a ≠ i
  off_j : ∀ a, leaf a ≠ j
  near : κ → Bool

variable {N : ℕ} {κ : Type} {i j : Fin N} (V : CutVisitLabels κ i j)

def cut_visit_child : Option κ → Fin N
  | none => i
  | some a => V.leaf a

open Classical in
noncomputable def cut_visit_parent (k : Fin N) : Fin N :=
  if ∃ a, V.leaf a = k ∧ V.near a = true then i else j

open Classical in
noncomputable def cut_visit_depth (k : Fin N) : ℕ :=
  if k = i then 1 else if ∃ a, V.leaf a = k then 2 else 0

theorem cut_visit_leaf_depth (a : κ) : cut_visit_depth V (V.leaf a) = 2 := by
  simp [cut_visit_depth,V.off_i a,show ∃ b, V.leaf b = V.leaf a from ⟨a,rfl⟩]

theorem cut_visit_seed_parent : cut_visit_parent V i = j := by
  have h : ¬ ∃ a, V.leaf a = i ∧ V.near a = true :=
    fun ⟨a,ha,_⟩ => V.off_i a ha
  simp [cut_visit_parent,h]

theorem cut_visit_leaf_parent (a : κ) :
    cut_visit_parent V (V.leaf a) = if V.near a then i else j := by
  have h : (∃ b, V.leaf b = V.leaf a ∧ V.near b = true) ↔ V.near a = true := by
    constructor
    · rintro ⟨b,hb,h⟩
      exact V.inj hb ▸ h
    · exact fun h => ⟨a,rfl,h⟩
  simp only [cut_visit_parent,h]

noncomputable def cut_visit_forest : CutForest (N := N) (Option κ) 2 where
  child := cut_visit_child V
  parent := cut_visit_parent V
  depth := cut_visit_depth V
  bound k := by unfold cut_visit_depth; split_ifs <;> decide
  lower k hk := by
    have hj : cut_visit_depth V j = 0 := by
      simp [cut_visit_depth,V.seed.symm,show ¬ ∃ a, V.leaf a = j from fun ⟨a,h⟩ => V.off_j a h]
    by_cases h : k = i
    · subst k
      rwa [cut_visit_seed_parent,hj]
    have ha : ∃ a, V.leaf a = k := by
      by_contra h'
      simp [cut_visit_depth,h,h'] at hk
    obtain ⟨a,rfl⟩ := ha
    rw [cut_visit_leaf_depth,cut_visit_leaf_parent]
    split
    · simp [cut_visit_depth]
    · rw [hj]; decide
  active a := by
    cases a with
    | none => simp [cut_visit_child,cut_visit_depth]
    | some a => exact (cut_visit_leaf_depth V a).symm ▸ (show 0 < (2:ℕ) by decide)
  cover k hk := by
    by_cases h : k = i
    · exact ⟨none,h.symm⟩
    by_cases h' : ∃ a, V.leaf a = k
    · obtain ⟨a,ha⟩ := h'; exact ⟨some a,ha⟩
    · simp [cut_visit_depth,h,h'] at hk
  injective := by
    rintro (_|a) (_|b) h
    · rfl
    · exact (V.off_i b h.symm).elim
    · exact (V.off_i a h).elim
    · exact congrArg some (V.inj h)

end RieszChaos.ProofsB

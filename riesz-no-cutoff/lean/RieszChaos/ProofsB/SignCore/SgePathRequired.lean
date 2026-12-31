module
public import RieszChaos.ProofsB.SignCore.SgePathMarkMap
public import RieszChaos.ProofsB.SignCore.SgeStepUpdate
public import RieszChaos.ProofsB.SignCore.SgeCollapse

@[expose] public section
open Finset

namespace RieszChaos.ProofsB

/-- The actual directions on the particle coordinates of the varied right marks. -/
noncomputable def sgePathDirections {D : CutTrial} {r N₀ j : ℕ} (p : SgmPar D r N₀)
    (a : Fin j → Fin r × SgmK) : Fin j → Fin p.N × {v : Phase // ‖v‖ ≤ 1} :=
  fun v => (sgaRight (p.blocks (a v).1), ⟨phaseBasis (a v).2, norm_phaseBasis_le_one (a v).2⟩)

theorem sge_path_required_image {D : CutTrial} {r N₀ j : ℕ} (p : SgmPar D r N₀)
    {e : Fin r} {k : Fin p.N} (hk : k = sgaLeft (p.blocks e) ∨ k = sgaRight (p.blocks e))
    (a : Fin j → Fin r × SgmK) :
    (insert k (sgeDirLabels (sgePathDirections p a))).image (sgeVertexOf p.blocks) =
      (insert e (sgeDirLabels a)).map Function.Embedding.inl := by
  classical
  have hk' : k ∈ (p.blocks e).indices := by
    rcases hk with rfl | rfl
    · exact sgaLeft_mem _
    · exact sgaRight_mem _
  have hlabels : sgeDirLabels (sgePathDirections p a) =
      (sgeDirLabels a).image (fun f => sgaRight (p.blocks f)) := by
    simp [sgeDirLabels, sgePathDirections, Finset.image_image, Function.comp_def]
  rw [hlabels]
  exact sge_marked_image_eq p.disj (fun f => sgaRight (p.blocks f)) (fun f => sgaRight_mem _)
    e k hk' (sgeDirLabels a)

theorem sge_path_required_small {r j : ℕ} (e : Fin r) (a : Fin j → Fin r × SgmK) :
    (insert e (sgeDirLabels a)).card ≤ 1 ↔ ∀ i, (a i).1 = e := by
  classical
  constructor
  · intro h i
    have hp : (a i).1 ∈ insert e (sgeDirLabels a) :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
    have he : e ∈ insert e (sgeDirLabels a) := mem_insert_self _ _
    exact card_le_one.mp h _ hp _ he
  · intro h
    have he : sgeDirLabels a ⊆ {e} := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      simpa only [mem_singleton] using h i
    exact (card_le_card (insert_subset (mem_singleton_self _) he)).trans_eq (card_singleton _)

#print axioms sgePathDirections
#print axioms sge_path_required_image
#print axioms sge_path_required_small

end RieszChaos.ProofsB

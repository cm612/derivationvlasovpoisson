module
public import ChaosF.Section5.Proofs.LightGrid

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S5

/-- Convert an adaptive marked cover to the prescribed finite
grid, without needing to bound the positions of all source
marks. Only centres capable of covering the target box are used. -/
theorem light_grid_transfer (N : ℕ) (hN : 2 ≤ N) (w : Config N) (B : Finset (Fin N)) (R rho : ℝ)
    (hbox : R+rho ≤ (N:ℝ)^2) :
    ∃ Cs : Finset Pos,(Cs : Set Pos)⊆posGrid N ∧ Cs.card ≤ B.card ∧
      ∀ x : Pos,‖x‖ ≤ R→(∃ j∈B,‖x-(w j).1‖ ≤ rho)→InBalls (rho+lightMesh N) Cs x := by
  classical
  let B' := B.filter (fun j=>‖(w j).1‖ ≤ (N:ℝ)^2)
  let y := fun j : Fin N=> if hj : j∈B' then Classical.choose (light_grid_cover N hN (w j).1 (mem_filter.mp hj).2) else 0
  have hy (j : Fin N) (hj : j∈B') : y j∈lightGrid N ∧ ‖(w j).1-y j‖ ≤ lightMesh N := by
    unfold y
    rw [dif_pos hj]
    exact Classical.choose_spec (light_grid_cover N hN (w j).1 (mem_filter.mp hj).2)
  let Cs := B'.image y
  refine ⟨Cs,?_,card_image_le.trans (card_le_card (filter_subset _ _)),?_⟩
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact light_grid_subset N hN (hy j hj).1
  · intro x hx ⟨j,hj,hd⟩
    have hnorm : ‖(w j).1‖ ≤ (N:ℝ)^2 := by
      have he := norm_sub_norm_le (w j).1 x
      rw [norm_sub_rev] at he
      linarith
    have hj' : j∈B' := mem_filter.mpr ⟨hj,hnorm⟩
    refine ⟨y j,mem_image.mpr ⟨j,hj',rfl⟩,?_⟩
    have he : x-y j=(x-(w j).1)+((w j).1-y j) := by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hd (hy j hj').2)

end ChaosF.Proofs

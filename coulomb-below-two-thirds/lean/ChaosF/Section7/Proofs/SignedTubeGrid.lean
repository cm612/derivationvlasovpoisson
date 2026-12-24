module

public import ChaosF.Section3.Proofs.VisitCountsGrid

@[expose] public section
namespace ChaosF.S7

open Set ChaosF.Proofs

noncomputable def signedPhaseGrid (δ X V : ℝ) : Finset Phase :=
  (vc_vgrid δ (⌈X/δ⌉₊+1)) ×ˢ (vc_vgrid δ (⌈V/δ⌉₊+1))

theorem signed_phase_grid_size (δ X V : ℝ) :
    (signedPhaseGrid δ X V).card ≤ (2*(⌈X/δ⌉₊+1)+1)^3*(2*(⌈V/δ⌉₊+1)+1)^3 := by
  unfold signedPhaseGrid
  rw [Finset.card_product]
  exact Nat.mul_le_mul (vc_vgrid_card ..) (vc_vgrid_card ..)

theorem signed_phase_grid_approx (δ X V : ℝ) (hδ : 0 < δ)
    (z : Phase) (hX : ‖z.1‖ ≤ X) (hV : ‖z.2‖ ≤ V) :
    ∃ g ∈ signedPhaseGrid δ X V, ‖z-g‖ ≤ δ := by
  obtain ⟨x,hx,hx'⟩ := vc_vgrid_approx hδ hX
  obtain ⟨v,hv,hv'⟩ := vc_vgrid_approx hδ hV
  exact ⟨(x,v),Finset.mem_product.mpr ⟨hx,hv⟩,norm_prod_le_iff.mpr ⟨hx',hv'⟩⟩

/-- Tests at the finitely many reference marks control all marks in
the polynomial box after enlarging both radii. -/
theorem signed_tube_discretize (δ X V T : ℝ) (hδ : 0 < δ) (hT : 0 ≤ T)
    (F : ℝ → Phase → Phase) (I : Set ℝ)
    (hLip : ∀ t∈I, ∀ z w, ‖F t z-F t w‖ ≤ T*‖z-w‖)
    (z : Phase) (hX : ‖z.1‖ ≤ X) (hV : ‖z.2‖ ≤ V) :
    ∃ g ∈ signedPhaseGrid δ X V, ∀ y u : ℝ,
      {w | ∃ t∈I, ‖(F t z).1-(F t w).1‖ ≤ y ∧ ‖(F t z).2-(F t w).2‖ ≤ u} ⊆
      {w | ∃ t∈I, ‖(F t g).1-(F t w).1‖ ≤ y+T*δ ∧ ‖(F t g).2-(F t w).2‖ ≤ u+T*δ} := by
  obtain ⟨g,hg,hδg⟩ := signed_phase_grid_approx δ X V hδ z hX hV
  refine ⟨g,hg,?_⟩
  intro y u w hw
  obtain ⟨t,ht,hx,hv⟩ := hw
  have hnorm : ‖F t g-F t z‖ ≤ T*δ := by
    refine (hLip t ht g z).trans (mul_le_mul_of_nonneg_left ?_ hT)
    rwa [norm_sub_rev]
  obtain ⟨hc₁,hc₂⟩ := norm_prod_le_iff.mp hnorm
  change ‖(F t g).1-(F t z).1‖ ≤ T*δ at hc₁
  change ‖(F t g).2-(F t z).2‖ ≤ T*δ at hc₂
  have hp := norm_sub_le ((F t g).1-(F t z).1) ((F t w).1-(F t z).1)
  have hq := norm_sub_le ((F t g).2-(F t z).2) ((F t w).2-(F t z).2)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (F t w).1] at hp
  rw [sub_sub_sub_cancel_right,norm_sub_rev (F t w).2] at hq
  exact ⟨t,ht,hp.trans (by linarith),hq.trans (by linarith)⟩

end ChaosF.S7

module

public import RieszChaos.ProofsB.Cut.SignedScore

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set

/-- The constants in the score input precede every choice of blocks,
time, and offsets. Unit multipliers need no extra loss. -/
theorem cut_signed_score (hsign : cut_sign_input) (D : CutTrial)
    (hD : cut_is_score D) : cut_signed_at D := by
  intro r hr
  obtain ⟨n₀,_,H⟩ := hsign D.hα hD.1 D.row D.hrow D.hd D.χ D.hχ r hr
  unfold cut_uniform
  filter_upwards [eventually_ge_atTop n₀] with n hn
  intro η hη
  obtain ⟨C,N₁,hC,h⟩ := H n hn D.flow (fun _ => 1) (fun _ => 0) η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop (1 : ℕ)] with N hN₁ hN
  intro s hs blocks hdis hv hmul u hu
  have hprod : (fun Z => ∏ e, cut_block_value D n (blocks e) s (u e) Z) =
      signProduct D.row D.χ D.flow n blocks s u := by
    funext Z
    exact Finset.prod_congr rfl fun e _ => cut_block_score D hD hN hs (hu e) (blocks e) Z
  dsimp only
  rw [hprod, hD.2.1 N]
  have H' := h N hN₁ blocks hdis hv (fun e ε hε _ z w => by
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast hN
    refine (hmul e z w).trans ?_
    rw [one_mul]
    exact le_mul_of_one_le_left ((abs_nonneg _).trans (hmul e z w)) (Real.one_le_rpow hn' hε.le))
    s hs u hu
  exact ⟨H'.1,H'.2.trans_eq (mul_right_comm _ _ _)⟩

end RieszChaos.ProofsB
